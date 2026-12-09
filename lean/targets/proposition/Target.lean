import Mathlib

/-- A facet is an inclusion-maximal face. -/
def BenedettiMenara.IsFacet {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (F : Finset (Fin n)) : Prop :=
  F ∈ K ∧ ∀ T : Finset (Fin n), T ∈ K → F ⊆ T → T = F

/-- Purity of dimension d - 1, with a nonempty set of facets. -/
def BenedettiMenara.Pure {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (d : ℕ) : Prop :=
  (∃ F, BenedettiMenara.IsFacet K F) ∧
    ∀ F, BenedettiMenara.IsFacet K F → F.card = d

def BenedettiMenara.dualGraph {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (d : ℕ) :
    SimpleGraph {F : Finset (Fin n) // BenedettiMenara.IsFacet K F} :=
  SimpleGraph.fromRel fun F H => (F.val ∩ H.val).card + 1 = d

/-- The empty face is included in the paper's face convention. -/
def BenedettiMenara.AugmentedFace {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (s : Finset (Fin n)) : Prop :=
  s = ∅ ∨ s ∈ K.toPreAbstractSimplicialComplex

/-- Each face induces a connected graph on the facets containing it. -/
def BenedettiMenara.Normal {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (d : ℕ) : Prop :=
  ∀ sigma : Finset (Fin n), BenedettiMenara.AugmentedFace K sigma →
    ((BenedettiMenara.dualGraph K d).induce {F | sigma ⊆ F.val}).Connected

def BenedettiMenara.skeleton {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => ({u, v} : Finset (Fin n)) ∈ K

def BenedettiMenara.flagCompletion {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    AbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ (BenedettiMenara.skeleton K).IsClique (s : Set (Fin n))}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, hs.2.subset (by exact_mod_cast hts)⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v,
    by simpa only [Finset.coe_singleton] using
      (BenedettiMenara.skeleton K).isClique_singleton v⟩

/-- The gap condition G_k for a complex of dimension d - 1. -/
def BenedettiMenara.Gap {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (d k : ℕ) : Prop :=
  ∀ M : Finset (Fin n),
    (¬ BenedettiMenara.AugmentedFace K M ∧
      ∀ T : Finset (Fin n), T ⊂ M → BenedettiMenara.AugmentedFace K T) →
    ¬ (3 ≤ M.card ∧ M.card + k ≤ d)

/-- The affirmative assertion of Benedetti–Menara, Question 9.1. -/
def wishpool_target_prop : Prop :=
  ∀ (n d k : ℕ) (K : AbstractSimplicialComplex (Fin n)),
    let C := BenedettiMenara.flagCompletion K
    2 ≤ k → k + 2 ≤ d → BenedettiMenara.Pure K d → BenedettiMenara.Normal K d →
      BenedettiMenara.Gap K d k → BenedettiMenara.Pure C d → BenedettiMenara.Normal C d
