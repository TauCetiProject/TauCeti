/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Optional
import TauCeti.Probability.Process.Stopping

/-!
# Optional sets and stopping-time graphs

An optional set agrees with a predictable set except at countably many times on each path.
The exceptional times can be chosen as stopping times for the original filtration.
In fact, `MeasureTheory.Filtration.measurableSet_optional_iff_symmDiff_eq_iUnion_stochGraph`
characterizes optional sets by requiring the symmetric difference to be exactly a disjoint
union of stopping-time graphs. This distinguishes an optional discrepancy from an arbitrary
subset of such a union, which need not be measurable.

The comparison uses `MeasureTheory.Filtration.optional_eq_rayMeasurableSpace` and the
predictability of open stopping-time rays. No measure or usual conditions are needed.
-/

public section

open Set MeasureTheory
open scoped Function symmDiff

variable {ι Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace ι]

section Graphs

variable [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] {F : Filtration ι m} {A : Set (ι × Ω)}

/-- A progressive subset of the graph of a stopping time is itself a stopping-time graph. -/
theorem MeasureTheory.IsStoppingTime.exists_stochGraph_eq_of_subset
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime F τ) (hA : MeasurableSet[F.progressive] A)
    (hsub : A ⊆ stochGraph τ) : ∃ σ, IsStoppingTime F σ ∧ stochGraph σ = A := by
  classical
  have h := hτ.measurableSet_snd_stochGraph_inter_of_progressive hA
  rw [inter_eq_self_of_subset_right hsub] at h
  refine ⟨_, hτ.piecewise_top h, ?_⟩
  rw [stochGraph_piecewise_top]
  refine Subset.antisymm ?_ fun p hp ↦ ⟨hsub hp, trivial, mem_image_of_mem _ hp⟩
  rintro ⟨t, ω⟩ ⟨ht, -, ⟨s, ω'⟩, hs, rfl⟩
  obtain rfl : t = s :=
    WithTop.coe_injective ((mem_stochGraph.mp ht).trans (mem_stochGraph.mp (hsub hs)).symm)
  exact hs

/-- A progressive set covered by countably many stopping-time graphs is the disjoint union
of stopping-time graphs. The new graphs are subsets of the original ones in order. -/
theorem MeasurableSet.exists_isStoppingTime_iUnion_stochGraph_eq
    (hA : MeasurableSet[F.progressive] A) {τ : ℕ → Ω → WithTop ι}
    (hτ : ∀ n, IsStoppingTime F (τ n)) (hsub : A ⊆ ⋃ n, stochGraph (τ n)) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime F (σ n)) ∧
      (∀ n, stochGraph (σ n) ⊆ stochGraph (τ n)) ∧
      Pairwise (Disjoint on fun n ↦ stochGraph (σ n)) ∧ ⋃ n, stochGraph (σ n) = A := by
  let G n := A ∩ stochGraph (τ n)
  have hG (n) : MeasurableSet[F.progressive] (G n) :=
    hA.inter (F.optional_le_progressive _ (hτ n).measurableSet_optional_stochGraph)
  have hle (n) : disjointed G n ⊆ stochGraph (τ n) :=
    (disjointed_subset G n).trans inter_subset_right
  choose σ hσ heq using fun n ↦ (hτ n).exists_stochGraph_eq_of_subset
    (MeasurableSet.disjointed hG n) (hle n)
  refine ⟨σ, hσ, ?_, ?_, ?_⟩
  · simpa only [heq] using hle
  · simpa only [heq] using disjoint_disjointed G
  · simp only [heq, iUnion_disjointed, G, ← inter_iUnion, inter_eq_self_of_subset_left hsub]

end Graphs

namespace MeasureTheory.Filtration

variable [ConditionallyCompleteLinearOrderBot ι] [OrderTopology ι] [SecondCountableTopology ι]
  {F : Filtration ι m} {A : Set (ι × Ω)}

private theorem exists_predictable_symmDiff_subset_iUnion_stochGraph
    (hA : MeasurableSet[F.optional] A) :
    ∃ B, MeasurableSet[F.predictable] B ∧ ∃ τ : ℕ → Ω → WithTop ι,
      (∀ n, IsStoppingTime F (τ n)) ∧ A ∆ B ⊆ ⋃ n, stochGraph (τ n) := by
  let : MeasurableSpace (ι × Ω) := F.predictable
  let M : MeasurableSpace (ι × Ω) :=
    { MeasurableSet' := fun S ↦ ∃ B, MeasurableSet[F.predictable] B ∧
        ∃ τ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime F (τ n)) ∧
          S ∆ B ⊆ ⋃ n, stochGraph (τ n)
      measurableSet_empty := ⟨∅, .empty, fun _ _ ↦ ⊤, fun _ ↦ isStoppingTime_top F, by simp⟩
      measurableSet_compl := by
        rintro _ ⟨B, hB, τ, hτ, hsub⟩
        exact ⟨_, hB.compl, τ, hτ, by rwa [compl_symmDiff_compl]⟩
      measurableSet_iUnion := by
        intro s hs
        choose B hB τ hτ hsub using hs
        refine ⟨_, .iUnion hB, fun n ↦ τ (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2,
          fun _ ↦ hτ _ _, iUnion_symmDiff_iUnion_subset.trans ?_⟩
        rw [Nat.pairEquiv.symm.surjective.iUnion_comp
          (fun p : ℕ × ℕ ↦ stochGraph (τ p.1 p.2)), iUnion_prod']
        exact iUnion_mono hsub }
  have hle : F.optional ≤ M := by
    rw [F.optional_eq_rayMeasurableSpace, rayMeasurableSpace_le_iff]
    intro τ hτ
    refine ⟨_, hτ.measurableSet_predictable_lt, fun _ ↦ τ, fun _ ↦ hτ, ?_⟩
    rw [symmDiff_of_ge (ofPred_subset_ofPred.mpr fun _ h ↦ h.le)]
    rw [iUnion_const, stochGraph_eq_diff, stochIco_top_eq, stochIoo_top_eq]
  exact hle _ hA

/-- A set is optional exactly when its symmetric difference with some predictable set
is a countable disjoint union of stopping-time graphs. The equality holds pointwise. -/
theorem measurableSet_optional_iff_symmDiff_eq_iUnion_stochGraph :
    MeasurableSet[F.optional] A ↔
      ∃ B, MeasurableSet[F.predictable] B ∧ ∃ τ : ℕ → Ω → WithTop ι,
        (∀ n, IsStoppingTime F (τ n)) ∧ Pairwise (Disjoint on fun n ↦ stochGraph (τ n)) ∧
        A ∆ B = ⋃ n, stochGraph (τ n) := by
  constructor
  · intro hA
    obtain ⟨B, hB, τ, hτ, hsub⟩ := exists_predictable_symmDiff_subset_iUnion_stochGraph hA
    borelize ι
    have hd := F.optional_le_progressive _ (hA.symmDiff (F.predictable_le_optional _ hB))
    obtain ⟨σ, hσ, -, hdisj, heq⟩ := hd.exists_isStoppingTime_iUnion_stochGraph_eq hτ hsub
    exact ⟨B, hB, σ, hσ, hdisj, heq.symm⟩
  · rintro ⟨B, hB, τ, hτ, -, heq⟩
    have hd : MeasurableSet[F.optional] (A ∆ B) :=
      heq.symm ▸ MeasurableSet.iUnion fun n ↦ (hτ n).measurableSet_optional_stochGraph
    simpa only [symmDiff_symmDiff_cancel_right] using hd.symmDiff (F.predictable_le_optional _ hB)

end MeasureTheory.Filtration
