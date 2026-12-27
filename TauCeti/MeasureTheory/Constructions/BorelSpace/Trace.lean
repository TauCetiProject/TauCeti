/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel traces on a subset

If `m` is a σ-algebra on a Borel space `Ω` and the trace `U ∩ D` of every open set `U` on a subset
`D` is `m`-measurable, then the trace `B ∩ D` of every Borel set `B` is `m`-measurable
(`TauCeti.measurableSet_inter_of_forall_isOpen`). In particular, a countable family of
`m`-measurable cells inside `D` that forms a neighborhood basis for every point of `D` makes every
Borel trace `B ∩ D` measurable for `m` (`TauCeti.measurableSet_inter_of_isOpen_basis_cells`).
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {Ω : Type*} [TopologicalSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]

/-- If every open trace `U ∩ D` is measurable for `m`, then every Borel trace `B ∩ D` is
measurable for `m`. -/
theorem measurableSet_inter_of_forall_isOpen {m : MeasurableSpace Ω} {D : Set Ω}
    (hopen : ∀ U : Set Ω, IsOpen U → MeasurableSet[m] (U ∩ D))
    {B : Set Ω} (hB : MeasurableSet[mΩ] B) : MeasurableSet[m] (B ∩ D) := by
  have hD : MeasurableSet[m] D := by simpa only [univ_inter] using hopen univ isOpen_univ
  let mS : MeasurableSpace Ω :=
    { MeasurableSet' := fun A ↦ MeasurableSet[m] (A ∩ D)
      measurableSet_empty := by simp
      measurableSet_compl := fun A hA ↦ by
        rw [show Aᶜ ∩ D = D \ (A ∩ D) by ext x; simp; tauto]
        exact hD.diff hA
      measurableSet_iUnion := fun _ hf ↦ by
        rw [iUnion_inter]
        exact MeasurableSet.iUnion hf }
  exact (by rw [@BorelSpace.measurable_eq Ω _ mΩ _]; exact MeasurableSpace.generateFrom_le hopen :
    mΩ ≤ mS) B hB

/-- **Borel-trace generation from a countable cell basis.** If a countable family of `m`-measurable
cells inside `D` forms a neighborhood basis for every point of `D`, then every Borel set `B` has
`m`-measurable trace `B ∩ D`. -/
theorem measurableSet_inter_of_isOpen_basis_cells {m : MeasurableSpace Ω}
    {ι : Type*} [Countable ι] {C : ι → Set Ω} {D : Set Ω}
    (hCm : ∀ i, MeasurableSet[m] (C i)) (hCsub : ∀ i, C i ⊆ D)
    (hbasis : ∀ U : Set Ω, IsOpen U → ∀ x ∈ U ∩ D, ∃ i, x ∈ C i ∧ C i ⊆ U)
    {B : Set Ω} (hB : MeasurableSet[mΩ] B) : MeasurableSet[m] (B ∩ D) := by
  refine measurableSet_inter_of_forall_isOpen (mΩ := mΩ) (fun U hU ↦ ?_) hB
  rw [show U ∩ D = ⋃ i ∈ {j : ι | C j ⊆ U}, C i by
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun hx ↦ let ⟨i, hxi, hsub⟩ := hbasis U hU x hx; ⟨i, hsub, hxi⟩,
      fun ⟨i, hsub, hxi⟩ ↦ ⟨hsub hxi, hCsub i hxi⟩⟩]
  exact MeasurableSet.biUnion (to_countable _) fun i _ ↦ hCm i

end TauCeti
