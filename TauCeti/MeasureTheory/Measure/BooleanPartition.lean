/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Boolean partitions of measurable families

The Boolean membership vector of a measurable family is measurable. For a finite family,
each member's mass is the sum of the masses of the Boolean atoms with its bit set, without
any finiteness assumption on the measure. For a finite product space, a measurable box's mass is
likewise the sum over Boolean-partition tuple atoms
(`MeasureTheory.Measure.apply_univ_pi_eq_sum_mem_partition`), so two measures agreeing on boxes
built from finite families of pairwise disjoint measurable sets agree on all measurable boxes
(`MeasureTheory.Measure.apply_univ_pi_eq_of_disjoint`). If one of them is finite on the boxes
`(W k)^ι` of an increasing measurable covering `W k`, then agreement on such boxes with sides inside
some `W k` already gives equality of the measures
(`MeasureTheory.Measure.ext_of_pairwise_disjoint_boxes`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

open Classical in
/-- The Boolean membership vector of a measurable family of sets is measurable. -/
theorem TauCeti.measurable_pi_decide_mem {X ι : Type*} [MeasurableSpace X]
    {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (fun x i ↦ decide (x ∈ A i)) :=
  Measurable.of_eval fun i ↦ by
    simpa using (measurable_const.ite (hA i) measurable_const :
      Measurable fun x ↦ if x ∈ A i then true else false)

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

open Classical in
/-- A member of a finite measurable family has mass equal to the sum of the masses of the
atoms of its Boolean partition whose corresponding membership bit is true.
No finiteness assumption on the measure is needed. -/
theorem apply_eq_sum_mem_partition (μ : Measure X) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) (i : ι) :
    μ (A i) = ∑ b ∈ Finset.univ.filter (fun b : ι → Bool ↦ b i = true),
      μ ((fun x j ↦ decide (x ∈ A j)) ⁻¹' {b}) := by
  rw [sum_measure_preimage_singleton _
    (fun b _ ↦ TauCeti.measurable_pi_decide_mem hA (measurableSet_singleton b))]
  congr 1
  ext x
  simp

open Classical in
/-- A measurable box in a finite product space has mass equal to the sum of the masses of the
boxes of Boolean-partition atoms whose `i`th coordinate lies in `A i`. No finiteness assumption on
the measure is needed. -/
theorem apply_univ_pi_eq_sum_mem_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → X)) {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) :
    μ (univ.pi A) = ∑ c ∈ Finset.univ.filter (fun c : ι → ι → Bool ↦ ∀ i, c i i = true),
      μ (univ.pi fun i ↦ (fun x j ↦ decide (x ∈ A j)) ⁻¹' {c i}) := by
  let f : X → ι → Bool := fun x j ↦ decide (x ∈ A j)
  have hf : Measurable f := TauCeti.measurable_pi_decide_mem hA
  have hcell (c : ι → ι → Bool) :
      (fun x : ι → X ↦ fun i ↦ f (x i)) ⁻¹' {c} = univ.pi fun i ↦ f ⁻¹' {c i} := by
    ext x
    simp [funext_iff]
  have hbox : univ.pi A =
      (fun x : ι → X ↦ fun i ↦ f (x i)) ⁻¹'
        (Finset.univ.filter fun c : ι → ι → Bool ↦ ∀ i, c i i = true) := by
    ext x
    simp [f]
  rw [hbox, ← sum_measure_preimage_singleton _ fun c _ ↦ by
    rw [hcell]
    exact .univ_pi fun i ↦ hf (measurableSet_singleton (c i))]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hcell]

/-- Two measures on a finite product space that agree on every measurable box built from a
finite family of pairwise disjoint measurable sets agree on all measurable boxes. -/
theorem apply_univ_pi_eq_of_disjoint {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → X)} {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ (m : ℕ) (B : Fin m → Set X) (c : ι → Fin m),
      (∀ j, MeasurableSet (B j)) → Pairwise (Function.onFun Disjoint B) →
        μ (univ.pi fun i ↦ B (c i)) = ν (univ.pi fun i ↦ B (c i))) :
    μ (univ.pi A) = ν (univ.pi A) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [apply_univ_pi_eq_sum_mem_partition μ hA, apply_univ_pi_eq_sum_mem_partition ν hA]
  let f : X → ι → Bool := fun x j ↦ decide (x ∈ A j)
  let e : Fin (Fintype.card (ι → Bool)) ≃ (ι → Bool) := (Fintype.equivFin _).symm
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simpa only [Equiv.apply_symm_apply] using
    h _ (fun j ↦ f ⁻¹' {e j}) (fun i ↦ e.symm (c i))
      (fun j ↦ TauCeti.measurable_pi_decide_mem hA (measurableSet_singleton (e j)))
      ((pairwise_disjoint_fiber f).comp_of_injective e.injective)

/-- **Extensionality on boxes with disjoint sides.** Let `W k` be an increasing sequence of
measurable sets covering `X`, and let `μ` and `ν` be measures on a finite power `ι → X` with `μ`
finite on every box `(W k)^ι`. If `μ` and `ν` agree on every box `∏ᵢ B (c i)` built from a finite
family of pairwise disjoint measurable subsets `B j` of a common `W k`, then `μ = ν`. -/
theorem ext_of_pairwise_disjoint_boxes {ι : Type*} [Finite ι] {μ ν : Measure (ι → X)}
    {W : ℕ → Set X} (hWm : ∀ k, MeasurableSet (W k)) (hWmono : Monotone W)
    (hWU : ⋃ k, W k = univ) (hfin : ∀ k, μ (univ.pi fun _ ↦ W k) ≠ ∞)
    (h : ∀ (k m : ℕ) (B : Fin m → Set X) (c : ι → Fin m),
      (∀ j, MeasurableSet (B j)) → (∀ j, B j ⊆ W k) → Pairwise (Function.onFun Disjoint B) →
        μ (univ.pi fun i ↦ B (c i)) = ν (univ.pi fun i ↦ B (c i))) :
    μ = ν := by
  have hU : ⋃ k, univ.pi (fun _ : ι ↦ W k) = univ := by
    rw [iUnion_univ_pi_of_monotone fun _ ↦ hWmono, hWU, Set.pi_univ]
  refine ext_of_iUnion_eq_univ hU fun k ↦ ?_
  have : IsFiniteMeasure (μ.restrict (univ.pi fun _ : ι ↦ W k)) :=
    isFiniteMeasure_restrict.2 (hfin k)
  -- Restricted to `(W k)^ι`, the two measures agree on all measurable boxes.
  have hbox {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) :
      μ.restrict (univ.pi fun _ ↦ W k) (univ.pi A) =
        ν.restrict (univ.pi fun _ ↦ W k) (univ.pi A) := by
    refine apply_univ_pi_eq_of_disjoint hA fun m B c hB hd ↦ ?_
    rw [restrict_apply (.univ_pi fun i ↦ hB (c i)), restrict_apply (.univ_pi fun i ↦ hB (c i)),
      ← pi_inter_distrib]
    exact h k m (fun j ↦ B j ∩ W k) c (fun j ↦ (hB j).inter (hWm k)) (fun _ ↦ inter_subset_right)
      (hd.mono fun _ _ hdj ↦ hdj.mono inter_subset_left inter_subset_left)
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩
    exact hbox fun i ↦ hA i (mem_univ i)
  · simpa only [Set.pi_univ] using hbox fun _ : ι ↦ MeasurableSet.univ

end MeasureTheory.Measure
