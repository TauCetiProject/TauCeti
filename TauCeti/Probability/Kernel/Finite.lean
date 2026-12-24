/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.WithDensity

/-!
# Pointwise finite kernels

A kernel whose measures are individually finite is s-finite, even when their total masses have no
uniform bound. More generally, it suffices that the measures are finite on each set of a fixed
countable measurable cover (`ProbabilityTheory.Kernel.isSFiniteKernel_of_iUnion_eq_univ`).
Normalizing by one plus the total mass gives a bounded kernel, from which a pointwise finite kernel
is recovered by a finite measurable density. `Kernel.normalize` also applies to arbitrary kernels,
sending infinite-mass slices to zero, so it can be used with families that are only almost
everywhere finite. A measurable family of measures whose total masses are almost everywhere finite
agrees almost everywhere with a kernel of finite measures
(`TauCeti.ProbabilityTheory.Kernel.exists_isFiniteMeasure_ae_eq`). This allows the parametric
integration API to apply to random finite measures without artificial deterministic bounds.

An s-finite kernel in turn has, fibre by fibre, the same null sets as a finite kernel
(`ProbabilityTheory.Kernel.exists_isFiniteKernel_forall_absolutelyContinuous`), so a
reference kernel may be taken finite whenever only its null sets matter.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- Rescale each slice by one plus its total mass to obtain a kernel of mass at most one.
Infinite-mass slices become zero; this is not normalization to a probability kernel. -/
noncomputable def normalize (κ : Kernel α β) : Kernel α β where
  toFun a := (1 + κ a Set.univ)⁻¹ • κ a
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [smul_apply, smul_eq_mul]
    exact (measurable_const.add (κ.measurable_coe .univ)).inv.mul (κ.measurable_coe hs)

/-- The slices of the normalized kernel. -/
@[simp]
theorem normalize_apply (κ : Kernel α β) (a : α) :
    κ.normalize a = (1 + κ a Set.univ)⁻¹ • κ a := (rfl)

instance (κ : Kernel α β) : IsFiniteKernel κ.normalize := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩
  rw [normalize_apply, smul_apply, smul_eq_mul]
  rcases eq_or_ne (κ a Set.univ) ∞ with h | h
  · simp [h]
  rw [ENNReal.inv_mul_le_iff (by simp) (by simp [h]), mul_one]
  exact le_add_self

/-- Recover a pointwise finite kernel from its normalization by a measurable density. -/
@[simp]
theorem withDensity_normalize (κ : Kernel α β) [∀ a, IsFiniteMeasure (κ a)] :
    κ.normalize.withDensity (fun a _ ↦ 1 + κ a Set.univ) = κ := by
  have hd : Measurable (Function.uncurry fun a (_ : β) ↦ 1 + κ a Set.univ) :=
    (measurable_const.add (κ.measurable_coe .univ)).comp measurable_fst
  ext a s _
  rw [Kernel.withDensity_apply' _ hd, MeasureTheory.lintegral_const,
    Measure.restrict_apply_univ, normalize_apply, smul_apply, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp [measure_ne_top]), one_mul]

/-- A pointwise finite kernel is s-finite. Uniform boundedness of the masses is unnecessary. -/
theorem isSFiniteKernel_of_isFiniteMeasure (κ : Kernel α β) [∀ a, IsFiniteMeasure (κ a)] :
    IsSFiniteKernel κ := by
  have h := isSFiniteKernel_withDensity_of_isFiniteKernel κ.normalize
    (f := fun a _ ↦ 1 + κ a Set.univ) (fun a _ ↦ by simp [measure_ne_top])
  rwa [withDensity_normalize] at h

/-- A kernel whose measures are all finite on each set of a fixed countable measurable cover is
s-finite. The masses of the sets need not be bounded uniformly in the parameter. -/
theorem isSFiniteKernel_of_iUnion_eq_univ (κ : Kernel α β) {s : ℕ → Set β}
    (hs : ∀ n, MeasurableSet (s n)) (hs_univ : ⋃ n, s n = Set.univ)
    (hκ : ∀ a n, κ a (s n) ≠ ∞) : IsSFiniteKernel κ := by
  have hd (n : ℕ) : MeasurableSet (disjointed s n) := .disjointed hs n
  have h_sum : κ = Kernel.sum fun n ↦ κ.restrict (hd n) := by
    ext1 a
    simp_rw [Kernel.sum_apply, Kernel.restrict_apply]
    rw [← Measure.restrict_iUnion (disjoint_disjointed s) hd, iUnion_disjointed, hs_univ,
      Measure.restrict_univ]
  have (n : ℕ) : IsSFiniteKernel (κ.restrict (hd n)) := by
    have (a : α) : IsFiniteMeasure (κ.restrict (hd n) a) := by
      rw [Kernel.restrict_apply, isFiniteMeasure_restrict]
      exact measure_ne_top_of_subset (disjointed_subset s n) (hκ a n)
    exact isSFiniteKernel_of_isFiniteMeasure _
  rw [h_sum]
  infer_instance

/-- Every s-finite kernel has, fibre by fibre, the same null sets as a finite kernel: rescale
its finite pieces so that their mass bounds are summable. This is the kernel counterpart of
`MeasureTheory.Measure.toFinite`. -/
theorem exists_isFiniteKernel_forall_absolutelyContinuous (κ : Kernel α β) [IsSFiniteKernel κ] :
    ∃ η : Kernel α β, IsFiniteKernel η ∧ ∀ a, κ a ≪ η a ∧ η a ≪ κ a := by
  obtain ⟨c, hc0, hc⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun n ↦ (κ.seq n).bound) fun n ↦ (κ.seq n).bound_ne_top
  let η := Kernel.sum fun n ↦ (κ.seq n).withDensity fun _ _ ↦ (c n : ℝ≥0∞)
  have hη (a : α) {s : Set β} (hs : MeasurableSet s) : η a s = ∑' n, c n * κ.seq n a s := by
    rw [Kernel.sum_apply' _ _ hs]
    refine tsum_congr fun n ↦ ?_
    rw [Kernel.withDensity_apply' _ (by fun_prop), MeasureTheory.setLIntegral_const]
  refine ⟨η, ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩, fun a ↦ ⟨.mk fun s hs h ↦ ?_,
    .mk fun s hs h ↦ ?_⟩⟩
  · rw [hη a .univ]
    refine (tsum_le_tsum fun n ↦ ?_).trans hc.le
    rw [mul_comm]
    gcongr
    exact (κ.seq n).measure_le_bound a _
  · rw [hη a hs, tsum_eq_zero_iff] at h
    rw [← κ.measure_sum_seq a, Measure.sum_apply _ hs, tsum_eq_zero_iff]
    exact fun n ↦ (mul_eq_zero.mp (h n)).resolve_left (by simpa using (hc0 n).ne')
  · rw [← κ.measure_sum_seq a, Measure.sum_apply _ hs, tsum_eq_zero_iff] at h
    rw [hη a hs, tsum_eq_zero_iff]
    exact fun n ↦ by rw [h n, mul_zero]

end ProbabilityTheory.Kernel

namespace TauCeti.ProbabilityTheory.Kernel

open _root_.ProbabilityTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}

/-- A measurable family `κ` of measures whose total masses are `μ`-almost everywhere finite agrees
`μ`-almost everywhere with a kernel of finite measures: replace `κ a` by `0` where it is
infinite. -/
theorem exists_isFiniteMeasure_ae_eq {κ : α → Measure β} (hκ : Measurable κ)
    (hfin : ∀ᵐ a ∂μ, κ a Set.univ < ∞) :
    ∃ η : Kernel α β, (∀ a, IsFiniteMeasure (η a)) ∧ ∀ᵐ a ∂μ, η a = κ a := by
  have hκu : Measurable fun a ↦ κ a Set.univ := (Measure.measurable_coe .univ).comp hκ
  have hS : MeasurableSet {a | κ a Set.univ < ∞} := measurableSet_lt hκu measurable_const
  set η : Kernel α β := Kernel.piecewise hS ⟨κ, hκ⟩ 0
  have hη (a : α) : η a = if κ a Set.univ < ∞ then κ a else 0 := by
    simp [η, Kernel.piecewise_apply]
  refine ⟨η, fun a ↦ ?_, ?_⟩
  · rw [hη]
    split_ifs with ha
    exacts [⟨ha⟩, inferInstance]
  · filter_upwards [hfin] with a ha
    simp [hη, ha]

end TauCeti.ProbabilityTheory.Kernel
