/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Measures of integer slabs

The measure of a null-measurable set is the sum of its measures in the integer slabs of
a measurable real-valued function (`TauCeti.measure_eq_tsum_inter_preimage_Ico`).
A function constant on each integer unit interval has Lebesgue integral equal to the sum
of its values at the integers (`TauCeti.lintegral_eq_tsum_intCast_of_constant_on_Ico`).
For any set function, this gives a sum over integer superlevel sets
(`TauCeti.lintegral_setOf_lt_intCast_eq_tsum`).

On `(0, ∞)` the cells are `(m, m + 1]` for `m : ℕ`, the sets where `⌈x⌉₊ = m + 1`
(`TauCeti.mem_Ioc_natCast_iff_ceil_eq`): an integral over `(0, ∞)` is the sum of the integrals
over these cells (`TauCeti.setLIntegral_Ioi_eq_tsum_Ioc`), and also the sum of the integrals over
the cells `[m, m + 1)` (`TauCeti.setLIntegral_Ioi_eq_tsum_Ico`). The step function
`TauCeti.stepOfSeq a` of a sequence `a` equals `a m` on `(m, m + 1]` and `a 0` on `(-∞, 0]`, and
`∫₀^∞ g (stepOfSeq a x) dx = ∑ₘ g (a m)` (`TauCeti.setLIntegral_Ioi_stepOfSeq`). The integral over
`(m, ∞)` is the sum over the indices from `m` on (`TauCeti.setLIntegral_Ioi_natCast_stepOfSeq`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The measure of `T` is the sum of the measures of its slices `m ≤ f x < m + 1`, for
`m ∈ ℤ`. -/
theorem measure_eq_tsum_inter_preimage_Ico {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) {T : Set α} (hT : NullMeasurableSet T μ) :
    μ T = ∑' m : ℤ, μ (T ∩ f ⁻¹' Ico (m : ℝ) (m + 1)) := by
  rw [← measure_iUnion₀, ← inter_iUnion, ← preimage_iUnion, iUnion_Ico_intCast ℝ, preimage_univ,
    inter_univ]
  · exact fun m m' h ↦ ((pairwise_disjoint_Ico_intCast ℝ h).preimage f).aedisjoint.mono
      inter_subset_right inter_subset_right
  · exact fun m ↦ hT.inter ((hf measurableSet_Ico).nullMeasurableSet)

/-- A function constant on each integer unit interval has Lebesgue integral equal to the
sum of its values at the integers. No measurability assumption is needed. -/
theorem lintegral_eq_tsum_intCast_of_constant_on_Ico {f : ℝ → ℝ≥0∞}
    (hf : ∀ (n : ℤ) (t : ℝ), t ∈ Ico (n : ℝ) (n + 1) → f t = f n) :
    ∫⁻ t, f t = ∑' n : ℤ, f n := by
  rw [← setLIntegral_univ, ← iUnion_Ico_intCast ℝ,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwise_disjoint_Ico_intCast ℝ)]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ hf n t ht),
    setLIntegral_const, Real.volume_Ico]
  simp

/-- For an integer-valued height and any set function, the Lebesgue integral over real
superlevel sets equals the sum over integer superlevel sets `{x | n < m x}`. -/
theorem lintegral_setOf_lt_intCast_eq_tsum {E : Type*} (m : E → ℤ)
    (F : Set E → ℝ≥0∞) :
    ∫⁻ t, F {x | t < (m x : ℝ)} = ∑' n : ℤ, F {x | n < m x} := by
  calc
    _ = ∑' n : ℤ, F {x | (n : ℝ) < (m x : ℝ)} :=
      lintegral_eq_tsum_intCast_of_constant_on_Ico fun n t ht ↦ by
        have hsets : {x | t < (m x : ℝ)} = {x | n < m x} := by
          ext x
          simp only [mem_ofPred_eq, ← Int.floor_lt, Int.floor_eq_on_Ico n t ht]
        rw [hsets]
        simp only [Int.cast_lt]
    _ = _ := tsum_congr fun n ↦ by simp only [Int.cast_lt]

/-- A constant has integral `c` over a half-open interval of length one. -/
theorem setLIntegral_Ioc_add_one_const (a : ℝ) (c : ℝ≥0∞) : ∫⁻ _ in Ioc a (a + 1), c = c := by
  rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- A constant has integral `c` over a half-open interval of length one. -/
theorem setLIntegral_Ico_add_one_const (a : ℝ) (c : ℝ≥0∞) : ∫⁻ _ in Ico a (a + 1), c = c := by
  rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- The cell `(m, m + 1]` is the set where `⌈x⌉₊ = m + 1`. -/
theorem mem_Ioc_natCast_iff_ceil_eq {x : ℝ} {m : ℕ} :
    x ∈ Ioc (m : ℝ) (m + 1) ↔ ⌈x⌉₊ = m + 1 := by
  rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
  simp only [Nat.add_sub_cancel, Nat.cast_add_one, mem_Ioc]

/-- An integral over `(0, ∞)` is the sum of the integrals over the cells `(m, m + 1]`. -/
theorem setLIntegral_Ioi_eq_tsum_Ioc (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, f x = ∑' m : ℕ, ∫⁻ x in Ioc (m : ℝ) (m + 1), f x := by
  have hU : ⋃ m : ℕ, Ioc (m : ℝ) (m + 1) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioc_natCast_iff_ceil_eq, mem_Ioi]
    rw [← Nat.ceil_pos]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.succ_pos, fun h ↦ ⟨⌈x⌉₊ - 1, (Nat.sub_add_cancel h).symm⟩⟩
  have hd : Pairwise fun m n : ℕ ↦ Disjoint (Ioc (m : ℝ) (m + 1)) (Ioc (n : ℝ) (n + 1)) :=
    fun m n hmn ↦
    disjoint_left.2 fun x hm hn ↦ hmn <| by
      rw [mem_Ioc_natCast_iff_ceil_eq] at hm hn
      omega
  rw [← hU, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hd]

/-- An integral over `(0, ∞)` is the sum of the integrals over the cells `[m, m + 1)`: their
union is `[0, ∞)`, which differs from `(0, ∞)` by a null set. -/
theorem setLIntegral_Ioi_eq_tsum_Ico (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, f x = ∑' m : ℕ, ∫⁻ x in Ico (m : ℝ) (m + 1), f x := by
  have hU : ⋃ m : ℕ, Ico (m : ℝ) (m + 1) = Ici 0 := by
    ext x
    simp only [mem_iUnion, mem_Ico, mem_Ici]
    exact ⟨fun ⟨m, hm, _⟩ ↦ m.cast_nonneg.trans hm,
      fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩⟩
  have hd : Pairwise fun m n : ℕ ↦ Disjoint (Ico (m : ℝ) (m + 1)) (Ico (n : ℝ) (n + 1)) :=
    fun m n hmn ↦ disjoint_left.2 fun x hm hn ↦ hmn <| by
      have h₁ : (m : ℝ) < n + 1 := hm.1.trans_lt hn.2
      have h₂ : (n : ℝ) < m + 1 := hn.1.trans_lt hm.2
      norm_cast at h₁ h₂
      omega
  rw [setLIntegral_congr Ioi_ae_eq_Ici, ← hU, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hd]

/-- The step function of a sequence `a`, equal to `a m` on the cell `(m, m + 1]`; its value on
`(-∞, 0]` is `a 0`. -/
noncomputable def stepOfSeq {α : Type*} (a : ℕ → α) (x : ℝ) : α := a (⌈x⌉₊ - 1)

/-- The defining formula of `TauCeti.stepOfSeq`. -/
theorem stepOfSeq_def {α : Type*} (a : ℕ → α) (x : ℝ) : stepOfSeq a x = a (⌈x⌉₊ - 1) := (rfl)

/-- The step function of `a` equals `a 0` on `(-∞, 0]`. -/
@[simp]
theorem stepOfSeq_of_nonpos {α : Type*} (a : ℕ → α) {x : ℝ} (hx : x ≤ 0) :
    stepOfSeq a x = a 0 := by
  rw [stepOfSeq_def, Nat.ceil_eq_zero.2 hx, Nat.zero_sub]

/-- The step function of `a` equals `a m` on the cell `(m, m + 1]`. -/
theorem stepOfSeq_of_mem {α : Type*} {a : ℕ → α} {m : ℕ} {x : ℝ}
    (hx : x ∈ Ioc (m : ℝ) (m + 1)) : stepOfSeq a x = a m := by
  rw [stepOfSeq_def, mem_Ioc_natCast_iff_ceil_eq.1 hx, Nat.add_sub_cancel]

grind_pattern stepOfSeq_of_mem => stepOfSeq a x, x ∈ Ioc (m : ℝ) (m + 1)

/-- The step function of `a` takes the value `a m` at `m + 1`. -/
@[simp]
theorem stepOfSeq_natCast_add_one {α : Type*} (a : ℕ → α) (m : ℕ) :
    stepOfSeq a (m + 1) = a m :=
  stepOfSeq_of_mem (right_mem_Ioc.2 (lt_add_one _))

/-- Two sequences have equal step functions exactly when they are equal. -/
@[simp]
theorem stepOfSeq_inj {α : Type*} {a b : ℕ → α} : stepOfSeq a = stepOfSeq b ↔ a = b := by
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ congrArg stepOfSeq h⟩
  simpa only [stepOfSeq_natCast_add_one] using congrFun h ((m : ℝ) + 1)

/-- Taking the step function of a sequence commutes with postcomposition. -/
theorem stepOfSeq_comp {α β : Type*} (g : α → β) (a : ℕ → α) :
    stepOfSeq (g ∘ a) = g ∘ stepOfSeq a := by
  ext x
  simp only [stepOfSeq_def, Function.comp_apply]

/-- The step function of a sequence is measurable. -/
@[fun_prop]
theorem measurable_stepOfSeq {α : Type*} [MeasurableSpace α] (a : ℕ → α) :
    Measurable (stepOfSeq a) :=
  (measurable_from_nat (f := fun k ↦ a (k - 1))).comp Nat.measurable_ceil

/-- The integral over `(0, ∞)` of a function of the step function of `a` is the sum of its
values at the terms of `a`: `∫₀^∞ g (stepOfSeq a x) dx = ∑ₘ g (a m)`. -/
theorem setLIntegral_Ioi_stepOfSeq {α : Type*} (a : ℕ → α) (g : α → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, g (stepOfSeq a x) = ∑' m, g (a m) := by
  rw [setLIntegral_Ioi_eq_tsum_Ioc]
  refine tsum_congr fun m ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [stepOfSeq_of_mem hx],
    setLIntegral_Ioc_add_one_const]

/-- The integral over `(m, ∞)` of a function of the step function of `a` is the sum of its values at
the terms of `a` from the index `m` on: `∫ₘ^∞ g (stepOfSeq a x) dx = ∑ₖ g (a (m + k))`. -/
theorem setLIntegral_Ioi_natCast_stepOfSeq {α : Type*} (a : ℕ → α) (g : α → ℝ≥0∞) (m : ℕ) :
    ∫⁻ x in Ioi (m : ℝ), g (stepOfSeq a x) = ∑' k, g (a (m + k)) := by
  rw [← setLIntegral_Ioi_stepOfSeq (fun k ↦ a (m + k)) g, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_right_eq_self _ (m : ℝ)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 < x
  · have hceil : ⌈x + m⌉₊ - 1 = m + (⌈x⌉₊ - 1) := by
      have := Nat.ceil_pos.2 hx
      rw [Nat.ceil_add_natCast hx.le]
      omega
    simp [indicator, hx, stepOfSeq_def, hceil]
  · simp [indicator, hx]

end TauCeti
