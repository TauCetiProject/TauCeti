/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# `Lᵖ` bounds from geometric decay of superlevel sets

Let `f` take values in `[0, ∞]` and suppose that raising a positive level `t` by a fixed step
`a` multiplies the measure of the superlevel set by at most `η`:
`μ {t + a < f} ≤ η μ {t < f}` for every `t > 0`. Iterating, and letting `t` decrease to zero,
the superlevel set at `j a` has measure at most `ηʲ μ {0 < f}`
(`TauCeti.measure_natCast_mul_lt_le_pow_mul`). If `f` vanishes almost everywhere off a set `A`
and `a > 0`, then for every `p ≥ 1`
`‖f‖ₚ ≤ (1 - η ^ (1 / p))⁻¹ a μ(A) ^ (1 / p)`
(`TauCeti.eLpNorm_le_of_measure_add_lt_le_mul`), a finite bound when `η < 1`, `p < ∞` and
`μ(A) < ∞`.

This is the step of the John–Nirenberg inequality that turns a recursive tail estimate, obtained
for instance from successive crossings of an oscillation level, into a moment bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 187–191.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {a : ℝ≥0} {η : ℝ≥0∞}

/-- Iterating a one-step tail recursion from a positive level `t`. -/
private theorem measure_add_natCast_mul_lt_le_pow_mul
    (h : ∀ t : ℝ≥0, 0 < t → μ {x | (t + a : ℝ≥0∞) < f x} ≤ η * μ {x | (t : ℝ≥0∞) < f x})
    {t : ℝ≥0} (ht : 0 < t) (j : ℕ) :
    μ {x | (t + j * a : ℝ≥0∞) < f x} ≤ η ^ j * μ {x | (t : ℝ≥0∞) < f x} := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := h (t + j * a) (ht.trans_le le_self_add)
    push_cast at hstep
    calc μ {x | (t + (j + 1 : ℕ) * a : ℝ≥0∞) < f x}
        = μ {x | (t + j * a + a : ℝ≥0∞) < f x} := by push_cast; ring_nf
      _ ≤ η * μ {x | (t + j * a : ℝ≥0∞) < f x} := hstep
      _ ≤ η * (η ^ j * μ {x | (t : ℝ≥0∞) < f x}) := by gcongr
      _ = η ^ (j + 1) * μ {x | (t : ℝ≥0∞) < f x} := by rw [pow_succ]; ring

/-- **Geometric decay of superlevel sets.** If raising every positive level by `a` multiplies the
measure of the superlevel set of `f` by at most `η`, then the superlevel set at `j a` has measure
at most `η ^ j` times that of `{0 < f}`. -/
theorem measure_natCast_mul_lt_le_pow_mul
    (h : ∀ t : ℝ≥0, 0 < t → μ {x | (t + a : ℝ≥0∞) < f x} ≤ η * μ {x | (t : ℝ≥0∞) < f x})
    (j : ℕ) :
    μ {x | (j * a : ℝ≥0∞) < f x} ≤ η ^ j * μ {x | 0 < f x} := by
  -- Approach the level `j a` from above along `t = 1 / (n + 1)`.
  set s : ℕ → Set α := fun n ↦ {x | ((1 / (n + 1 : ℝ≥0) : ℝ≥0) + j * a : ℝ≥0∞) < f x}
  have hs : Monotone s := by
    intro m n hmn x hx
    simp only [s, mem_ofPred_eq] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    gcongr
  have hsub : {x | (j * a : ℝ≥0∞) < f x} ⊆ ⋃ n, s n := by
    intro x hx
    obtain ⟨r, hr, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hlt⟩
    rw [add_comm]
    gcongr
  calc μ {x | (j * a : ℝ≥0∞) < f x} ≤ μ (⋃ n, s n) := measure_mono hsub
    _ = ⨆ n, μ (s n) := hs.measure_iUnion
    _ ≤ η ^ j * μ {x | 0 < f x} := iSup_le fun n ↦
      (measure_add_natCast_mul_lt_le_pow_mul h (by positivity) j).trans <|
        by gcongr; exact bot_le

omit [MeasurableSpace α] in
/-- Pointwise, `f ≤ a ∑ⱼ 1_{j a < f}` for a positive step `a`. -/
private theorem le_tsum_indicator_natCast_mul_lt (ha : 0 < a) (x : α) :
    f x ≤ ∑' j : ℕ, {y | (j * a : ℝ≥0∞) < f y}.indicator (fun _ ↦ (a : ℝ≥0∞)) x := by
  have ha' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  rcases eq_or_ne (f x) ∞ with hfx | hfx
  · have hj (j : ℕ) : {y | (j * a : ℝ≥0∞) < f y}.indicator (fun _ ↦ (a : ℝ≥0∞)) x = a := by
      simp [hfx, ENNReal.mul_lt_top]
    simp [hj, ENNReal.tsum_const_eq_top_of_ne_zero ha', hfx]
  -- Count the levels `j a` with `j < ⌈f x / a⌉₊`; each lies strictly below `f x`.
  set N : ℕ := ⌈(f x / a).toNNReal⌉₊
  have hlt (j : ℕ) (hj : j < N) : (j * a : ℝ≥0∞) < f x := by
    have hjx : (j : ℝ≥0∞) < f x / a := by
      have := Nat.lt_ceil.mp hj
      rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (ENNReal.div_ne_top hfx ha')] at this
    calc (j * a : ℝ≥0∞) < f x / a * a := ENNReal.mul_lt_mul_left ha' ENNReal.coe_ne_top hjx
      _ = f x := ENNReal.div_mul_cancel ha' ENNReal.coe_ne_top
  calc f x = f x / a * a := (ENNReal.div_mul_cancel ha' ENNReal.coe_ne_top).symm
    _ ≤ N * a := by
      gcongr
      rw [← ENNReal.coe_toNNReal (ENNReal.div_ne_top hfx ha')]
      exact_mod_cast Nat.le_ceil _
    _ = ∑ j ∈ Finset.range N, {y | (j * a : ℝ≥0∞) < f y}.indicator (fun _ ↦ (a : ℝ≥0∞)) x := by
      rw [Finset.sum_congr rfl fun j hj ↦ indicator_of_mem (hlt j (Finset.mem_range.1 hj)) _]
      simp
    _ ≤ _ := sum_le_tsum _

/-- **`Lᵖ` bound from a geometric tail recursion.** Let `f` vanish almost everywhere off `A`, and
suppose that raising every positive level by a step `a > 0` multiplies the measure of the
superlevel set of `f` by at most `η`. Then for `1 ≤ p`,
`‖f‖ₚ ≤ (1 - η ^ (1 / p))⁻¹ a μ(A) ^ (1 / p)`. The bound is finite when `η < 1`, `p < ∞` and
`μ A < ∞`. -/
theorem eLpNorm_le_of_measure_add_lt_le_mul {A : Set α} (hf : AEMeasurable f μ)
    (hA : ∀ᵐ x ∂μ, x ∉ A → f x = 0) (ha : 0 < a)
    (h : ∀ t : ℝ≥0, 0 < t → μ {x | (t + a : ℝ≥0∞) < f x} ≤ η * μ {x | (t : ℝ≥0∞) < f x})
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p μ ≤ (1 - η ^ (1 / p.toReal))⁻¹ * a * μ A ^ (1 / p.toReal) := by
  have hr : 0 ≤ 1 / p.toReal := by positivity
  have hsupp : μ {x | 0 < f x} ≤ μ A := measure_mono_ae <| hA.mono fun x hx hfx ↦
    by_contra fun hxA ↦ (hfx : 0 < f x).ne' (hx hxA)
  calc eLpNorm f p μ
      ≤ eLpNorm (fun x ↦ ∑' j : ℕ, {y | (j * a : ℝ≥0∞) < f y}.indicator
          (fun _ ↦ (a : ℝ≥0∞)) x) p μ :=
        eLpNorm_mono_eNorm hf.aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using le_tsum_indicator_natCast_mul_lt ha x
    _ ≤ ∑' j : ℕ, (a : ℝ≥0∞) * μ {y | (j * a : ℝ≥0∞) < f y} ^ (1 / p.toReal) :=
        eLpNorm_tsum_indicator_const_le
          (fun j ↦ nullMeasurableSet_lt aemeasurable_const hf) _ hp
    _ ≤ ∑' j : ℕ, (a : ℝ≥0∞) * ((η ^ (1 / p.toReal)) ^ j * μ A ^ (1 / p.toReal)) := by
        gcongr with j
        calc μ {y | (j * a : ℝ≥0∞) < f y} ^ (1 / p.toReal)
            ≤ (η ^ j * μ A) ^ (1 / p.toReal) := by
              gcongr
              exact (measure_natCast_mul_lt_le_pow_mul h j).trans (by gcongr)
          _ = (η ^ (1 / p.toReal)) ^ j * μ A ^ (1 / p.toReal) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_natCast,
                ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (j : ℝ)]
    _ = (1 - η ^ (1 / p.toReal))⁻¹ * a * μ A ^ (1 / p.toReal) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
        ring

end TauCeti
