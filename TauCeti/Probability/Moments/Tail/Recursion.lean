/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Algebra.Order.Archimedean.Dilation
import TauCeti.MeasureTheory.Integral.LayerCake.Basic

/-!
# A tail recursion gives all moments

Let `X` be a real function on a finite measure space and write `N x = μ.real {ω | x ≤ |X ω|}`
for its tail. Suppose that for some `C` and for every `q ∈ (0, 1)` the recursion
`N (C * x) ≤ q * N x` holds for all large `x`. Then `N x = O(x ^ (-a))` at infinity for every
real `a`. If `AEMeasurable X μ` holds, then `X` has finite moments of every finite order.

For `C > 1`, fix `a` and choose `q` with `q * C ^ a ≤ 1`. Then `x ^ a * N x` does not increase
under the dilation `x ↦ C * x` for large `x`, so it is bounded. For `C ≤ 1` the recursion
forces `N x = 0` for large `x`. The layer-cake formula turns the tail bound into the
integrability of `|X| ^ p` when `AEMeasurable X μ` holds.

## Main statements

* `TauCeti.eventually_measureReal_le_abs_eq_zero_of_tail_le_mul`: for `C ≤ 1` a single
  recursion with `q < 1` makes the tail vanish for large `x`.
* `TauCeti.isBigO_measureReal_le_abs_of_tail_le_mul`: the tail is `O(x ^ (-a))` at
  infinity for every real `a`.
* `TauCeti.memLp_of_tail_le_mul`: if `AEMeasurable X μ` holds, then `X` is in `Lp` for every
  `p ≠ ∞`.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Page numbers are those of the revised version. Cor 1.3.3,
  p. 8 (statement only).
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}
  {C : ℝ}

/-- For `C ≤ 1`, if the tail `N x = μ.real {ω | x ≤ |X ω|}` of a real function on a finite
measure space satisfies `N (C * x) ≤ q * N x` for all large `x`, for one `q < 1`, then `N x = 0`
for all large `x`. -/
theorem eventually_measureReal_le_abs_eq_zero_of_tail_le_mul (hC : C ≤ 1) {q : ℝ} (hq : q < 1)
    (h : ∃ x₀ : ℝ, ∀ x, x₀ < x → μ.real {ω | C * x ≤ |X ω|} ≤ q * μ.real {ω | x ≤ |X ω|}) :
    ∀ᶠ x in atTop, μ.real {ω | x ≤ |X ω|} = 0 := by
  obtain ⟨x₀, hx₀⟩ := h
  filter_upwards [eventually_gt_atTop (max x₀ 0)] with x hx
  have hCx : C * x ≤ x := mul_le_of_le_one_left ((le_max_right x₀ 0).trans hx.le) hC
  have hle : μ.real {ω | x ≤ |X ω|} ≤ q * μ.real {ω | x ≤ |X ω|} :=
    (measureReal_mono (s₁ := {ω | x ≤ |X ω|}) (s₂ := {ω | C * x ≤ |X ω|})
      fun _ hω ↦ hCx.trans hω).trans
      (hx₀ x ((le_max_left x₀ 0).trans_lt hx))
  exact le_antisymm (by nlinarith [measureReal_nonneg (μ := μ) (s := {ω | x ≤ |X ω|})])
    measureReal_nonneg

/-- If the tail `N x = μ.real {ω | x ≤ |X ω|}` of a real function on a finite measure space
satisfies `N (C * x) ≤ q * N x` for all large `x`, for every `q ∈ (0, 1)`, then `N` is
`O(x ^ (-a))` at infinity for every real `a`. -/
theorem isBigO_measureReal_le_abs_of_tail_le_mul
    (h : ∀ q : ℝ, 0 < q → q < 1 → ∃ x₀ : ℝ, ∀ x, x₀ < x →
      μ.real {ω | C * x ≤ |X ω|} ≤ q * μ.real {ω | x ≤ |X ω|}) (a : ℝ) :
    (fun x : ℝ ↦ μ.real {ω | x ≤ |X ω|}) =O[atTop] fun x ↦ x ^ (-a) := by
  set N : ℝ → ℝ := fun x ↦ μ.real {ω | x ≤ |X ω|}
  rcases le_or_gt C 1 with hC | hC
  · exact EventuallyEq.trans_isBigO (eventually_measureReal_le_abs_eq_zero_of_tail_le_mul hC
      (by norm_num : (1 / 2 : ℝ) < 1) (h _ (by norm_num) (by norm_num))) (isBigO_zero _ _)
  set q : ℝ := min (1 / 2) (C ^ a)⁻¹
  have hCa : 0 < C ^ a := rpow_pos_of_pos (zero_lt_one.trans hC) a
  have hq0 : 0 < q := lt_min (by norm_num) (inv_pos.mpr hCa)
  have hqC : C ^ a * q ≤ 1 := by
    calc C ^ a * q ≤ C ^ a * (C ^ a)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hCa.le
      _ = 1 := mul_inv_cancel₀ hCa.ne'
  obtain ⟨x₀, hx₀⟩ := h q hq0 ((min_le_left _ _).trans_lt (by norm_num))
  set x₁ : ℝ := max x₀ 0 + 1
  have hx₁0 : 0 < x₁ := by positivity
  have hx₀₁ : x₀ < x₁ := by linarith [le_max_left x₀ 0]
  set M : ℝ := (x₁ ^ a + (C * x₁) ^ a) * μ.real univ
  have hbound : ∀ x ∈ Ici x₁, x ^ a * N x ≤ M := by
    refine fun x hx ↦ le_of_mem_Ici_of_map_mul_le (g := fun y ↦ y ^ a * N y) hC hx₁0
      (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
    · have hy0 : 0 ≤ y := hx₁0.le.trans hy
      rw [mul_rpow (zero_lt_one.trans hC).le hy0]
      calc C ^ a * y ^ a * N (C * y) ≤ C ^ a * y ^ a * (q * N y) :=
            mul_le_mul_of_nonneg_left (hx₀ y (hx₀₁.trans_le hy)) (by positivity)
        _ = (C ^ a * q) * (y ^ a * N y) := by ring
        _ ≤ y ^ a * N y :=
            mul_le_of_le_one_left (mul_nonneg (by positivity) measureReal_nonneg) hqC
    · have hy0 : 0 < y := hx₁0.trans_le hy.1
      have hpow : y ^ a ≤ x₁ ^ a + (C * x₁) ^ a := by
        rcases le_total 0 a with ha | ha
        · exact (rpow_le_rpow hy0.le hy.2.le ha).trans (le_add_of_nonneg_left (by positivity))
        · exact (rpow_le_rpow_of_nonpos hx₁0 hy.1 ha).trans
            (le_add_of_nonneg_right (by positivity))
      exact mul_le_mul hpow (measureReal_mono (subset_univ _)) measureReal_nonneg
        (hpow.trans' (by positivity))
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop x₁] with x hx
  have hx0 : 0 < x := hx₁0.trans_le hx
  rw [norm_of_nonneg measureReal_nonneg, norm_of_nonneg (by positivity), rpow_neg hx0.le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hbound x hx

/-- **A tail recursion gives all moments.** If the tail `N x = μ.real {ω | x ≤ |X ω|}` of an
almost everywhere measurable real function on a finite measure space satisfies
`N (C * x) ≤ q * N x` for all large `x`, for every `q ∈ (0, 1)`, then `X` is in `Lp` for every
`p ≠ ∞`. -/
theorem memLp_of_tail_le_mul (hX : AEMeasurable X μ)
    (h : ∀ q : ℝ, 0 < q → q < 1 → ∃ x₀ : ℝ, ∀ x, x₀ < x →
      μ.real {ω | C * x ≤ |X ω|} ≤ q * μ.real {ω | x ≤ |X ω|}) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp X p μ := by
  have habs : AEMeasurable (fun ω ↦ |X ω|) μ := continuous_abs.measurable.comp_aemeasurable hX
  have hint : ∀ r : ℝ, 0 < r → Integrable (fun ω ↦ |X ω| ^ r) μ := by
    intro r hr
    rw [integrable_rpow_iff_integrableAtFilter_weighted_tail habs
      (ae_of_all _ fun ω ↦ abs_nonneg (X ω)) hr]
    have hstrict : (fun t : ℝ ↦ μ.real {ω | t < |X ω|}) =O[atTop]
        fun t ↦ μ.real {ω | t ≤ |X ω|} :=
      IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
        rw [one_mul, norm_of_nonneg measureReal_nonneg, norm_of_nonneg measureReal_nonneg]
        exact measureReal_mono fun ω (hω : t < |X ω|) ↦ hω.le)
    have hpow : (fun t : ℝ ↦ t ^ (-(r + 1)) * t ^ (r - 1)) =ᶠ[atTop]
        fun t ↦ t ^ (-(2 : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [← rpow_add ht]
      ring_nf
    have hO := ((hstrict.trans (isBigO_measureReal_le_abs_of_tail_le_mul h (r + 1))).mul
      (isBigO_refl (fun t : ℝ ↦ t ^ (r - 1)) atTop)).trans_eventuallyEq hpow
    exact hO.integrableAtFilter
      (measurable_weighted_tail _ r).aestronglyMeasurable.stronglyMeasurableAtFilter
      (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num))
  intro p hp
  set n : ℕ := ⌈p.toReal⌉₊ + 1 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hmem : MemLp X n μ := by
    rw [← integrable_norm_rpow_iff hX.aestronglyMeasurable (by simp [hn]) (by simp)]
    simpa only [ENNReal.toReal_natCast, norm_eq_abs] using hint n hnpos
  refine hmem.mono_exponent ?_
  rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans (by simp [hn]))

end TauCeti
