/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sums over level points of an antitone function

Let `F` be antitone on `(0, ∞)`. Points `t n > 0`, `n ∈ ℤ`, at which `F` takes the geometric
values `l e ^ (-n a)`, with `a, l > 0`, are *level points* of `F`. A sum of powers of the
`t n` is controlled by an integral of `F` against `ds / s`: writing `t n ^ P₀` as an integral
over `(0, t n]`, only the levels `l e ^ (-n a) ≤ F(s)` contribute at a point `s`, and these form
the tail of a geometric series. Level points of a continuous such `F` exist by
`ContinuousOn.exists_monotone_eq_of_antitoneOn`. This is how the second mean of real
interpolation with an infinite exponent is bounded by the `K`-method norm, after Lions and Peetre.

## Main declarations

* `TauCeti.tsum_indicator_ofReal_exp_le`: the terms `e ^ (-n P₀)` over indices with
  `e ^ (-n a) ≤ y` sum to at most `y ^ (P₀ / a) / (1 - e ^ (-P₀))`.
* `TauCeti.mul_inv_one_sub_exp_neg_le`: `P₀ / (1 - e ^ (-P₀)) ≤ 2 ^ P₀` for `P₀ ≥ 1`.
* `TauCeti.tsum_indicator_Iic_le`: the pointwise bound at `s > 0` of the level-point sum.
* `TauCeti.tsum_ofReal_mul_exp_rpow_le`: the comparison
  `∑ₙ (t n e ^ (-n)) ^ P₀ ≤ 2 ^ P₀ ∫ (s ^ a F(s) / l) ^ (P₀ / a) ds / s`.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

/-- Along the two-sided geometric sequence `e ^ (-n a)`, the terms `e ^ (-n P₀)` over a set of
indices with `e ^ (-n a) ≤ y` sum to at most `y ^ (P₀ / a) / (1 - e ^ (-P₀))`. -/
theorem tsum_indicator_ofReal_exp_le {a P₀ y : ℝ} (ha : 0 < a) (hP₀ : 0 < P₀)
    (hy : 0 < y) {S : Set ℤ} (hS : ∀ n ∈ S, Real.exp (-(n * a)) ≤ y) :
    ∑' n, S.indicator (fun n : ℤ ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))) n ≤
      ENNReal.ofReal (y ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
  set f : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))
  set j : ℤ := ⌈-Real.log y / a⌉
  have hr : 0 < 1 - Real.exp (-P₀) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  -- every index in `S` is at least `j`, and the indices `n ≥ j` are the `j + k`, `k ∈ ℕ`
  have hj (n : ℤ) (hn : n ∈ S) : j ≤ n := Int.ceil_le.2 <| by
    rw [div_le_iff₀ ha, neg_le]
    exact (Real.le_log_iff_exp_le hy).2 (hS n hn)
  have hinj : Function.Injective fun k : ℕ ↦ j + k := fun k k' h ↦ by simpa using h
  have hshift : ∑' n, {n : ℤ | j ≤ n}.indicator f n = ∑' k : ℕ, f (j + k) := by
    rw [← hinj.tsum_eq fun n hn ↦ ?_]
    · exact tsum_congr fun k ↦ indicator_of_mem (by simp) f
    · have hjn : j ≤ n := by
        by_contra h
        exact hn (indicator_of_notMem (s := {n : ℤ | j ≤ n}) h f)
      exact ⟨(n - j).toNat, by simp [Int.toNat_of_nonneg (sub_nonneg.2 hjn)]⟩
  calc ∑' n, S.indicator f n ≤ ∑' n, {n : ℤ | j ≤ n}.indicator f n :=
        tsum_le_tsum fun n ↦ indicator_le_indicator_of_subset (fun m hm ↦ hj m hm)
          (fun _ ↦ bot_le) n
    _ = ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(j * P₀))) * ENNReal.ofReal (Real.exp (-P₀)) ^ k := by
        rw [hshift]
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_natCast_mul, ← Real.exp_add]
        simp only [f]
        congr 2
        push_cast
        ring
    _ = ENNReal.ofReal (Real.exp (-(j * P₀)) * (1 - Real.exp (-P₀))⁻¹) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← ENNReal.ofReal_inv_of_pos hr,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hr.le))
        rw [Real.rpow_def_of_pos hy]
        refine Real.exp_le_exp.2 ?_
        have h1 : -Real.log y ≤ j * a := (div_le_iff₀ ha).1 (Int.le_ceil _)
        rw [mul_div_assoc', le_div_iff₀ ha]
        nlinarith

/-- `P₀ / (1 - e ^ (-P₀)) ≤ 2 ^ P₀` for `P₀ ≥ 1`. -/
theorem mul_inv_one_sub_exp_neg_le {P₀ : ℝ} (hP₀ : 1 ≤ P₀) :
    P₀ * (1 - Real.exp (-P₀))⁻¹ ≤ 2 ^ P₀ := by
  have hr : 0 < 1 - Real.exp (-P₀) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h2 : 1 + P₀ ≤ 2 ^ P₀ := by
    have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hP₀
    norm_num at this
    linarith
  -- `e ^ (-P₀) (P₀ + 1) ≤ e ^ (-P₀) e ^ P₀ = 1`
  have h3 : Real.exp (-P₀) * (P₀ + 1) ≤ 1 :=
    calc Real.exp (-P₀) * (P₀ + 1) ≤ Real.exp (-P₀) * Real.exp P₀ :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp P₀) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← div_eq_mul_inv, div_le_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_right h2 hr.le]

/-- Let `a, l, P₀ > 0`, let `F` be antitone on `(0, ∞)`, and let `t n > 0`, `n ∈ ℤ`, satisfy
`F (t n) = l e ^ (-n a)`. Then at every point `s > 0`,
`∑ₙ e ^ (-n P₀) s ^ P₀ 1_{s ≤ t n} ≤ (s ^ a F(s) / l) ^ (P₀ / a) / (1 - e ^ (-P₀))`.
Only the level points `t n ≥ s` contribute, and for them `l e ^ (-n a) ≤ F(s)`. -/
theorem tsum_indicator_Iic_le {t : ℤ → ℝ} {F : ℝ → ℝ} {a l P₀ : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hP₀ : 0 < P₀) (hF : AntitoneOn F (Ioi 0)) (ht : ∀ n, 0 < t n)
    (hFt : ∀ n, F (t n) = l * Real.exp (-(n * a))) {s : ℝ} (hs : 0 < s) :
    ∑' n, (Iic (t n)).indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-(n * P₀))) * ENNReal.ofReal (s ^ P₀)) s ≤
      ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
  have heq (n : ℤ) : (Iic (t n)).indicator
      (fun s ↦ ENNReal.ofReal (Real.exp (-(n * P₀))) * ENNReal.ofReal (s ^ P₀)) s =
      ENNReal.ofReal (s ^ P₀) *
        {n | s ≤ t n}.indicator (fun n : ℤ ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))) n := by
    by_cases h : s ≤ t n <;> simp [indicator, h, mul_comm]
  have hle (n : ℤ) (hn : n ∈ {n | s ≤ t n}) : l * Real.exp (-(n * a)) ≤ F s := by
    have := hF hs (ht n) hn
    rwa [hFt] at this
  simp_rw [heq, ENNReal.tsum_mul_left]
  rcases le_or_gt (F s) 0 with hFs | hFs
  · have hempty : {n | s ≤ t n} = ∅ := eq_empty_iff_forall_notMem.2 fun n hn ↦ by
      nlinarith [hle n hn, mul_pos hl (Real.exp_pos (-(n * a)))]
    simp [hempty]
  · calc ENNReal.ofReal (s ^ P₀) *
          ∑' n, {n | s ≤ t n}.indicator (fun n : ℤ ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))) n
        ≤ ENNReal.ofReal (s ^ P₀) *
            ENNReal.ofReal ((F s / l) ^ (P₀ / a) * (1 - Real.exp (-P₀))⁻¹) := by
          gcongr
          exact tsum_indicator_ofReal_exp_le ha hP₀ (div_pos hFs hl)
            fun n hn ↦ (le_div_iff₀' hl).2 (hle n hn)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← mul_assoc, mul_div_assoc,
            Real.mul_rpow (Real.rpow_nonneg hs.le _) (div_pos hFs hl).le,
            ← Real.rpow_mul hs.le, mul_div_cancel₀ _ ha.ne']

/-- **Summing over level points.** Let `F` be antitone on `(0, ∞)` and let `t n > 0`, `n ∈ ℤ`, be
points at which `F` takes the values `l e ^ (-n a)`. Then
`∑ₙ (t n e ^ (-n)) ^ P₀ ≤ 2 ^ P₀ ∫ (s ^ a F(s) / l) ^ (P₀ / a) ds / s`: each `t n ^ P₀` is an
integral over `(0, t n]`, and at a point `s` only the levels `l e ^ (-n a) ≤ F(s)` contribute. -/
theorem tsum_ofReal_mul_exp_rpow_le {t : ℤ → ℝ} {F : ℝ → ℝ} {a l P₀ : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hP₀ : 1 ≤ P₀) (hF : AntitoneOn F (Ioi 0)) (ht : ∀ n, 0 < t n)
    (hFt : ∀ n, F (t n) = l * Real.exp (-(n * a))) :
    ∑' n, ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀ ≤
      ENNReal.ofReal (2 ^ P₀) * ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a)) ∂multHaar := by
  have hP₀0 : 0 < P₀ := zero_lt_one.trans_le hP₀
  set g : ℤ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n * P₀)))
  set D : ℝ := (1 - Real.exp (-P₀))⁻¹
  have hD : 0 ≤ D := inv_nonneg.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).le
  -- `(t n e ^ (-n)) ^ P₀ = P₀ e ^ (-n P₀) ∫_{s ≤ t n} s ^ P₀ ds / s`
  have hterm (n : ℤ) : ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀ = ENNReal.ofReal P₀ *
      ∫⁻ s, (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s ∂multHaar := by
    rw [lintegral_indicator measurableSet_Iic, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Iic_multHaar_rpow hP₀0 (ht n), ENNReal.ofReal_rpow_of_nonneg
        (mul_pos (ht n) (Real.exp_pos _)).le hP₀0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hP₀0.le, Real.mul_rpow (ht n).le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    field_simp
  have hpt (s : ℝ) (hs : 0 < s) := tsum_indicator_Iic_le ha hl hP₀0 hF ht hFt hs
  calc ∑' n, ENNReal.ofReal (t n * Real.exp (-n)) ^ P₀
      = ENNReal.ofReal P₀ * ∫⁻ s, ∑' n,
          (Iic (t n)).indicator (fun s ↦ g n * ENNReal.ofReal (s ^ P₀)) s ∂multHaar := by
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_left]
        exact congrArg _ (lintegral_tsum fun n ↦
          (Measurable.indicator (by fun_prop) measurableSet_Iic).aemeasurable).symm
    _ ≤ ENNReal.ofReal P₀ *
          ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a) * D) ∂multHaar :=
        by
          gcongr ENNReal.ofReal P₀ * ?_
          exact lintegral_mono_ae (ae_pos_multHaar.mono hpt)
    _ = ENNReal.ofReal (P₀ * D) *
          ∫⁻ s, ENNReal.ofReal ((s ^ a * F s / l) ^ (P₀ / a)) ∂multHaar := by
        simp_rw [ENNReal.ofReal_mul' hD]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hP₀0.le]
        gcongr
        rw [← ENNReal.ofReal_mul hP₀0.le]
        exact ENNReal.ofReal_le_ofReal (mul_inv_one_sub_exp_neg_le hP₀)

end TauCeti
