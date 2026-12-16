/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Group.Int
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.PSeries.Tail

/-!
# Sums weighted by `(1 + ‖x‖) ^ s`

On a seminormed additive group, the weights `(1 + ‖x‖) ^ s` define the weighted `ℓ²` spaces.
On the circle these correspond, through Fourier coefficients, to the Sobolev spaces `H^s`. This
file records two facts about sums with these weights, stated for unconditional sums in `ℝ≥0∞`,
and the corresponding tail bound on `ℤ` for the weights `|k| ^ (2 m)`.

## Main statements

* `TauCeti.sq_tsum_le_tsum_one_add_norm_rpow_mul`: by the Cauchy–Schwarz inequality, a weighted
  `ℓ²` family is summable whenever the weights `(1 + ‖x‖) ^ (-2 s)` are:
  `(∑' x, h x) ^ 2 ≤ (∑' x, (1 + ‖x‖) ^ (-2 s)) * ∑' x, ((1 + ‖x‖) ^ s * h x) ^ 2`.
* `TauCeti.ofReal_sq_one_add_abs_rpow_mul_norm`: on `ℤ`, the real weighted square
  `((1 + |n|) ^ s * ‖v‖) ^ 2` in `ℝ≥0∞` is `((1 + ‖n‖) ^ s * ‖v‖ₑ) ^ 2`. This converts between
  real weighted sums on `ℤ` and the `ℝ≥0∞` sums used here.
* `TauCeti.sq_tsum_compl_Icc_le`: with the weights `|k| ^ (2 m)` instead, for `m > 1 / 2` and
  `N ≥ 1`, the square of the sum of an `ℝ≥0∞`-valued family over the integers outside `[-N, N]`
  is at most `2 / (2 m - 1) * N ^ (1 - 2 m)` times its weighted sum of squares over the
  same omitted frequencies.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- **Weighted `ℓ²` bounds `ℓ¹`.** By the Cauchy–Schwarz inequality,
`(∑' x, h x) ^ 2 ≤ (∑' x, (1 + ‖x‖) ^ (-2 s)) * ∑' x, ((1 + ‖x‖) ^ s * h x) ^ 2`
for every family `h` in `ℝ≥0∞`. On `ℤ` the first factor is finite for `s > 1 / 2`
(`TauCeti.summable_one_add_abs_int_rpow`). -/
theorem sq_tsum_le_tsum_one_add_norm_rpow_mul {G : Type*} [SeminormedAddGroup G] (s : ℝ)
    (h : G → ℝ≥0∞) :
    (∑' x, h x) ^ 2 ≤ (∑' x : G, ENNReal.ofReal ((1 + ‖x‖) ^ (-2 * s))) *
      ∑' x, (ENNReal.ofReal ((1 + ‖x‖) ^ s) * h x) ^ 2 := by
  have hw (x : G) : 0 < 1 + ‖x‖ := by positivity
  -- Weighted Cauchy–Schwarz with the weights `(1 + ‖x‖) ^ (2 s)`.
  have hinv (x : G) : (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * s)))⁻¹ =
      ENNReal.ofReal ((1 + ‖x‖) ^ (-2 * s)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (hw x) _), neg_mul,
      Real.rpow_neg (hw x).le]
  have hsq (x : G) : ENNReal.ofReal ((1 + ‖x‖) ^ (2 * s)) * h x ^ 2 =
      (ENNReal.ofReal ((1 + ‖x‖) ^ s) * h x) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg (hw x).le s), mul_comm (2 : ℝ)]
    congr 2
    exact Real.rpow_mul_natCast (hw x).le s 2
  simpa only [hinv, hsq] using sq_tsum_le_tsum_inv_mul_tsum_mul_sq h
    (fun x ↦ ENNReal.ofReal ((1 + ‖x‖) ^ (2 * s)))
    (fun x ↦ (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hw x) _)).ne')
    fun _ ↦ ENNReal.ofReal_ne_top

/-- On `ℤ`, the real weighted square `((1 + |n|) ^ s * ‖v‖) ^ 2`, viewed in `ℝ≥0∞`, is
`((1 + ‖n‖) ^ s * ‖v‖ₑ) ^ 2`. -/
theorem ofReal_sq_one_add_abs_rpow_mul_norm {X : Type*} [SeminormedAddGroup X] (s : ℝ) (n : ℤ)
    (v : X) :
    ENNReal.ofReal (((1 + |(n : ℝ)|) ^ s * ‖v‖) ^ 2) =
      (ENNReal.ofReal ((1 + ‖n‖) ^ s) * ‖v‖ₑ) ^ 2 := by
  rw [Int.norm_eq_abs, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_norm]

/-- The square of a sum over the integers outside `[-N, N]` is bounded by the weighted sum of
squares over the same omitted frequencies with the weights `|k| ^ (2 m)`, multiplied by
`2 / (2 * m - 1) * N ^ (1 - 2 * m)`, for `m > 1 / 2` and `N ≥ 1`. This follows from the
Cauchy–Schwarz inequality and the tail bound
`∑_{|k| > N} |k| ^ (-2 m) ≤ 2 N ^ (1 - 2 m) / (2 m - 1)`. -/
theorem sq_tsum_compl_Icc_le (a : ℤ → ℝ≥0∞) {m : ℝ} (hm : 1 / 2 < m) {N : ℕ}
    (hN : 1 ≤ N) :
    (∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, a k) ^ 2 ≤
      ENNReal.ofReal (2 / (2 * m - 1) * (N : ℝ) ^ (1 - 2 * m)) *
        ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
          ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)) * a k ^ 2 := by
  have hpos (k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) : 0 < |((k : ℤ) : ℝ)| ^ (2 * m) := by
    refine Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 fun h0 ↦ k.property ?_)) _
    rw [h0, Finset.mem_Icc]
    omega
  refine (sq_tsum_le_tsum_inv_mul_tsum_mul_sq
    (ι := {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) (fun k ↦ a k)
    (fun k ↦ ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)))
    (fun k ↦ (ENNReal.ofReal_pos.2 (hpos k)).ne') fun k ↦ ENNReal.ofReal_ne_top).trans ?_
  gcongr
  have hs : Summable fun k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N} ↦
      |((k : ℤ) : ℝ)| ^ (-(2 * m)) :=
    (Real.summable_abs_int_rpow (by linarith)).subtype _
  calc ∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
        (ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)))⁻¹
      = ENNReal.ofReal (∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N},
          |((k : ℤ) : ℝ)| ^ (-(2 * m))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
        exact tsum_congr fun k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N} ↦ by
          rw [← ENNReal.ofReal_inv_of_pos (hpos k), Real.rpow_neg (abs_nonneg _)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal
        ((tsum_compl_Icc_abs_int_rpow_neg_le (by linarith) hN).trans_eq ?_)
      ring

end TauCeti
