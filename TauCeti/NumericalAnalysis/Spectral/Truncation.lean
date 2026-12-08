/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.PSeries.Tail

/-!
# Truncation of a Fourier series in the maximum norm

Let `u` be a continuous function on the circle `AddCircle T` with Fourier coefficients `û_k`, and
let `P_N u = ∑_{|k| ≤ N} û_k e_k` be the symmetric truncation of its Fourier series. For
`m > 1 / 2` and `N ≥ 1` the truncation error is bounded at every point `x` by the seminorm
`|u|_m ^ 2 = ∑_k |k| ^ (2 m) |û_k| ^ 2`:

`|u x - P_N u x| ^ 2 ≤ 2 / (2 m - 1) * N ^ (1 - 2 m) * |u|_m ^ 2`.

The inequality is stated in `ℝ≥0∞`, so that no summability hypothesis is needed: if the seminorm
is infinite there is nothing to prove, and if it is finite the Fourier coefficients are summable
and the Fourier series converges to `u` at every point.

The proof bounds the error by the tail `∑_{|k| > N} |û_k|`, applies the Cauchy–Schwarz inequality
with the weights `|k| ^ (2 m)`, and bounds `∑_{|k| > N} |k| ^ (-2 m)` by
`2 N ^ (1 - 2 m) / (2 m - 1)` (`TauCeti.tsum_abs_int_rpow_neg_le`). The last sum counts both signs
of `k`, which gives the constant `2 / (2 m - 1)`; the cited source prints `1 / (2 m - 1)`, which
is the bound for the sum over one sign only.

## Main results

* `TauCeti.enorm_sub_sum_fourierCoeff_le_tsum`: for every finite set `s` of frequencies,
  `|u x - ∑_{k ∈ s} û_k e_k x| ≤ ∑_{k ∉ s} |û_k|`.
* `TauCeti.norm_sub_truncation_sq_le`: the bound of the truncation error in the maximum norm.

## References

* J. Shen, T. Tang, L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, Theorem 2.2, (2.49), p. 35, with the seminorm (2.46), p. 34.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **A partial sum of a Fourier series misses at most the remaining coefficients.** For a
continuous function `u` on the circle and a finite set `s` of frequencies,
`|u x - ∑_{k ∈ s} û_k e_k x| ≤ ∑_{k ∉ s} |û_k|` at every point `x`. No summability is assumed:
the right side may be infinite. -/
theorem enorm_sub_sum_fourierCoeff_le_tsum (u : C(AddCircle T, ℂ)) (s : Finset ℤ)
    (x : AddCircle T) :
    ‖u x - ∑ k ∈ s, AddCircle.fourierCoeff u k • AddCircle.fourier k x‖ₑ ≤
      ∑' k : {k : ℤ // k ∉ s}, ‖AddCircle.fourierCoeff u k‖ₑ := by
  by_cases htop : ∑' k : {k : ℤ // k ∉ s}, ‖AddCircle.fourierCoeff u k‖ₑ = ∞
  · rw [htop]
    exact le_top
  have hs : Summable fun k : {k : ℤ // k ∉ s} ↦ ‖AddCircle.fourierCoeff u k‖ := by
    simpa only [toReal_eNorm] using ENNReal.summable_toReal htop
  have hsum : HasSum (fun k : ℤ ↦ AddCircle.fourierCoeff u k • AddCircle.fourier k x) (u x) :=
    AddCircle.hasSum_fourier_series_apply_of_summable
      (((Finset.summable_compl_iff (f := fun k : ℤ ↦ ‖AddCircle.fourierCoeff u k‖) s).1
        hs).of_norm) x
  have htail : HasSum
      (fun k : {k : ℤ // k ∉ s} ↦ AddCircle.fourierCoeff u k • AddCircle.fourier k x)
      (u x - ∑ k ∈ s, AddCircle.fourierCoeff u k • AddCircle.fourier k x) :=
    (Finset.hasSum_compl_iff (f := fun k : ℤ ↦ AddCircle.fourierCoeff u k •
      AddCircle.fourier k x) s).2 (by rwa [sub_add_cancel])
  have hnorm (k : ℤ) :
      ‖AddCircle.fourierCoeff u k • AddCircle.fourier k x‖ = ‖AddCircle.fourierCoeff u k‖ := by
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  have hs' : Summable fun k : {k : ℤ // k ∉ s} ↦
      ‖AddCircle.fourierCoeff u k • AddCircle.fourier k x‖ := by
    simpa only [hnorm] using hs
  rw [← htail.tsum_eq, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs')).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs']
  exact tsum_congr fun k ↦ by rw [hnorm, ofReal_norm]

/-- The square of a sum over the integers outside `[-N, N]` is bounded by the weighted sum of
squares with the weights `|k| ^ (2 m)`, for `m > 1 / 2` and `N ≥ 1`: the Cauchy–Schwarz
inequality and the tail bound `∑_{|k| > N} |k| ^ (-2 m) ≤ 2 N ^ (1 - 2 m) / (2 m - 1)`. -/
private theorem sq_tsum_compl_Icc_le (a : ℤ → ℝ≥0∞) {m : ℝ} (hm : 1 / 2 < m) {N : ℕ}
    (hN : 1 ≤ N) :
    (∑' k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}, a k) ^ 2 ≤
      ENNReal.ofReal (2 / (2 * m - 1) * (N : ℝ) ^ (1 - 2 * m)) *
        ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * a k ^ 2 := by
  have hpos (k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) : 0 < |((k : ℤ) : ℝ)| ^ (2 * m) := by
    refine Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 fun h0 ↦ k.property ?_)) _
    rw [h0, Finset.mem_Icc]
    omega
  refine (ENNReal.sq_tsum_le_tsum_inv_mul_tsum_mul_sq
    (ι := {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N}) (fun k ↦ a k)
    (fun k ↦ ENNReal.ofReal (|((k : ℤ) : ℝ)| ^ (2 * m)))
    (fun k ↦ (ENNReal.ofReal_pos.2 (hpos k)).ne') fun k ↦ ENNReal.ofReal_ne_top).trans ?_
  gcongr
  · have hs : Summable fun k : {k : ℤ // k ∉ Finset.Icc (-(N : ℤ)) N} ↦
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
            ((tsum_abs_int_rpow_neg_le (by linarith) hN).trans_eq ?_)
          ring
  · exact tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun k : ℤ ↦ ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * a k ^ 2

/-- **The truncation error of a Fourier series in the maximum norm.** For a continuous function
`u` on the circle, `m > 1 / 2` and `N ≥ 1`, the symmetric truncation `P_N u = ∑_{|k| ≤ N} û_k e_k`
satisfies `|u x - P_N u x| ^ 2 ≤ 2 / (2 m - 1) * N ^ (1 - 2 m) * ∑_k |k| ^ (2 m) |û_k| ^ 2` at
every point `x`. Both sides are in `ℝ≥0∞`; the right side may be infinite. -/
theorem norm_sub_truncation_sq_le (u : C(AddCircle T, ℂ)) {m : ℝ} (hm : 1 / 2 < m) {N : ℕ}
    (hN : 1 ≤ N) (x : AddCircle T) :
    ‖u x - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        AddCircle.fourierCoeff u k • AddCircle.fourier k x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 / (2 * m - 1) * (N : ℝ) ^ (1 - 2 * m)) *
        ∑' k : ℤ, ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) * ‖AddCircle.fourierCoeff u k‖ₑ ^ 2 :=
  (pow_le_pow_left₀ zero_le (enorm_sub_sum_fourierCoeff_le_tsum u _ x) 2).trans
    (sq_tsum_compl_Icc_le (fun k ↦ ‖AddCircle.fourierCoeff u k‖ₑ) hm hN)

end TauCeti
