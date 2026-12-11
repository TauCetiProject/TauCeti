/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.WeightedSum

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
`2 N ^ (1 - 2 m) / (2 m - 1)` (`TauCeti.tsum_compl_Icc_abs_int_rpow_neg_le`). The last sum
counts both signs of `k`, which gives the constant `2 / (2 m - 1)`; the cited source prints
`1 / (2 m - 1)`, which is the bound for the sum over one sign only.

The first step is `ContinuousMap.eNorm_sub_sum_fourierCoeff_smul_fourier_le_tsum_compl`, from
`TauCeti.Analysis.Fourier.AddCircle`; the last two are `TauCeti.sq_tsum_compl_Icc_le`, from
`TauCeti.Analysis.Normed.Lp.WeightedSum`.

## Main results

* `ContinuousMap.norm_sub_truncation_sq_le`: the bound of the truncation error in the maximum norm.

## References

* J. Shen, T. Tang, L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, Theorem 2.2, (2.49), p. 35, with the seminorm (2.46), p. 34.
-/

public section

open scoped ENNReal

namespace ContinuousMap

variable {T : ℝ} [hT : Fact (0 < T)]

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
  calc
    _ ≤ ‖u - ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        AddCircle.fourierCoeff u k • AddCircle.fourier k‖ₑ ^ 2 := by
      gcongr
      rw [ContinuousMap.eNorm_eq_iSup_eNorm]
      refine le_iSup_of_le x ?_
      simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
      exact le_rfl
    _ ≤ _ := by
      refine ((pow_le_pow_left₀ zero_le
        (eNorm_sub_sum_fourierCoeff_smul_fourier_le_tsum_compl u _) 2).trans
          (TauCeti.sq_tsum_compl_Icc_le (fun k ↦ ‖AddCircle.fourierCoeff u k‖ₑ) hm hN)).trans ?_
      gcongr
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun k : ℤ ↦ ENNReal.ofReal (|(k : ℝ)| ^ (2 * m)) *
          ‖AddCircle.fourierCoeff u k‖ₑ ^ 2)

end ContinuousMap
