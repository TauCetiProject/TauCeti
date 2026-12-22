/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Logarithmic interpolation in Besov spaces

The space `B^0_{p,∞}` is not contained in `Lᵖ`: the blocks `Δⱼ u` of its elements are bounded in
`Lᵖ`, but their sum need not converge. If `u` also has positive smoothness, that is, if
`u ∈ B^s_{p,q}` for some `s > 0`, then `u ∈ Lᵖ`, and the stronger norm enters the estimate only
through its logarithm. With `A = ‖u‖_{B^0_{p,q'}}` and `M = ‖u‖_{B^s_{p,q}}`,

`‖u‖_p ≤ A (1 + (1 - 2^{-s})⁻¹ + log⁺ (M / A) / (s log 2))`.

For `p = ∞` this is the form of the Brezis–Gallouet–Wainger inequality that is used for operators
bounded on `B^0_{∞,∞}` but not on `L^∞`, such as Fourier multipliers of order `0`. Such an operator
is bounded on `L^∞` up to a logarithm of a higher norm.

The first `N` blocks have norm at most `A` each, and the sum of the others has norm at most
`2^{-sN} (1 - 2^{-s})⁻¹ M`. The estimate follows by choosing `N` so that `2^{-sN} M ≤ A`.

## Main declarations

* `TauCeti.BesovSpace.norm_toLpCLM_apply_le_sum_norm_block_add`: the bound by the first `N` blocks
  and a geometric remainder.
* `TauCeti.BesovSpace.norm_toLpCLM_apply_le_mul_posLog`: the logarithmic interpolation inequality.
* `TauCeti.BesovSpace.norm_toLpCLM_apply_le_mul_posLog_of_le`: the same inequality with both norms
  replaced by upper bounds.
* `TauCeti.BesovSpace.logInterpolationConst`: the constant in the version with upper bounds.

## References

* H. Brezis and S. Wainger, *A note on limiting cases of Sobolev embeddings and convolution
  inequalities*, Comm. Partial Differential Equations 5 (1980), 773–789.
* H. Kozono, T. Ogawa and Y. Taniuchi, *The critical Sobolev inequalities in Besov spaces and
  regularity criterion to some semi-linear evolution equations*, Math. Z. 242 (2002), 251–278.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 2.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti.BesovSpace

/-- The constant `1 + (1 - 2^{-s})⁻¹ + (s log 2)⁻¹` in the logarithmic interpolation inequality
`TauCeti.BesovSpace.norm_toLpCLM_apply_le_mul_posLog_of_le`. -/
noncomputable def logInterpolationConst (s : ℝ) : ℝ :=
  1 + (1 - 2 ^ (-s))⁻¹ + (s * log 2)⁻¹

/-- The value of the constant `logInterpolationConst s`. -/
theorem logInterpolationConst_def (s : ℝ) :
    logInterpolationConst s = 1 + (1 - 2 ^ (-s))⁻¹ + (s * log 2)⁻¹ :=
  (rfl)

/-- The sum `(1 - 2^{-s})⁻¹` of the geometric series is nonnegative for `s > 0`. -/
private theorem inv_one_sub_two_rpow_neg_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ (1 - (2 : ℝ) ^ (-s))⁻¹ :=
  inv_nonneg.2 (sub_nonneg.2 (rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hs.le)))

/-- The constant `logInterpolationConst s` is nonnegative for `s > 0`. -/
theorem logInterpolationConst_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ logInterpolationConst s := by
  have hgeom := inv_one_sub_two_rpow_neg_nonneg hs
  rw [logInterpolationConst_def]
  positivity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [Fact (1 ≤ q')]

/-- **Cutting off at the `N`-th block.** For `s > 0`, the `Lᵖ` norm of `u ∈ B^s_{p,q}` is at most
the sum of the norms of its first `N` blocks plus `2^{-sN} (1 - 2^{-s})⁻¹ ‖u‖`. -/
theorem norm_toLpCLM_apply_le_sum_norm_block_add (hs : 0 < s) (u : BesovSpace F φ s p q) (N : ℕ) :
    ‖toLpCLM F φ p q hs u‖ ≤
      ∑ j ∈ Finset.range N, ‖u.block j‖ + (2 ^ (-s)) ^ N * ((1 - 2 ^ (-s))⁻¹ * ‖u‖) := by
  have hr : (2 : ℝ) ^ (-s) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  have htail : ‖toLpCLM F φ p q hs u - ∑ j ∈ Finset.range N, u.block j‖ ≤
      (2 ^ (-s)) ^ N * ((1 - 2 ^ (-s))⁻¹ * ‖u‖) := by
    refine ((hasSum_nat_add_iff' N).2 (hasSum_block hs u)).norm_le_of_bounded
      (((hasSum_geometric_of_lt_one (by positivity) hr).mul_right ‖u‖).mul_left _) fun j ↦ ?_
    exact (u.norm_block_le (j + N)).trans_eq (by ring)
  calc ‖toLpCLM F φ p q hs u‖
      = ‖∑ j ∈ Finset.range N, u.block j +
          (toLpCLM F φ p q hs u - ∑ j ∈ Finset.range N, u.block j)‖ := by
        rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) htail)

/-- **Logarithmic interpolation.** Let `s > 0`, and let the same tempered distribution be given by
`u ∈ B^s_{p,q}` and by `v ∈ B^0_{p,q'}`. Its `Lᵖ` norm is at most
`‖v‖ (1 + (1 - 2^{-s})⁻¹ + log⁺ (‖u‖ / ‖v‖) / (s log 2))`. -/
theorem norm_toLpCLM_apply_le_mul_posLog (hs : 0 < s) {u : BesovSpace F φ s p q}
    {v : BesovSpace F φ 0 p q'} (huv : u.toDistr = v.toDistr) :
    ‖toLpCLM F φ p q hs u‖ ≤
      ‖v‖ * (1 + (1 - 2 ^ (-s))⁻¹ + log⁺ (‖u‖ / ‖v‖) / (s * log 2)) := by
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · have hu : u = 0 := ext (by rw [huv, norm_eq_zero.1 hv.symm, toDistr_zero, toDistr_zero])
    simp [hu, ← hv]
  have hlog : 0 < s * log 2 := mul_pos hs (log_pos one_lt_two)
  have hgeom := inv_one_sub_two_rpow_neg_nonneg hs
  -- Cut off at the first `N` with `2^{sN} ≥ ‖u‖ / ‖v‖`.
  set L : ℝ := log⁺ (‖u‖ / ‖v‖) / (s * log 2)
  have hL : 0 ≤ L := div_nonneg posLog_nonneg hlog.le
  set N : ℕ := ⌈L⌉₊
  have hlow : ∑ j ∈ Finset.range N, ‖u.block j‖ ≤ ‖v‖ * (L + 1) := calc
    ∑ j ∈ Finset.range N, ‖u.block j‖ ≤ ∑ _j ∈ Finset.range N, ‖v‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [block_eq_of_toDistr_eq huv]
      simpa using v.rpow_mul_norm_block_le j
    _ = ‖v‖ * N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ‖v‖ * (L + 1) := by gcongr; exact (Nat.ceil_lt_add_one hL).le
  have hhigh : (2 ^ (-s)) ^ N * ‖u‖ ≤ ‖v‖ := by
    have hratio : ‖u‖ / ‖v‖ ≤ (2 ^ s) ^ N := calc
      ‖u‖ / ‖v‖ ≤ exp (log⁺ (‖u‖ / ‖v‖)) := by
        rw [posLog_eq_log_max_one (by positivity), exp_log (by positivity)]
        exact le_max_right _ _
      _ ≤ exp (N * (s * log 2)) := by
        gcongr
        exact (div_le_iff₀ hlog).1 (Nat.le_ceil L)
      _ = (2 ^ s) ^ N := by
        rw [exp_natCast_mul, rpow_def_of_pos two_pos, mul_comm s]
    rw [rpow_neg zero_le_two, inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact (div_le_iff₀ hv).1 hratio
  calc ‖toLpCLM F φ p q hs u‖
      ≤ ∑ j ∈ Finset.range N, ‖u.block j‖ + (2 ^ (-s)) ^ N * ((1 - 2 ^ (-s))⁻¹ * ‖u‖) :=
        norm_toLpCLM_apply_le_sum_norm_block_add hs u N
    _ = ∑ j ∈ Finset.range N, ‖u.block j‖ + (1 - 2 ^ (-s))⁻¹ * ((2 ^ (-s)) ^ N * ‖u‖) := by ring
    _ ≤ ‖v‖ * (L + 1) + (1 - 2 ^ (-s))⁻¹ * ‖v‖ := by gcongr
    _ = ‖v‖ * (1 + (1 - 2 ^ (-s))⁻¹ + L) := by ring

/-- **Logarithmic interpolation from upper bounds.** Let `s > 0` and `K > 0`, and let the same
tempered distribution be given by `u ∈ B^s_{p,q}` with `‖u‖ ≤ K M` and by `v ∈ B^0_{p,q'}` with
`‖v‖ ≤ K A`. Its `Lᵖ` norm is at most `K A (1 + log⁺ (M / A))` times the constant
`logInterpolationConst s`, which depends only on `s`. This is the form for the image of a function
under an operator that is bounded with norm at most `K` into both spaces. -/
theorem norm_toLpCLM_apply_le_mul_posLog_of_le (hs : 0 < s) {u : BesovSpace F φ s p q}
    {v : BesovSpace F φ 0 p q'} (huv : u.toDistr = v.toDistr) {K A M : ℝ} (hK : 0 < K)
    (hu : ‖u‖ ≤ K * M) (hv : ‖v‖ ≤ K * A) :
    ‖toLpCLM F φ p q hs u‖ ≤
      logInterpolationConst s * (K * (A * (1 + log⁺ (M / A)))) := by
  have hgeom := inv_one_sub_two_rpow_neg_nonneg hs
  have hlog : 0 ≤ (s * log 2)⁻¹ := by positivity
  have hc := logInterpolationConst_nonneg hs
  set c : ℝ := logInterpolationConst s with hcdef
  calc ‖toLpCLM F φ p q hs u‖
      ≤ ‖v‖ * (1 + (1 - 2 ^ (-s))⁻¹ + log⁺ (‖u‖ / ‖v‖) / (s * log 2)) :=
        norm_toLpCLM_apply_le_mul_posLog hs huv
    _ ≤ ‖v‖ * (c * (1 + log⁺ (‖u‖ / ‖v‖))) := by
        gcongr
        rw [div_eq_mul_inv, hcdef, logInterpolationConst_def]
        nlinarith [posLog_nonneg (x := ‖u‖ / ‖v‖)]
    _ = c * (‖v‖ * (1 + log⁺ (‖u‖ / ‖v‖))) := by ring
    _ ≤ c * (K * A * (1 + log⁺ (K * M / (K * A)))) :=
        mul_le_mul_of_nonneg_left
          (mul_one_add_posLog_div_mono (norm_nonneg _) hv (norm_nonneg _) hu) hc
    _ = c * (K * (A * (1 + log⁺ (M / A)))) := by rw [mul_div_mul_left _ _ hK.ne', mul_assoc]

end TauCeti.BesovSpace
