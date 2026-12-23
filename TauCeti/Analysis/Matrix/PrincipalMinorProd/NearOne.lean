/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic

/-!
# Principal minors near the identity

This file gives explicit bounds, in the `L²` operator norm, for principal minors and products of
principal minors `Matrix.principalMinorProd` of matrices over `ℝ` or `ℂ` close to `1`.

## Main results

* `Matrix.norm_principalMinor_sq_mem_Icc`: if `‖M - 1‖ ≤ η` and `3 η ≤ 1`, then
  `(1 - 3 η) ^ |s| ≤ ‖det M_s‖ ^ 2 ≤ (1 + 3 η) ^ |s|` for every principal minor `det M_s`.
* `Matrix.one_sub_le_norm_principalMinorProd_of_mem_unitaryGroup`: for `k` unitary with
  `‖k - 1‖ ≤ η` and `|w a| ≤ N`, `1 - 6 N n η ≤ ‖m_w(k)‖`, where `n` is the size of `k`.
* `Matrix.norm_inv_principalMinorProd_sub_one_le`: for `‖M - 1‖ ≤ η`, `|v a| ≤ N` and
  `18 N n η ≤ 1`, `‖m_v(M)⁻¹ - 1‖ ≤ 36 N n η`.

## Implementation notes

The principal minor bounds restrict `Matrix.norm_det_sq_mem_Icc` and the perturbation bound
`Matrix.norm_det_sub_le_l2_opNorm` to principal submatrices. Products of principal minors are
then bounded factor by factor using `Matrix.principalMinorProd_eq_prod_Ioc`, and for the inverse
product with `Finset.norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one`.

## References

These bounds are the matrix inputs of a lower bound `2⁻¹ ≤ ‖c_λ(g)‖` for the Flensted-Jensen
function near `1`, the analogue of `half_le_norm_dsCoeff` in
`src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0, Copyright 2026
Anthropic, PBC; adapted from lsernau/grh-lean at `72fead1`). The source proves that bound with a
Lipschitz estimate for `c_λ`; the explicit bounds of this file instead serve a direct argument
through the polar decomposition, and are not part of that source.

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

open Finset
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- A principal submatrix of `M` is as close to `1` as `M`. -/
private theorem norm_submatrix_sub_one_le {M : Matrix m m 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η)
    (s : Finset m) :
    ‖M.submatrix (Subtype.val : s → m) (Subtype.val : s → m) - 1‖ ≤ η := by
  have heq : M.submatrix (Subtype.val : s → m) (Subtype.val : s → m) - 1 =
      (M - 1).submatrix Subtype.val Subtype.val := by
    simp only [submatrix_sub, Pi.sub_apply, submatrix_one _ Subtype.val_injective]
  rw [heq]
  exact (l2_opNorm_submatrix_le (M - 1) Subtype.val_injective Subtype.val_injective).trans hM

/-- **Principal minors near the identity.** If `‖M - 1‖ ≤ η` with `3 η ≤ 1`, the principal minor
of `M` on `s` satisfies `(1 - 3 η) ^ |s| ≤ ‖det M_s‖ ^ 2 ≤ (1 + 3 η) ^ |s|`. -/
theorem norm_principalMinor_sq_mem_Icc {M : Matrix m m 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η)
    (hη : 3 * η ≤ 1) (s : Finset m) :
    ‖M.principalMinor s‖ ^ 2 ∈ Set.Icc ((1 - 3 * η) ^ s.card) ((1 + 3 * η) ^ s.card) := by
  rw [principalMinor_def]
  simpa only [Fintype.card_coe] using norm_det_sq_mem_Icc (norm_submatrix_sub_one_le hM s) hη

/-- The bounds of `Matrix.norm_principalMinor_sq_mem_Icc`, made uniform in `s` with the size
`n` of `M` as exponent. -/
private theorem norm_principalMinor_sq_mem_Icc_card {M : Matrix m m 𝕜} {η : ℝ}
    (hM : ‖M - 1‖ ≤ η) (hη : 3 * η ≤ 1) (s : Finset m) :
    ‖M.principalMinor s‖ ^ 2 ∈
      Set.Icc ((1 - 3 * η) ^ Fintype.card m) ((1 + 3 * η) ^ Fintype.card m) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hM
  obtain ⟨h1, h2⟩ := norm_principalMinor_sq_mem_Icc hM hη s
  have hcard : s.card ≤ Fintype.card m := card_le_univ s
  exact ⟨(pow_le_pow_of_le_one (by linarith) (by linarith) hcard).trans h1,
    h2.trans (pow_le_pow_right₀ (by linarith) hcard)⟩

omit [DecidableEq m] in
/-- A nonzero `w : m → ℤ` with `|w a| ≤ N` forces `1 ≤ N n`, where `n` is the size of `m`. -/
private theorem one_le_mul_card_of_ne_zero {w : m → ℤ} (hw0 : w ≠ 0) {N : ℕ}
    (hw : ∀ a, (w a).natAbs ≤ N) : 1 ≤ (N : ℝ) * Fintype.card m := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw0
  have hN : 1 ≤ N := (Int.natAbs_pos.2 ha).trans_le (hw a)
  have hn : 1 ≤ Fintype.card m := Fintype.card_pos_iff.2 ⟨a⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

/-- **Products of principal minors of unitary matrices near the identity.** For `k` unitary with
`‖k - 1‖ ≤ η` and `|w a| ≤ N`, `‖m_w(k)‖ ≥ 1 - 6 N n η`, where `n` is the size of `k`. -/
theorem one_sub_le_norm_principalMinorProd_of_mem_unitaryGroup {k : Matrix m m 𝕜}
    (hk : k ∈ unitaryGroup m 𝕜) {η : ℝ} (hk1 : ‖k - 1‖ ≤ η) {w : m → ℤ} {N : ℕ}
    (hw : ∀ a, (w a).natAbs ≤ N) :
    1 - 6 * N * Fintype.card m * η ≤ ‖k.principalMinorProd w‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hk1
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [principalMinorProd_zero, norm_one]
    linarith [show 0 ≤ 6 * (N : ℝ) * Fintype.card m * η by positivity]
  have hNn := one_le_mul_card_of_ne_zero hw0 hw
  rcases lt_or_ge 1 (3 * η) with hη | hη
  · nlinarith [norm_nonneg (k.principalMinorProd w), mul_le_mul_of_nonneg_right hNn hη0]
  have hdet : ‖k.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary hk)
  have hdet0 : k.det ≠ 0 := fun h ↦ by simp [h] at hdet
  have hle1 := norm_principalMinorProd_le_one_of_mem_unitaryGroup hk w
  have hsq : (1 - 3 * η) ^ (Fintype.card m * (2 * N)) ≤ ‖k.principalMinorProd w‖ ^ 2 := by
    have hcard : (Ioc (-(N : ℤ)) N).card = 2 * N := by rw [Int.card_Ioc]; omega
    have hconst : (1 - 3 * η) ^ (Fintype.card m * (2 * N)) =
        ∏ _t ∈ Ioc (-(N : ℤ)) N, (1 - 3 * η) ^ Fintype.card m := by
      rw [prod_const, hcard, ← pow_mul]
    rw [principalMinorProd_eq_prod_Ioc hdet0 hw, norm_prod, ← prod_pow, hconst]
    refine prod_le_prod₀ (fun _ _ ↦ pow_nonneg (by linarith) _) fun t _ ↦ ?_
    rw [norm_div, apply_ite norm, hdet, norm_one, ite_self, div_one]
    exact (norm_principalMinor_sq_mem_Icc_card hk1 hη _).1
  have hbern := one_add_mul_le_pow (a := -(3 * η)) (by linarith) (Fintype.card m * (2 * N))
  rw [← sub_eq_add_neg] at hbern
  push_cast at hbern
  nlinarith [norm_nonneg (k.principalMinorProd w)]

/-- For `0 ≤ a` and `k a ≤ 1`, `(1 + a) ^ k - 1 ≤ 2 k a`. -/
private theorem one_add_pow_sub_one_le {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : k * a ≤ 1) :
    (1 + a) ^ k - 1 ≤ 2 * k * a := by
  have h1 : (1 + a) ^ k ≤ Real.exp (k * a) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) k
  have hka : 0 ≤ (k : ℝ) * a := by positivity
  have h2 := (le_abs_self _).trans
    (Real.abs_exp_sub_one_le (x := k * a) (by rwa [abs_of_nonneg hka]))
  rw [abs_of_nonneg hka] at h2
  linarith

/-- If `‖M - 1‖ ≤ η` and `2 n η ≤ 1`, every principal minor of `M` satisfies
`‖det M_s - 1‖ ≤ 2 n η`, where `n` is the size of `M`. -/
private theorem norm_principalMinor_sub_one_le {M : Matrix m m 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η)
    (hη : 2 * Fintype.card m * η ≤ 1) (s : Finset m) :
    ‖M.principalMinor s - 1‖ ≤ 2 * Fintype.card m * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hM
  have hsub := norm_submatrix_sub_one_le hM s
  set A := M.submatrix (Subtype.val : s → m) (Subtype.val : s → m)
  have hA : max ‖A‖ ‖(1 : Matrix s s 𝕜)‖ ≤ 1 + η := by
    refine max_le ?_ (l2_opNorm_one_le.trans (by linarith))
    calc ‖A‖ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - 1‖ + ‖(1 : Matrix s s 𝕜)‖ := norm_add_le _ _
      _ ≤ η + 1 := add_le_add hsub l2_opNorm_one_le
      _ = 1 + η := add_comm _ _
  have hcard : s.card ≤ Fintype.card m := card_le_univ s
  have hpow : max ‖A‖ ‖(1 : Matrix s s 𝕜)‖ ^ (s.card - 1) ≤ 2 := by
    calc _ ≤ (1 + η) ^ (s.card - 1) := pow_le_pow_left₀ (by positivity) hA _
      _ ≤ (1 + η) ^ Fintype.card m := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ 2 := by
        have := one_add_pow_sub_one_le hη0 (k := Fintype.card m) (by nlinarith)
        linarith
  have h := norm_det_sub_le_l2_opNorm A 1
  rw [det_one, Fintype.card_coe] at h
  rw [principalMinor_def]
  calc ‖A.det - 1‖ ≤ s.card * max ‖A‖ ‖(1 : Matrix s s 𝕜)‖ ^ (s.card - 1) * ‖A - 1‖ := h
    _ ≤ Fintype.card m * 2 * η := by gcongr
    _ = 2 * Fintype.card m * η := by ring

/-- If `‖x - 1‖ ≤ δ`, `‖D - 1‖ ≤ δ` and `9 δ ≤ 1`, then `‖D / x - 1‖ ≤ 3 δ`. -/
private theorem norm_div_sub_one_le {x D : 𝕜} {δ : ℝ} (hx : ‖x - 1‖ ≤ δ) (hD : ‖D - 1‖ ≤ δ)
    (hδ : 9 * δ ≤ 1) : ‖D / x - 1‖ ≤ 3 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hx
  have hx1 : 1 - δ ≤ ‖x‖ := by
    have := norm_sub_norm_le (1 : 𝕜) x
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hx0 : 0 < ‖x‖ := by linarith
  have hDx : ‖D - x‖ ≤ 2 * δ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub D 1 x, norm_sub_rev (1 : 𝕜) x]
  rw [div_sub_one (norm_pos_iff.1 hx0), norm_div, div_le_iff₀ hx0]
  nlinarith

/-- **Inverse products of principal minors near the identity.** For `‖M - 1‖ ≤ η`, `|v a| ≤ N`
and `18 N n η ≤ 1`, where `n` is the size of `M`, `‖m_v(M)⁻¹ - 1‖ ≤ 36 N n η`. -/
theorem norm_inv_principalMinorProd_sub_one_le {M : Matrix m m 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η)
    {v : m → ℤ} {N : ℕ} (hv : ∀ a, (v a).natAbs ≤ N) (hN : 18 * N * Fintype.card m * η ≤ 1) :
    ‖(M.principalMinorProd v)⁻¹ - 1‖ ≤ 36 * N * Fintype.card m * η := by
  set c := Fintype.card m
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hM
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [principalMinorProd_zero, inv_one, sub_self, norm_zero]
    positivity
  have hN1 : (1 : ℝ) ≤ N := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
    exact_mod_cast (Int.natAbs_pos.2 ha).trans_le (hv a)
  have hcη : 18 * (c * η) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN1 (by positivity : (0 : ℝ) ≤ c * η)]
  have hx (s : Finset m) : ‖M.principalMinor s - 1‖ ≤ 2 * c * η :=
    norm_principalMinor_sub_one_le hM (by linarith) s
  have hdet : ‖M.det - 1‖ ≤ 2 * c * η := by simpa only [principalMinor_univ] using hx univ
  have hdet0 : M.det ≠ 0 := fun h ↦ by
    rw [h, zero_sub, norm_neg, norm_one] at hdet
    linarith
  have hu (t : ℤ) : ‖(if t ≤ 0 then M.det else 1) / M.principalMinor {i | t ≤ v i} - 1‖ ≤
      6 * c * η := by
    have hD : ‖(if t ≤ 0 then M.det else 1) - 1‖ ≤ 2 * c * η := by
      split_ifs
      · exact hdet
      · rw [sub_self, norm_zero]; positivity
    linarith [norm_div_sub_one_le (hx {i | t ≤ v i}) hD (by linarith)]
  have hprod : (M.principalMinorProd v)⁻¹ = ∏ t ∈ Ioc (-(N : ℤ)) N,
      (1 + ((if t ≤ 0 then M.det else 1) / M.principalMinor {i | t ≤ v i} - 1)) := by
    rw [principalMinorProd_eq_prod_Ioc hdet0 hv, ← prod_inv_distrib]
    exact prod_congr rfl fun t _ ↦ by rw [inv_div, add_sub_cancel]
  have hcard : (Ioc (-(N : ℤ)) N).card = 2 * N := by rw [Int.card_Ioc]; omega
  rw [hprod]
  refine (norm_prod_one_add_sub_one_le_prod_one_add_norm_sub_one _ _).trans ?_
  have hle : ∏ t ∈ Ioc (-(N : ℤ)) N,
      (1 + ‖(if t ≤ 0 then M.det else 1) / M.principalMinor {i | t ≤ v i} - 1‖) ≤
      (1 + 6 * c * η) ^ (2 * N) := by
    rw [← hcard, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ by linarith [hu t]
  have hpow := one_add_pow_sub_one_le (a := 6 * c * η) (by positivity) (k := 2 * N) (by
    push_cast; nlinarith)
  push_cast at hpow
  have hNcη : 0 ≤ (N : ℝ) * c * η := by positivity
  linarith

end Matrix
