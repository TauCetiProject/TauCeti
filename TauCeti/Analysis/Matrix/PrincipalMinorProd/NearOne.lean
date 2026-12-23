/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor
import TauCeti.LinearAlgebra.Matrix.PosDef.Sylvester

/-!
# Principal minors near the identity

This file gives explicit bounds, in the `L²` operator norm, for principal minors and products of
principal minors `Matrix.principalMinorProd` of matrices over `ℝ` or `ℂ` close to `1`.

## Main results

* `Matrix.norm_principalMinor_sq_mem_Icc`: if `‖M - 1‖ ≤ η` and `3 η ≤ 1`, then
  `(1 - 3 η) ^ |s| ≤ ‖det M_s‖ ^ 2 ≤ (1 + 3 η) ^ |s|` for every principal minor `det M_s`.
* `Matrix.one_sub_le_norm_principalMinorProd_of_mem_unitaryGroup`: for `k` unitary with
  `‖k - 1‖ ≤ η` and `|w a| ≤ N`, `1 - 6 N n η ≤ ‖m_w(k)‖`, where `n` is the size of `k`.
* `Matrix.PosDef.norm_inv_principalMinorProd_sub_one_le`: for `w` positive definite with
  `‖w - 1‖ ≤ η`, `|v a| ≤ N` and `18 N n η ≤ 1`, `‖m_v(w)⁻¹ - 1‖ ≤ 36 N n η`.

## Implementation notes

The principal minor bounds restrict `Matrix.norm_det_sq_mem_Icc` to principal submatrices.
Products of principal minors are then bounded factor by factor using
`Matrix.principalMinorProd_eq_prod_Ioc`.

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

/-- **Principal minors near the identity.** If `‖M - 1‖ ≤ η` with `3 η ≤ 1`, the principal minor
of `M` on `s` satisfies `(1 - 3 η) ^ |s| ≤ ‖det M_s‖ ^ 2 ≤ (1 + 3 η) ^ |s|`. -/
theorem norm_principalMinor_sq_mem_Icc {M : Matrix m m 𝕜} {η : ℝ} (hM : ‖M - 1‖ ≤ η)
    (hη : 3 * η ≤ 1) (s : Finset m) :
    ‖M.principalMinor s‖ ^ 2 ∈ Set.Icc ((1 - 3 * η) ^ s.card) ((1 + 3 * η) ^ s.card) := by
  have hsub : ‖M.submatrix (Subtype.val : s → m) (Subtype.val : s → m) - 1‖ ≤ η := by
    have heq : M.submatrix (Subtype.val : s → m) (Subtype.val : s → m) - 1 =
        (M - 1).submatrix Subtype.val Subtype.val := by
      simp only [submatrix_sub, Pi.sub_apply, submatrix_one _ Subtype.val_injective]
    rw [heq]
    exact (l2_opNorm_submatrix_le (M - 1) Subtype.val_injective Subtype.val_injective).trans hM
  rw [principalMinor_def]
  simpa only [Fintype.card_coe] using norm_det_sq_mem_Icc hsub hη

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

/-- A real number `M > 0` with `M ^ 2 ∈ [y⁻¹, y]` satisfies `|M⁻¹ - 1| ≤ y - 1`. -/
private theorem abs_inv_sub_one_le_of_sq_mem_Icc {M y : ℝ} (hM : 0 < M)
    (h : M ^ 2 ∈ Set.Icc y⁻¹ y) : |M⁻¹ - 1| ≤ y - 1 := by
  obtain ⟨h1, h2⟩ := h
  have hy0 : 0 < y := (pow_pos hM 2).trans_le h2
  have hy : 1 ≤ y := by
    by_contra hc
    linarith [(one_lt_inv₀ hy0).2 (not_le.1 hc)]
  set x := M⁻¹
  have hx0 : 0 < x := inv_pos.2 hM
  have hx2 : y⁻¹ ≤ x ^ 2 ∧ x ^ 2 ≤ y := by
    rw [inv_pow]
    refine ⟨inv_anti₀ (by positivity) h2, ?_⟩
    rwa [inv_le_comm₀ (by positivity) (by positivity)]
  rcases le_total 1 x with hx1 | hx1
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [hx2.2]
  · rw [abs_of_nonpos (by linarith)]
    have : 1 - y⁻¹ ≤ y - 1 := by
      have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
      have : y * y⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      nlinarith
    nlinarith [hx2.1]

/-- For `0 ≤ θ` and `6 N n θ ≤ 1`, `((1 + θ) ^ n / (1 - θ) ^ n) ^ (2 N) ≤ 1 + 12 N n θ`. -/
private theorem pow_div_pow_pow_le {θ : ℝ} (hθ0 : 0 ≤ θ) {n N : ℕ}
    (hN : 6 * N * n * θ ≤ 1) : ((1 + θ) ^ n / (1 - θ) ^ n) ^ (2 * N) ≤ 1 + 12 * N * n * θ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hθ : 3 * θ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ N * n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hratio : (1 + θ) / (1 - θ) ≤ 1 + 3 * θ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h1 : (1 + θ) ^ n / (1 - θ) ^ n ≤ (1 + 3 * θ) ^ n := by
    rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hratio n
  have h2 : (1 + 3 * θ) ^ n ≤ Real.exp (3 * θ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * θ)]) n
  have h3 : ((1 + θ) ^ n / (1 - θ) ^ n) ^ (2 * N) ≤ Real.exp (6 * N * n * θ) := by
    calc _ ≤ ((1 + 3 * θ) ^ n) ^ (2 * N) :=
          pow_le_pow_left₀ (div_nonneg (by positivity) (pow_nonneg (by linarith) _)) h1 _
      _ ≤ (Real.exp (3 * θ) ^ n) ^ (2 * N) := pow_le_pow_left₀ (by positivity) h2 _
      _ = Real.exp (6 * N * n * θ) := by
        rw [← pow_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hx0 : 0 ≤ 6 * (N : ℝ) * n * θ := by positivity
  have h4 := Real.abs_exp_sub_one_le (x := 6 * N * n * θ) (by rw [abs_of_nonneg hx0]; linarith)
  have h5 := (le_abs_self _).trans h4
  rw [abs_of_nonneg hx0] at h5
  linarith

/-- For `w` positive definite with `‖w - 1‖ ≤ η` and `3 η < 1`, each factor
`F = det w_s / (det w or 1)` of a product of principal minors of `w` is the nonnegative real `‖F‖`,
and `‖F‖ ^ 2 ∈ [a / b, b / a]`, where `a = (1 - 3 η) ^ n`, `b = (1 + 3 η) ^ n` and `n` is the size
of `w`. -/
private theorem PosDef.principalMinor_div_eq_norm_and_sq_mem_Icc {w : Matrix m m 𝕜}
    (hw : w.PosDef) {η : ℝ} (hw1 : ‖w - 1‖ ≤ η) (hη : 3 * η < 1) (s : Finset m) (p : Prop)
    [Decidable p] :
    let F := w.principalMinor s / if p then w.det else 1
    F = (‖F‖ : 𝕜) ∧ ‖F‖ ^ 2 ∈ Set.Icc
      ((1 - 3 * η) ^ Fintype.card m / (1 + 3 * η) ^ Fintype.card m)
      ((1 + 3 * η) ^ Fintype.card m / (1 - 3 * η) ^ Fintype.card m) := by
  intro F
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hw1
  set a : ℝ := (1 - 3 * η) ^ Fintype.card m
  set b : ℝ := (1 + 3 * η) ^ Fintype.card m
  have ha : 0 < a := pow_pos (by linarith) _
  have ha1 : a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb1 : 1 ≤ b := one_le_pow₀ (by linarith)
  have hb : 0 < b := by linarith
  have hreal (s : Finset m) : ∃ x : ℝ, 0 < x ∧ w.principalMinor s = x := by
    obtain ⟨x, hx, h⟩ := RCLike.pos_iff_exists_ofReal.1
      ((posDef_iff_forall_principalMinor_pos hw.isHermitian).1 hw s)
    exact ⟨x, hx, h.symm⟩
  obtain ⟨x, hx, hxe⟩ := hreal s
  obtain ⟨y, hy, hye⟩ := hreal univ
  rw [principalMinor_univ] at hye
  obtain ⟨hs1, hs2⟩ := norm_principalMinor_sq_mem_Icc_card hw1 hη.le s
  obtain ⟨hd1, hd2⟩ := norm_principalMinor_sq_mem_Icc_card hw1 hη.le univ
  rw [principalMinor_univ] at hd1 hd2
  rw [hxe, RCLike.norm_ofReal, abs_of_pos hx] at hs1 hs2
  rw [hye, RCLike.norm_ofReal, abs_of_pos hy] at hd1 hd2
  by_cases hp : p
  · have hFt : F = ((x / y : ℝ) : 𝕜) := by
      simp only [F, hp, ite_true, hxe, hye, RCLike.ofReal_div]
    rw [hFt, RCLike.norm_ofReal, abs_of_pos (by positivity), div_pow]
    refine ⟨rfl, ?_, ?_⟩
    · rw [div_le_div_iff₀ hb (by positivity)]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith
  · have hFt : F = (x : 𝕜) := by simp only [F, hp, ite_false, hxe, div_one]
    rw [hFt, RCLike.norm_ofReal, abs_of_pos hx]
    refine ⟨rfl, ?_, ?_⟩
    · exact (div_le_self ha.le hb1).trans hs1
    · exact hs2.trans (le_div_self hb.le ha ha1)

/-- **Products of principal minors of positive definite matrices near the identity.** For `w`
positive definite with `‖w - 1‖ ≤ η`, `|v a| ≤ N` and `18 N n η ≤ 1`, where `n` is the size of
`w`, `‖m_v(w)⁻¹ - 1‖ ≤ 36 N n η`. -/
theorem PosDef.norm_inv_principalMinorProd_sub_one_le {w : Matrix m m 𝕜} (hw : w.PosDef)
    {η : ℝ} (hw1 : ‖w - 1‖ ≤ η) {v : m → ℤ} {N : ℕ} (hv : ∀ a, (v a).natAbs ≤ N)
    (hN : 18 * N * Fintype.card m * η ≤ 1) :
    ‖(w.principalMinorProd v)⁻¹ - 1‖ ≤ 36 * N * Fintype.card m * η := by
  set c := Fintype.card m
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hw1
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [principalMinorProd_zero, inv_one, sub_self, norm_zero]
    positivity
  have hη : 9 * η ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (one_le_mul_card_of_ne_zero hv0 hv) hη0]
  set a : ℝ := (1 - 3 * η) ^ c
  set b : ℝ := (1 + 3 * η) ^ c
  have ha : 0 < a := pow_pos (by linarith) _
  have hF (t : ℤ) := hw.principalMinor_div_eq_norm_and_sq_mem_Icc hw1 (by linarith)
    {i | t ≤ v i} (t ≤ 0)
  have hm : w.principalMinorProd v =
      ∏ t ∈ Ioc (-(N : ℤ)) N, w.principalMinor {i | t ≤ v i} / if t ≤ 0 then w.det else 1 :=
    principalMinorProd_eq_prod_Ioc hw.det_pos.ne' hv
  set M := ‖w.principalMinorProd v‖ with hMdef
  have hmM : w.principalMinorProd v = (M : 𝕜) := by
    rw [hMdef, hm, norm_prod, RCLike.ofReal_prod]
    exact prod_congr rfl fun t _ ↦ (hF t).1
  have hcard : (Ioc (-(N : ℤ)) N).card = 2 * N := by rw [Int.card_Ioc]; omega
  have hM2 : (a / b) ^ (2 * N) ≤ M ^ 2 ∧ M ^ 2 ≤ (b / a) ^ (2 * N) := by
    rw [hMdef, hm, norm_prod, ← prod_pow, ← hcard, ← prod_const, ← prod_const]
    exact ⟨prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ (hF t).2.1,
      prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ (hF t).2.2⟩
  have hM0 : 0 < M := by
    have h0 : 0 < (a / b) ^ (2 * N) := pow_pos (div_pos ha (pow_pos (by linarith) _)) _
    nlinarith [norm_nonneg (w.principalMinorProd v), hM2.1]
  have hy := pow_div_pow_pow_le (θ := 3 * η) (by positivity) (n := c) (N := N) (by linarith)
  rw [hmM, ← RCLike.ofReal_inv, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
  refine (abs_inv_sub_one_le_of_sq_mem_Icc hM0 ⟨?_, hM2.2⟩).trans ?_
  · rw [← inv_pow, inv_div]; exact hM2.1
  · linarith

end Matrix
