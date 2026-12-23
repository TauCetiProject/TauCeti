/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Matrix.Accretive
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor
import TauCeti.LinearAlgebra.Matrix.PosDef.Sylvester

/-!
# Principal minors near the identity

This file gives explicit bounds, in the `L²` operator norm, for determinants, principal minors
and products of principal minors `Matrix.principalMinorProd` of complex matrices close to `1`.

## Main results

* `Matrix.norm_det_sq_mem_Icc`: if `‖M - 1‖ ≤ η` and `3 η ≤ 1`, then
  `(1 - 3 η) ^ n ≤ ‖det M‖ ^ 2 ≤ (1 + 3 η) ^ n`, where `n` is the size of `M`; the same bounds
  hold for every principal minor (`Matrix.norm_principalMinor_sq_mem_Icc`).
* `Matrix.PosDef.norm_sub_one_le_norm_mul_self_sub_one`: `‖z - 1‖ ≤ ‖z z - 1‖` for `z` positive
  definite.
* `Matrix.one_sub_le_norm_principalMinorProd_of_mem_unitaryGroup`: for `k` unitary with
  `‖k - 1‖ ≤ η` and `|w a| ≤ N`, `1 - 6 N n η ≤ ‖m_w(k)‖`.
* `Matrix.PosDef.norm_inv_principalMinorProd_sub_one_le`: for `w` positive definite with
  `‖w - 1‖ ≤ η` and `|v a| ≤ N`, `‖m_v(w)⁻¹ - 1‖ ≤ 36 N n η` once `η` is small.

## Implementation notes

The determinant bounds go through the eigenvalues of `Mᴴ M`, which lie within `3 η` of `1`.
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

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- An eigenvalue of a complex matrix is bounded by its operator norm. -/
theorem norm_le_l2_opNorm_of_mulVec_eq_smul {B : Matrix m m ℂ} {x : EuclideanSpace ℂ m}
    (hx : x ≠ 0) {μ : ℂ} (h : B *ᵥ x.ofLp = μ • x.ofLp) : ‖μ‖ ≤ ‖B‖ := by
  have h1 := l2_opNorm_mulVec B x.ofLp
  rw [h, WithLp.toLp_smul, norm_smul, WithLp.toLp_ofLp] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hx)

/-- The eigenvalues of a Hermitian matrix `A` lie within `‖A - 1‖` of `1`. -/
theorem IsHermitian.abs_eigenvalues_sub_one_le {A : Matrix m m ℂ} (hA : A.IsHermitian) (i : m) :
    |hA.eigenvalues i - 1| ≤ ‖A - 1‖ := by
  have h : (A - 1) *ᵥ (hA.eigenvectorBasis i).ofLp =
      ((hA.eigenvalues i - 1 : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
    rw [sub_mulVec, hA.mulVec_eigenvectorBasis, one_mulVec, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have h3 := norm_le_l2_opNorm_of_mulVec_eq_smul (hA.eigenvectorBasis.orthonormal.ne_zero i) h
  rwa [Complex.norm_real, Real.norm_eq_abs] at h3

/-- If `‖M - 1‖ ≤ η ≤ 1`, then `‖Mᴴ M - 1‖ ≤ 3 η`. -/
theorem norm_conjTranspose_mul_self_sub_one_le {M : Matrix m m ℂ} {η : ℝ} (hM : ‖M - 1‖ ≤ η)
    (hη : η ≤ 1) : ‖Mᴴ * M - 1‖ ≤ 3 * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hM
  have hsub : ‖Mᴴ - 1‖ = ‖M - 1‖ := by
    have : Mᴴ - 1 = (M - 1)ᴴ := by rw [conjTranspose_sub, conjTranspose_one]
    rw [this, l2_opNorm_conjTranspose]
  have hnorm : ‖Mᴴ‖ ≤ 1 + η := by
    rw [l2_opNorm_conjTranspose]
    calc ‖M‖ = ‖(M - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖M - 1‖ + ‖(1 : Matrix m m ℂ)‖ := norm_add_le _ _
      _ ≤ η + 1 := add_le_add hM l2_opNorm_one_le
      _ = 1 + η := add_comm _ _
  have heq : Mᴴ * M - 1 = Mᴴ * (M - 1) + (Mᴴ - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]; abel
  rw [heq]
  calc ‖Mᴴ * (M - 1) + (Mᴴ - 1)‖ ≤ ‖Mᴴ‖ * ‖M - 1‖ + ‖Mᴴ - 1‖ :=
        (norm_add_le _ _).trans (add_le_add_left (l2_opNorm_mul _ _) _)
    _ ≤ (1 + η) * η + η := by
        rw [hsub]; gcongr
    _ ≤ 3 * η := by nlinarith

/-- **Determinants near the identity.** If `‖M - 1‖ ≤ η` with `3 η ≤ 1`, then
`(1 - 3 η) ^ n ≤ ‖det M‖ ^ 2 ≤ (1 + 3 η) ^ n`, with `n` the size of `M`. -/
theorem norm_det_sq_mem_Icc {M : Matrix m m ℂ} {η : ℝ} (hM : ‖M - 1‖ ≤ η) (hη : 3 * η ≤ 1) :
    (1 - 3 * η) ^ Fintype.card m ≤ ‖M.det‖ ^ 2 ∧
      ‖M.det‖ ^ 2 ≤ (1 + 3 * η) ^ Fintype.card m := by
  have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  have hH1 := norm_conjTranspose_mul_self_sub_one_le hM (by linarith)
  have hdet : ‖M.det‖ ^ 2 = ∏ i, hH.eigenvalues i := by
    have h1 := hH.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, ← RCLike.ofReal_prod] at h1
    have h2 : ((‖M.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i, hH.eigenvalues i : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact (RCLike.conj_mul M.det).symm.trans h1
    exact_mod_cast h2
  have he (i : m) := abs_le.1 ((hH.abs_eigenvalues_sub_one_le i).trans hH1)
  rw [hdet]
  constructor
  · calc (1 - 3 * η) ^ Fintype.card m = ∏ _ : m, (1 - 3 * η) := by simp
      _ ≤ ∏ i, hH.eigenvalues i :=
        prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ by linarith [(he i).1]
  · calc ∏ i, hH.eigenvalues i ≤ ∏ _ : m, (1 + 3 * η) :=
          prod_le_prod₀ (fun i _ ↦ (posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i)
            fun i _ ↦ by linarith [(he i).2]
      _ = (1 + 3 * η) ^ Fintype.card m := by simp

/-- **Principal minors near the identity.** If `‖M - 1‖ ≤ η` with `3 η ≤ 1`, every principal
minor of `M` satisfies `(1 - 3 η) ^ n ≤ ‖det M_S‖ ^ 2 ≤ (1 + 3 η) ^ n`, with `n` the size of `M`. -/
theorem norm_principalMinor_sq_mem_Icc {M : Matrix m m ℂ} {η : ℝ} (hM : ‖M - 1‖ ≤ η)
    (hη : 3 * η ≤ 1) (s : Finset m) :
    (1 - 3 * η) ^ Fintype.card m ≤ ‖M.principalMinor s‖ ^ 2 ∧
      ‖M.principalMinor s‖ ^ 2 ≤ (1 + 3 * η) ^ Fintype.card m := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hM
  have hsub : ‖M.submatrix (Subtype.val : s → m) (Subtype.val : s → m) - 1‖ ≤ η := by
    have heq : M.submatrix (Subtype.val : s → m) (Subtype.val : s → m) - 1 =
        (M - 1).submatrix Subtype.val Subtype.val := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [one_apply_ne hij, one_apply_ne (Subtype.val_injective.ne hij)]
    rw [heq]
    exact (l2_opNorm_submatrix_le (M - 1) Subtype.val_injective Subtype.val_injective).trans hM
  obtain ⟨h1, h2⟩ := norm_det_sq_mem_Icc hsub hη
  have hcard : Fintype.card s ≤ Fintype.card m := by
    rw [Fintype.card_coe]; exact card_le_univ s
  rw [principalMinor_def]
  exact ⟨(pow_le_pow_of_le_one (by linarith) (by linarith) hcard).trans h1,
    h2.trans (pow_le_pow_right₀ (by linarith) hcard)⟩

/-- For a positive definite `z`, `‖z - 1‖ ≤ ‖z z - 1‖`. -/
theorem PosDef.norm_sub_one_le_norm_mul_self_sub_one {z : Matrix m m ℂ} (hz : z.PosDef) :
    ‖z - 1‖ ≤ ‖z * z - 1‖ := by
  have hH := hz.isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U := hH.eigenvectorUnitary
  have hU : (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have h1 : z - 1 = (U : Matrix m m ℂ) *
      diagonal (fun i ↦ ((hH.eigenvalues i - 1 : ℝ) : ℂ)) * star (U : Matrix m m ℂ) := by
    have hdiag : diagonal (fun i ↦ ((hH.eigenvalues i - 1 : ℝ) : ℂ)) =
        diagonal (RCLike.ofReal ∘ hH.eigenvalues) - 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU, ← hspec]
  rw [h1, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem U.property),
    CStarRing.norm_mem_unitary_mul _ U.property]
  refine l2_opNorm_diagonal_le (norm_nonneg _) fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hv := hH.mulVec_eigenvectorBasis i
  have h2 : (z * z - 1) *ᵥ (hH.eigenvectorBasis i).ofLp =
      ((hH.eigenvalues i ^ 2 - 1 : ℝ) : ℂ) • (hH.eigenvectorBasis i).ofLp := by
    rw [sub_mulVec, ← mulVec_mulVec]
    change z *ᵥ (z *ᵥ ⇑(hH.eigenvectorBasis i)) - 1 *ᵥ ⇑(hH.eigenvectorBasis i) = _
    rw [hv, mulVec_smul, hv, one_mulVec, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, Complex.ofReal_pow, sq]
    rw [RCLike.ofReal_mul]
    rfl
  have h3 := norm_le_l2_opNorm_of_mulVec_eq_smul (hH.eigenvectorBasis.orthonormal.ne_zero i) h2
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have hpos := hz.eigenvalues_pos i
  refine le_trans ?_ h3
  rw [show hH.eigenvalues i ^ 2 - 1 = (hH.eigenvalues i - 1) * (hH.eigenvalues i + 1) by ring,
    abs_mul, abs_of_pos (by linarith : 0 < hH.eigenvalues i + 1)]
  nlinarith [abs_nonneg (hH.eigenvalues i - 1)]

/-- **Products of principal minors of unitary matrices near the identity.** For `k` unitary with
`‖k - 1‖ ≤ η`, `3 η ≤ 1` and `|w a| ≤ N`, `‖m_w(k)‖ ≥ 1 - 6 N n η`. -/
theorem one_sub_le_norm_principalMinorProd_of_mem_unitaryGroup {k : Matrix m m ℂ}
    (hk : k ∈ unitaryGroup m ℂ) {η : ℝ} (hk1 : ‖k - 1‖ ≤ η) (hη : 3 * η ≤ 1) {w : m → ℤ}
    {N : ℕ} (hw : ∀ a, (w a).natAbs ≤ N) :
    1 - 6 * N * Fintype.card m * η ≤ ‖k.principalMinorProd w‖ := by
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
    exact (norm_principalMinor_sq_mem_Icc hk1 hη _).1
  have hbern := one_add_mul_le_pow (a := -(3 * η)) (by linarith) (Fintype.card m * (2 * N))
  rw [← sub_eq_add_neg] at hbern
  push_cast at hbern
  nlinarith [norm_nonneg (k.principalMinorProd w)]

/-- A real number `M > 0` with `y⁻¹ ≤ M ^ 2 ≤ y` satisfies `|M⁻¹ - 1| ≤ y - 1`. -/
private theorem abs_inv_sub_one_le_of_sq_mem_Icc {M y : ℝ} (hM : 0 < M) (hy : 1 ≤ y)
    (h1 : y⁻¹ ≤ M ^ 2) (h2 : M ^ 2 ≤ y) : |M⁻¹ - 1| ≤ y - 1 := by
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

/-- For `0 ≤ θ`, `3 θ ≤ 1` and `6 N n θ ≤ 1`,
`((1 + θ) ^ n / (1 - θ) ^ n) ^ (2 N) ≤ 1 + 12 N n θ`. -/
private theorem pow_div_pow_pow_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : 3 * θ ≤ 1) {n N : ℕ}
    (hN : 6 * N * n * θ ≤ 1) : ((1 + θ) ^ n / (1 - θ) ^ n) ^ (2 * N) ≤ 1 + 12 * N * n * θ := by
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

/-- For `w` positive definite with `‖w - 1‖ ≤ η` and `3 η ≤ 1`, each factor
`F = det w_S / (det w or 1)` of a product of principal minors of `w` is a positive real with
`a / b ≤ ‖F‖ ^ 2 ≤ b / a`, where `a = (1 - 3 η) ^ n` and `b = (1 + 3 η) ^ n`. -/
private theorem PosDef.principalMinor_div_mem_Icc {w : Matrix m m ℂ} (hw : w.PosDef) {η : ℝ}
    (hw1 : ‖w - 1‖ ≤ η) (hη : 3 * 3 * η ≤ 1) (s : Finset m) (p : Prop) [Decidable p] :
    let F := w.principalMinor s / if p then w.det else 1
    F = (‖F‖ : ℂ) ∧ (1 - 3 * η) ^ Fintype.card m / (1 + 3 * η) ^ Fintype.card m ≤ ‖F‖ ^ 2 ∧
      ‖F‖ ^ 2 ≤ (1 + 3 * η) ^ Fintype.card m / (1 - 3 * η) ^ Fintype.card m := by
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
  obtain ⟨hs1, hs2⟩ := norm_principalMinor_sq_mem_Icc hw1 (by linarith) s
  obtain ⟨hd1, hd2⟩ := norm_principalMinor_sq_mem_Icc hw1 (by linarith) univ
  rw [principalMinor_univ] at hd1 hd2
  rw [hxe, Complex.norm_real, Real.norm_of_nonneg hx.le] at hs1 hs2
  rw [hye, Complex.norm_real, Real.norm_of_nonneg hy.le] at hd1 hd2
  by_cases hp : p
  · have hFt : F = ((x / y : ℝ) : ℂ) := by
      simp only [F, hp, ite_true, hxe, hye, Complex.ofReal_div]
    rw [hFt, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow]
    refine ⟨rfl, ?_, ?_⟩
    · rw [div_le_div_iff₀ hb (by positivity)]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith
  · have hFt : F = (x : ℂ) := by simp only [F, hp, ite_false, hxe, div_one]
    rw [hFt, Complex.norm_real, Real.norm_of_nonneg hx.le]
    refine ⟨rfl, ?_, ?_⟩
    · exact (div_le_self ha.le hb1).trans hs1
    · exact hs2.trans (le_div_self hb.le ha ha1)

/-- **Products of principal minors of positive definite matrices near the identity.** For `w`
positive definite with `‖w - 1‖ ≤ η`, `9 η ≤ 1`, `|v a| ≤ N` and `18 N n η ≤ 1`,
`‖m_v(w)⁻¹ - 1‖ ≤ 36 N n η`. -/
theorem PosDef.norm_inv_principalMinorProd_sub_one_le {w : Matrix m m ℂ} (hw : w.PosDef)
    {η : ℝ} (hw1 : ‖w - 1‖ ≤ η) (hη : 9 * η ≤ 1) {v : m → ℤ} {N : ℕ}
    (hv : ∀ a, (v a).natAbs ≤ N) (hN : 18 * N * Fintype.card m * η ≤ 1) :
    ‖(w.principalMinorProd v)⁻¹ - 1‖ ≤ 36 * N * Fintype.card m * η := by
  set c := Fintype.card m
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hw1
  set a : ℝ := (1 - 3 * η) ^ c
  set b : ℝ := (1 + 3 * η) ^ c
  have ha : 0 < a := pow_pos (by linarith) _
  have hab1 : 1 ≤ b / a :=
    (one_le_div ha).2 ((pow_le_one₀ (by linarith) (by linarith)).trans (one_le_pow₀ (by linarith)))
  have hF (t : ℤ) := hw.principalMinor_div_mem_Icc hw1 (by linarith) {i | t ≤ v i} (t ≤ 0)
  have hm : w.principalMinorProd v =
      ∏ t ∈ Ioc (-(N : ℤ)) N, w.principalMinor {i | t ≤ v i} / if t ≤ 0 then w.det else 1 :=
    principalMinorProd_eq_prod_Ioc hw.det_pos.ne' hv
  set M := ‖w.principalMinorProd v‖ with hMdef
  have hmM : w.principalMinorProd v = (M : ℂ) := by
    rw [hMdef, hm, norm_prod, Complex.ofReal_prod]
    exact prod_congr rfl fun t _ ↦ (hF t).1
  have hcard : (Ioc (-(N : ℤ)) N).card = 2 * N := by rw [Int.card_Ioc]; omega
  have hM2 : (a / b) ^ (2 * N) ≤ M ^ 2 ∧ M ^ 2 ≤ (b / a) ^ (2 * N) := by
    rw [hMdef, hm, norm_prod, ← prod_pow, ← hcard, ← prod_const, ← prod_const]
    exact ⟨prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ (hF t).2.1,
      prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ (hF t).2.2⟩
  have hy := pow_div_pow_pow_le (θ := 3 * η) (by positivity) (by linarith) (n := c) (N := N)
    (by linarith)
  rw [hmM, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine (abs_inv_sub_one_le_of_sq_mem_Icc (norm_pos_iff.2
    (hw.isStrictlyAccretive.principalMinorProd_ne_zero v)) (one_le_pow₀ hab1) ?_ hM2.2).trans ?_
  · rw [← inv_pow, inv_div]; exact hM2.1
  · linarith

end Matrix
