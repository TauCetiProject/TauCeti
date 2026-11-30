/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Data.Fintype.Sort
import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Completing-squares factorization for isotropic unitary transvections

For an indefinite diagonal Hermitian form `J = Matrix.diagonal (fun i ↦ (d i : ℂ))` with nonzero
real entries `d : n → ℝ` and an isotropic vector `v` (`star v ⬝ᵥ J *ᵥ v = 0`), the rank-one
unitary transvection `M = J.unitaryTransvection (starRingEnd ℂ) v (-t)` has determinant `1`
(`Matrix.det_unitaryTransvection`) and Gram matrix
`Mᴴ * J * M = J - ((2 * t.re : ℝ) : ℂ) • (J * vecMulVec v (star v) * J)`
(`Matrix.conjTranspose_unitaryTransvection_mul_mul`).

For an injective ranking `o : n → α` into a linear order, the leading block minors of `Mᴴ * J * M`
are `(∏ j with o j ≤ o k, d j) * (1 - 2 * t.re * ∑ l with o l ≤ o k, d l * ‖v l‖ ^ 2)` on the
closed initial segment `{l | o l ≤ o k}` and
`(∏ j with o j < o k, d j) * (1 - 2 * t.re * ∑ l with o l < o k, d l * ‖v l‖ ^ 2)` on the strict
initial segment `{l | o l < o k}` (`TauCeti.det_one_add_smul_vecMulVec`). When these prefix factors
are all positive, Hermitian block `LDU` factorization (`Matrix.IsHermitian.exists_blockLDU`,
`Matrix.det_toSquareBlockProp_blockLDU`) yields `M = h * b` with `h ∈ Matrix.unitaryGroupOf J`, `b`
invertible and block upper triangular for `o`, and diagonal entries
`b k k = exp ((log (p_le k) - log (p_lt k)) / 2)`
(`TauCeti.exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular`).

When `d = s : n → ℤˣ`, `o` places the `+1` signs before the `-1` signs, `u : n → ℤ` has gap `1`
across signs with `|u i| ≤ B` (`2⁻¹ ≤ B`), and `y - η = 1 - t.re * ∑ i, ‖v i‖ ^ 2` with `1 ≤ y`
and `0 ≤ η ≤ 2⁻¹`, the diagonal character satisfies the upper bound
`‖∏ k, b k k ^ u k‖ ≤ Real.exp (2 * B * η) / √y`
(`TauCeti.exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le`).

This matrix estimate is an ingredient in showing that peaks of automorphic matrix coefficients of
holomorphic discrete series representations of indefinite unitary groups lie away from the cusps:
the holomorphic weight turns the diagonal character bound into a half-plane bound along a cusp
parameter `z : ℍ`, while congruence invariance supplies periodicity for the cusp Schwarz lemma.

## Main results

* `TauCeti.exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular`: block-LDU
  factorization `J.unitaryTransvection (starRingEnd ℂ) v (-t) = h * b` into
  `Matrix.unitaryGroupOf J` times an invertible block-triangular matrix with explicit positive
  diagonal entries.
* `TauCeti.exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le`:
  diagonal character upper bound `‖∏ k, b k k ^ u k‖ ≤ Real.exp (2 * B * η) / √y` for a
  positive-first ordering and gap-`1` weight.

## Provenance

Adapted from `New.Rows.exists_unitary_mul_triangular_of_pos` and
`New.Rows.exists_unitary_mul_triangular` in
`grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), expressed over TauCeti's
`Matrix.unitaryGroupOf`, `Matrix.unitaryTransvection`, and `Matrix.IsHermitian.exists_blockLDU`.
-/

public section

namespace TauCeti

open Finset Matrix OrderDual Real

/-! ### Block-LDU factorization of the transvection Gram matrix -/

section BlockLDU

variable {n α : Type*} [Fintype n] [DecidableEq n]

/-- Leading block determinant of the Gram matrix
`J - ((2 * t.re : ℝ) : ℂ) • (J * vecMulVec v (star v) * J)` on any predicate `P : n → Prop`. -/
private theorem det_toSquareBlockProp_gram (d : n → ℝ) (v : n → ℂ) (t : ℂ) (P : n → Prop)
    [DecidablePred P] :
    let J : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ)
    ((J - ((2 * t.re : ℝ) : ℂ) • (J * vecMulVec v (star v) * J)).toSquareBlockProp P).det =
      (∏ i : {i // P i}, (d i : ℂ)) *
        ((1 - 2 * t.re * ∑ l ∈ Finset.univ.filter P, d l * ‖v l‖ ^ 2 : ℝ) : ℂ) := by
  intro J
  let J_P : Matrix {i // P i} {i // P i} ℂ := diagonal fun i ↦ (d i : ℂ)
  let v_P : {i // P i} → ℂ := fun i ↦ v i
  let w_P : {i // P i} → ℂ := fun i ↦ star (v i) * (d i : ℂ)
  have hblk : (J - ((2 * t.re : ℝ) : ℂ) • (J * vecMulVec v (star v) * J)).toSquareBlockProp P =
      J_P * (1 + (-((2 * t.re : ℝ) : ℂ)) • vecMulVec v_P w_P) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm]
    ext i j
    simp only [toSquareBlockProp_def, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, vecMulVec_apply,
      Pi.star_apply, J, J_P, v_P, w_P]
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq]; ring
    · have hij' : (i : n) ≠ (j : n) := fun h ↦ hij (Subtype.ext h)
      simp only [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij']; ring
  have hdot : w_P ⬝ᵥ v_P = ((∑ l ∈ Finset.univ.filter P, d l * ‖v l‖ ^ 2 : ℝ) : ℂ) := by
    have hwv : w_P ⬝ᵥ v_P = star v_P ⬝ᵥ J_P *ᵥ v_P := by
      simp only [w_P, v_P, J_P, dotProduct, mulVec_diagonal, Pi.star_apply, mul_assoc]
    rw [hwv, Matrix.star_dotProduct_diagonal_mulVec]
    simp only [v_P, Complex.ofReal_sum, Complex.ofReal_mul, Complex.coe_algebraMap,
      Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ Finset.mem_filter_univ _)]
  rw [hblk, Matrix.det_mul, Matrix.det_diagonal, TauCeti.det_one_add_smul_vecMulVec, hdot]
  push_cast
  ring

/-- Extracting the diagonal entry `D k k = d k * (p_le / p_lt)` of a block-diagonal factor `D` from
its closed and strict initial-segment determinants. -/
private theorem diag_eq_of_det_toSquareBlockProp [LinearOrder α] {d : n → ℝ} {o : n → α}
    {D : Matrix n n ℂ} {p_lt p_le : ℝ} {k : n} (hd : ∀ i : n, d i ≠ 0)
    (ho : Function.Injective o) (hD : D.BlockTriangular o) (hp_lt : p_lt ≠ 0)
    (hdet_le : (D.toSquareBlockProp fun j ↦ o j ≤ o k).det =
      (∏ j : {j // o j ≤ o k}, (d j : ℂ)) * (p_le : ℂ))
    (hdet_lt : (D.toSquareBlockProp fun j ↦ o j < o k).det =
      (∏ j : {j // o j < o k}, (d j : ℂ)) * (p_lt : ℂ)) :
    D k k = (d k : ℂ) * ((p_le / p_lt : ℝ) : ℂ) := by
  have hD_le : (D.toSquareBlockProp fun j ↦ o j ≤ o k).det = ∏ j : {j // o j ≤ o k}, D j j :=
    hD.submatrix.det_eq_prod_diag (ho.comp Subtype.val_injective)
  have hD_lt : (D.toSquareBlockProp fun j ↦ o j < o k).det = ∏ j : {j // o j < o k}, D j j :=
    hD.submatrix.det_eq_prod_diag (ho.comp Subtype.val_injective)
  rw [hD_le] at hdet_le
  rw [hD_lt] at hdet_lt
  have hprod_split (f : n → ℂ) :
      ∏ j : {j // o j ≤ o k}, f j = f k * ∏ j : {j // o j < o k}, f j := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun j : n ↦ o j ≤ o k)
        (fun _ ↦ Finset.mem_filter_univ _),
      filter_le_eq_insert_filter_lt ho k, Finset.prod_insert (by simp),
      Finset.prod_subtype (Finset.univ.filter fun j : n ↦ o j < o k)
        (fun _ ↦ Finset.mem_filter_univ _)]
  rw [hprod_split (fun j ↦ D j j), hprod_split (fun j ↦ (d j : ℂ)), hdet_lt] at hdet_le
  have hne : (∏ j : {j // o j < o k}, (d j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hd i)
  have hDkk : D k k * (p_lt : ℂ) = (d k : ℂ) * (p_le : ℂ) :=
    mul_left_cancel₀ hne (by linear_combination hdet_le)
  rw [Complex.ofReal_div, ← mul_div_assoc]
  exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hp_lt) hDkk

/-- Hermitian block `LDU` factorization `G = Uᴴ * D * U` of the transvection Gram matrix `G`, with
explicit diagonal entries `D k k = d k * (p_le k / p_lt k)`. -/
private theorem exists_hermitian_blockLDU_gram [LinearOrder α] {d : n → ℝ} {o : n → α} {v : n → ℂ}
    {t : ℂ} (hd : ∀ i : n, d i ≠ 0) (ho : Function.Injective o)
    (hv : star v ⬝ᵥ diagonal (fun i ↦ (d i : ℂ)) *ᵥ v = 0)
    (hp_lt : ∀ k : n,
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2)
    (hp_le : ∀ k : n,
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) :
    let J : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ)
    let G : Matrix n n ℂ :=
      (J.unitaryTransvection (starRingEnd ℂ) v (-t))ᴴ * J *
        J.unitaryTransvection (starRingEnd ℂ) v (-t)
    ∃ U D : Matrix n n ℂ,
      U.BlockUnitriangular o ∧ D.BlockTriangular o ∧ D.BlockTriangular (toDual ∘ o) ∧
      G = Uᴴ * D * U ∧
      ∀ k : n, D k k = (d k : ℂ) *
        (((1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) /
          (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2) : ℝ) :
            ℂ) := by
  intro J G
  have hJ : J.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)
  have hG_eq : G = J - ((2 * t.re : ℝ) : ℂ) • (J * vecMulVec v (star v) * J) := by
    have h := Matrix.conjTranspose_unitaryTransvection_mul_mul (v := v) hJ (-t)
    have hcoeff : -t + star (-t) = -((2 * t.re : ℝ) : ℂ) := by
      rw [star_neg, ← neg_add, ← starRingEnd_apply, Complex.add_conj]
    rwa [hv, mul_zero, add_zero, hcoeff, neg_smul, ← sub_eq_add_neg] at h
  have hminors : ∀ k : n, IsUnit (G.toSquareBlockProp fun j ↦ o j ≤ o k).det := fun k ↦ by
    rw [hG_eq, det_toSquareBlockProp_gram]
    refine isUnit_iff_ne_zero.mpr (mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (hp_le k).ne'))
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hd i)
  obtain ⟨D, U, hD, hD₁, -, -, hU, hLDU⟩ :=
    Matrix.IsHermitian.exists_blockLDU (G := G) (Matrix.isHermitian_conjTranspose_mul_mul _ hJ)
      hminors
  refine ⟨U, D, hU, hD, hD₁, hLDU, fun k ↦ ?_⟩
  have hdet_le := Matrix.det_toSquareBlockProp_blockLDU (D := D) hU.conjTranspose hU
    (p := fun j ↦ o j ≤ o k) (fun _ _ hji hi ↦ hji.trans hi)
  have hdet_lt := Matrix.det_toSquareBlockProp_blockLDU (D := D) hU.conjTranspose hU
    (p := fun j ↦ o j < o k) (fun _ _ hji hi ↦ hji.trans_lt hi)
  rw [← hLDU, hG_eq, det_toSquareBlockProp_gram] at hdet_le hdet_lt
  exact diag_eq_of_det_toSquareBlockProp hd ho hD (hp_lt k).ne' hdet_le.symm hdet_lt.symm

/-- Rescaling a real diagonal matrix `J` by `S = diagonal (√(q ·))` recovers any block-diagonal
matrix `D` (for injective `o`) with diagonal entries `d k * q k`. -/
private theorem conjTranspose_diagonal_sqrt_mul_eq [LinearOrder α] {o : n → α} {d q : n → ℝ}
    {D : Matrix n n ℂ} (ho : Function.Injective o) (hq : ∀ k, 0 ≤ q k)
    (hD : D.BlockTriangular o) (hD₁ : D.BlockTriangular (toDual ∘ o))
    (hD_diag : ∀ k, D k k = (d k : ℂ) * (q k : ℂ)) :
    (diagonal fun k ↦ (√(q k) : ℂ))ᴴ * diagonal (fun k ↦ (d k : ℂ)) *
        diagonal (fun k ↦ (√(q k) : ℂ)) = D := by
  have hS_conj : (diagonal fun k ↦ (√(q k) : ℂ))ᴴ = diagonal fun k ↦ (√(q k) : ℂ) := by
    rw [Matrix.diagonal_conjTranspose]
    congr
    ext k
    exact Complex.conj_ofReal _
  rw [hS_conj]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, hD_diag i]
    rw [mul_comm (√(q i) : ℂ), mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq i)]
  · have hD0 : D i j = 0 := by
      rcases lt_or_gt_of_ne (ho.ne hij) with hlt | hgt
      · exact hD₁ (toDual_lt_toDual.mpr hlt)
      · exact hD hgt
    simp [diagonal_mul_diagonal, hij, hD0]

/-- **Completing-squares factorization for an isotropic unitary transvection.** Let
`J = diagonal (fun i ↦ (d i : ℂ))` for nonzero `d : n → ℝ`, let `o : n → α` be an injective
ranking into a linear order, and let `v : n → ℂ` be isotropic for `J`. If every prefix factor
`p_lt k = 1 - 2 * t.re * ∑ l with o l < o k, d l * ‖v l‖ ^ 2` and
`p_le k = 1 - 2 * t.re * ∑ l with o l ≤ o k, d l * ‖v l‖ ^ 2` is positive, then
`J.unitaryTransvection (starRingEnd ℂ) v (-t) = h * b` with `h ∈ Matrix.unitaryGroupOf J`,
`b` invertible and block upper triangular for `o`, and diagonal entries
`b k k = exp ((log (p_le k) - log (p_lt k)) / 2)`. -/
theorem exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular [LinearOrder α]
    {d : n → ℝ} {o : n → α} {v : n → ℂ} {t : ℂ} (hd : ∀ i : n, d i ≠ 0)
    (ho : Function.Injective o) (hv : star v ⬝ᵥ diagonal (fun i ↦ (d i : ℂ)) *ᵥ v = 0)
    (hp_lt : ∀ k : n,
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2)
    (hp_le : ∀ k : n,
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) :
    ∃ (h : Matrix.unitaryGroupOf (diagonal (fun i ↦ (d i : ℂ)))) (b : Matrix n n ℂ),
      b.BlockTriangular o ∧ b.det ≠ 0 ∧
      (diagonal (fun i ↦ (d i : ℂ))).unitaryTransvection (starRingEnd ℂ) v (-t) =
        ((h : GL n ℂ) : Matrix n n ℂ) * b ∧
      ∀ k : n, b k k = Real.exp
        ((Real.log (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) -
          Real.log (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2)) /
            2) := by
  let J : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ)
  let M : Matrix n n ℂ := J.unitaryTransvection (starRingEnd ℂ) v (-t)
  obtain ⟨U, D, hU, hD, hD₁, hG, hD_diag⟩ := exists_hermitian_blockLDU_gram hd ho hv hp_lt hp_le
  let q (k : n) : ℝ :=
    (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) /
      (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2)
  have hq_pos (k : n) : 0 < q k := div_pos (hp_le k) (hp_lt k)
  let b : Matrix n n ℂ := diagonal (fun k ↦ (√(q k) : ℂ)) * U
  have hb_det : b.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, hU.det_eq_one, mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hq_pos k)).ne'
  have hbGb : bᴴ * J * b = Mᴴ * J * M := by
    calc bᴴ * J * b = Uᴴ * ((diagonal fun k ↦ (√(q k) : ℂ))ᴴ * J *
            diagonal fun k ↦ (√(q k) : ℂ)) * U := by
          simp only [b, conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * D * U := by
          rw [conjTranspose_diagonal_sqrt_mul_eq ho (fun k ↦ (hq_pos k).le) hD hD₁ hD_diag]
      _ = Mᴴ * J * M := hG.symm
  have hM_det : M.det = 1 :=
    Matrix.det_unitaryTransvection (by rwa [TauCeti.starRingEnd_comp_eq_star]) (-t)
  have hMb_det : (M * b⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul, hM_det, one_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hb_det
  let hGL : GL n ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero (M * b⁻¹) hMb_det
  have hh_mem : hGL ∈ Matrix.unitaryGroupOf J := by
    rw [Matrix.mem_unitaryGroupOf_iff, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
      star_eq_conjTranspose, conjTranspose_mul]
    calc (b⁻¹)ᴴ * Mᴴ * J * (M * b⁻¹) = (b⁻¹)ᴴ * (Mᴴ * J * M) * b⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = ((b⁻¹)ᴴ * bᴴ) * J * (b * b⁻¹) := by rw [← hbGb]; simp only [Matrix.mul_assoc]
      _ = J := by
          rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb_det),
            conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨hGL, hh_mem⟩, b, (blockTriangular_diagonal _).mul hU.blockTriangular, hb_det, ?_,
    fun k ↦ ?_⟩
  · rw [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb_det), Matrix.mul_one]
  · simp only [b, Matrix.diagonal_mul, hU.apply_of_eq rfl, Matrix.one_apply_eq, mul_one]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hq_pos k),
      Real.log_div (hp_le k).ne' (hp_lt k).ne', one_div, div_eq_mul_inv]

end BlockLDU

/-! ### Character decay along a positive-first ordering -/

section CharacterDecay

variable {n α : Type*} [Fintype n] [LinearOrder α]

/-- Elementary logarithm bound: for `1 ≤ y` and `0 ≤ η ≤ 2⁻¹`, `log y - 2 * η ≤ log (y - η)`. -/
private theorem log_sub_two_mul_le_log_sub {y η : ℝ} (hy : 1 ≤ y) (hη : 0 ≤ η) (hη' : η ≤ 2⁻¹) :
    Real.log y - 2 * η ≤ Real.log (y - η) := by
  have hy_sub_pos : 0 < y - η := by linarith
  have h1 : Real.log (y / (y - η)) ≤ 2 * η :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hy_sub_pos)).trans
      (by rw [div_sub_one hy_sub_pos.ne', div_le_iff₀ hy_sub_pos]; nlinarith)
  rw [Real.log_div (by linarith) hy_sub_pos.ne'] at h1
  linarith

/-- From `0 ≤ (s : ℝ) * x` for a sign `s : ℤˣ`, extract `0 ≤ x` when `s = 1` and `x ≤ 0` when
`s ≠ 1`. -/
private theorem nonneg_and_nonpos_of_unit_mul_nonneg {s : ℤˣ} {x : ℝ} (h : 0 ≤ (s : ℝ) * x) :
    (s = 1 → 0 ≤ x) ∧ (s ≠ 1 → x ≤ 0) :=
  ⟨fun hs ↦ by simpa [hs] using h,
    fun hs ↦ by simpa [Int.units_ne_iff_eq_neg.mp hs] using h⟩

/-- The `τ ≤ 0` branch of `log_character_bound_of_sign_weight`, using
`TauCeti.sum_mul_le_of_bipartition_gap`. -/
private theorem log_character_bound_of_nonpos {s : n → ℤˣ} {u : n → ℤ} {B η y : ℝ} {L : n → ℝ}
    (hu : ∀ i j, s i = 1 → s j = -1 → u i + 1 ≤ u j) (hB₂ : 2⁻¹ ≤ B)
    (hsum_all : ∑ k : n, L k = 0) (hsign : ∀ k : n, 0 ≤ (s k : ℝ) * L k)
    (hsum_pos : ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k = Real.log (y - η))
    (hlog_ge : Real.log y - 2 * η ≤ Real.log (y - η)) (hη : 0 ≤ η) :
    (∑ k : n, L k * u k) / 2 ≤ 2 * (B * η) - Real.log y * 2⁻¹ := by
  classical
  have hgap := sum_mul_le_of_bipartition_gap (S := Finset.univ) (p := fun k : n ↦ s k = 1)
    (L := L) (u := fun k ↦ (u k : ℝ)) (δ := 1)
    (fun i _ j _ hi hj ↦ by exact_mod_cast hu i j hi (Int.units_ne_iff_eq_neg.mp hj))
    hsum_all (fun k _ hk ↦ (nonneg_and_nonpos_of_unit_mul_nonneg (hsign k)).1 hk)
    (fun k _ hk ↦ (nonneg_and_nonpos_of_unit_mul_nonneg (hsign k)).2 hk)
  rw [one_mul, hsum_pos] at hgap
  nlinarith

/-- The `0 ≤ τ` branch of `log_character_bound_of_sign_weight`, using
`Finset.abs_sum_le_sum_abs`. -/
private theorem log_character_bound_of_nonneg {s : n → ℤˣ} {u : n → ℤ} {B η y : ℝ} {L : n → ℝ}
    (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2⁻¹ ≤ B) (hsum_all : ∑ k : n, L k = 0)
    (hsign : ∀ k : n, (s k : ℝ) * L k ≤ 0)
    (hsum_pos : ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k = Real.log (y - η))
    (hlog_ge : Real.log y - 2 * η ≤ Real.log (y - η)) (hy : 1 ≤ y) (hy_sub_pos : 0 < y - η)
    (hy_sub_le : y - η ≤ 1) :
    (∑ k : n, L k * u k) / 2 ≤ 2 * (B * η) - Real.log y * 2⁻¹ := by
  have habs_L : ∑ k : n, |L k| = -(2 * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k) := by
    have hterm (k : n) : |L k| = L k - 2 * if s k = 1 then L k else 0 := by
      have hs := nonneg_and_nonpos_of_unit_mul_nonneg (x := -L k) (by linarith [hsign k])
      split_ifs with hk
      · rw [abs_of_nonpos (neg_nonneg.mp (hs.1 hk))]; ring
      · rw [abs_of_nonneg (neg_nonpos.mp (hs.2 hk))]; ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hsum_all,
      zero_sub]
  have hbound :
      ∑ k : n, L k * u k ≤ -(2 * B * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k) :=
    calc ∑ k : n, L k * u k ≤ |∑ k : n, L k * u k| := le_abs_self _
      _ ≤ ∑ k : n, |L k * u k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : n, |L k| * |(u k : ℝ)| := Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : n, |L k| * B :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
      _ = (∑ k : n, |L k|) * B := (Finset.sum_mul _ _ _).symm
      _ = -(2 * B * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k) := by rw [habs_L]; ring
  have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog_nonpos : Real.log (y - η) ≤ 0 := Real.log_nonpos hy_sub_pos.le hy_sub_le
  rw [hsum_pos] at hbound
  nlinarith

/-- Logarithmic character bound for a positive-first ordering and gap-`1` weight. -/
private theorem log_character_bound_of_sign_weight {s : n → ℤˣ} {o : n → α} {u : n → ℤ}
    {B η y τ : ℝ} {x : n → ℝ} (ho_inj : Function.Injective o)
    (ho_pos : ∀ i j, s i = 1 → s j = -1 → o i < o j)
    (hu : ∀ i j, s i = 1 → s j = -1 → u i + 1 ≤ u j)
    (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2⁻¹ ≤ B) (hx_sign : ∀ k : n, 0 ≤ (s k : ℝ) * x k)
    (hsum_x : ∑ k : n, x k = 0)
    (hp_lt : ∀ k : n, 0 < 1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l)
    (hp_le : ∀ k : n, 0 < 1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l)
    (hpos_eq : 1 - τ * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), x k = y - η)
    (hy : 1 ≤ y) (hη : 0 ≤ η) (hη' : η ≤ 2⁻¹) :
    (∑ k : n,
      (Real.log (1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l) -
        Real.log (1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l)) * u k) / 2 ≤
      2 * (B * η) - Real.log y * 2⁻¹ := by
  classical
  -- Telescope `L k` across all indices (sum `0`) and across the `+1` indices (sum `log (y - η)`).
  let L (k : n) : ℝ :=
    Real.log (1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l) -
      Real.log (1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l)
  have hdiff (k : n) :
      (1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l) -
        (1 - τ * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l) = -(τ * x k) := by
    rw [filter_le_eq_insert_filter_lt ho_inj k, Finset.sum_insert (by simp)]; ring
  have hsum_all : ∑ k : n, L k = 0 := by
    simpa only [L, hsum_x, mul_zero, sub_zero, Real.log_one] using
      sum_sub_sum_filter_le_filter_lt (fun r : ℝ ↦ Real.log (1 - τ * r)) ho_inj x Finset.univ
        (by simp)
  have hsum_pos : ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k = Real.log (y - η) := by
    have hT : ∀ l ∉ Finset.univ.filter (fun k ↦ s k = 1),
        ∀ k ∈ Finset.univ.filter (fun k ↦ s k = 1), o k < o l := fun l hl k hk ↦
      ho_pos k l (Finset.mem_filter.mp hk).2 (Int.units_ne_iff_eq_neg.mp (by simpa using hl))
    simpa only [L, hpos_eq, mul_zero, sub_zero, Real.log_one] using
      sum_sub_sum_filter_le_filter_lt (fun r : ℝ ↦ Real.log (1 - τ * r)) ho_inj x
        (Finset.univ.filter fun k ↦ s k = 1) hT
  have hlog_ge : Real.log y - 2 * η ≤ Real.log (y - η) := log_sub_two_mul_le_log_sub hy hη hη'
  -- Split on the sign of `τ`: `τ ≤ 0` uses the bipartition gap; `0 ≤ τ` uses the `L¹` bound.
  rcases le_total τ 0 with hτ | hτ
  · have hsign (k : n) : 0 ≤ (s k : ℝ) * L k :=
      mul_log_sub_nonneg (hp_lt k) (hp_le k) (by
        rw [hdiff k, show (s k : ℝ) * -(τ * x k) = (-τ) * ((s k : ℝ) * x k) by ring]
        exact mul_nonneg (neg_nonneg.mpr hτ) (hx_sign k))
    exact log_character_bound_of_nonpos hu hB₂ hsum_all hsign hsum_pos hlog_ge hη
  · have hsign (k : n) : (s k : ℝ) * L k ≤ 0 := by
      have h := mul_log_sub_nonneg (hp_lt k) (hp_le k) (c := -(s k : ℝ)) (by
        rw [hdiff k, show (-(s k : ℝ)) * -(τ * x k) = τ * ((s k : ℝ) * x k) by ring]
        exact mul_nonneg hτ (hx_sign k))
      linarith
    have hy_sub_le : y - η ≤ 1 := by
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), x k :=
        Finset.sum_nonneg fun k hk ↦ by simpa [(Finset.mem_filter.mp hk).2] using hx_sign k
      nlinarith
    exact log_character_bound_of_nonneg hB hB₂ hsum_all hsign hsum_pos hlog_ge hy (by linarith)
      hy_sub_le

/-- Positivity of any down-closed prefix factor `1 - 2 * t.re * ∑ l with q l, x l` for a zero-sum
signed family with `2 * t.re * ∑_{s l = 1} x l = 1 - (y - η)`. -/
private theorem one_sub_two_mul_re_sum_filter_pos {s : n → ℤˣ} {x : n → ℝ} {t_re y η : ℝ}
    (hx_sign : ∀ k : n, 0 ≤ (s k : ℝ) * x k) (hsum_x : ∑ k : n, x k = 0)
    (hpos_eq : 2 * t_re * ∑ l ∈ Finset.univ.filter (fun l ↦ s l = 1), x l = 1 - (y - η))
    (hy : 1 ≤ y) (hη' : η ≤ 2⁻¹) (q : n → Prop) [DecidablePred q]
    (hq : ∀ i j, s i = 1 → s j = -1 → q j → q i) :
    0 < 1 - 2 * t_re * ∑ l ∈ Finset.univ.filter q, x l := by
  have hnn : 0 ≤ ∑ l ∈ Finset.univ.filter q, x l :=
    sum_filter_nonneg_of_sum_eq_zero (S := Finset.univ) (p := fun k ↦ s k = 1) (q := q)
      (fun i _ j _ hi hj hqj ↦ hq i j hi (Int.units_ne_iff_eq_neg.mp hj) hqj)
      hsum_x (fun k _ hk ↦ (nonneg_and_nonpos_of_unit_mul_nonneg (hx_sign k)).1 hk)
      (fun k _ hk ↦ (nonneg_and_nonpos_of_unit_mul_nonneg (hx_sign k)).2 hk)
  have hle : ∑ l ∈ Finset.univ.filter q, x l ≤
      ∑ l ∈ Finset.univ.filter (fun l ↦ s l = 1), x l := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hs := nonneg_and_nonpos_of_unit_mul_nonneg (hx_sign l)
    split_ifs with hql hsl hsl
    · exact le_rfl
    · exact hs.2 hsl
    · exact hs.1 hsl
    · exact le_rfl
  rcases le_total t_re 0 with ht_re | ht_re <;> nlinarith

/-- **Completing-squares factorization with diagonal character decay.** Let `o : n → α` be an
injective ranking into a linear order putting signs `+1` before `-1`, let `u : n → ℤ` have gap `1`
across signs and `|u i| ≤ B` with `2⁻¹ ≤ B`, and let `v` be isotropic for
`J = diagonal (fun i ↦ (s i : ℂ))`. If `y - η = 1 - t.re * ∑ i, ‖v i‖ ^ 2` with `1 ≤ y` and
`0 ≤ η ≤ 2⁻¹`, then `J.unitaryTransvection (starRingEnd ℂ) v (-t) = h * b` with
`h ∈ Matrix.unitaryGroupOf J`, `b` invertible and block upper triangular for `o`, and
`‖∏ k, b k k ^ u k‖ ≤ Real.exp (2 * B * η) / √y`. -/
theorem exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le
    [DecidableEq n] {s : n → ℤˣ} {o : n → α} {u : n → ℤ} {B η y : ℝ} {v : n → ℂ} {t : ℂ}
    (ho_inj : Function.Injective o) (ho_pos : ∀ i j, s i = 1 → s j = -1 → o i < o j)
    (hu : ∀ i j, s i = 1 → s j = -1 → u i + 1 ≤ u j)
    (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2⁻¹ ≤ B)
    (hv : star v ⬝ᵥ diagonal (fun i ↦ (s i : ℂ)) *ᵥ v = 0)
    (ht : y - η = 1 - t.re * ∑ i : n, ‖v i‖ ^ 2) (hy : 1 ≤ y) (hη : 0 ≤ η) (hη' : η ≤ 2⁻¹) :
    ∃ (h : Matrix.unitaryGroupOf (diagonal (fun i ↦ (s i : ℂ)))) (b : Matrix n n ℂ),
      b.BlockTriangular o ∧ b.det ≠ 0 ∧
      (diagonal (fun i ↦ (s i : ℂ))).unitaryTransvection (starRingEnd ℂ) v (-t) =
        ((h : GL n ℂ) : Matrix n n ℂ) * b ∧
      ‖∏ k : n, b k k ^ u k‖ ≤ Real.exp (2 * B * η) / √y := by
  let d (k : n) : ℝ := (s k : ℝ)
  have hd : ∀ k : n, d k ≠ 0 := fun k ↦ Int.cast_ne_zero.mpr (Units.ne_zero (s k))
  have hd_coe : (fun k : n ↦ (d k : ℂ)) = fun k : n ↦ (s k : ℂ) := funext fun k ↦ by simp [d]
  let x (k : n) : ℝ := d k * ‖v k‖ ^ 2
  have hx_sign (k : n) : 0 ≤ (s k : ℝ) * x k := by
    rw [show (s k : ℝ) * x k = ((s k : ℝ) * (s k : ℝ)) * ‖v k‖ ^ 2 by ring]
    exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hsum_x : ∑ k : n, x k = 0 :=
    sum_mul_norm_sq_eq_zero_of_isotropic (by simpa [d] using hv)
  have hsum_pos_eq : 2 * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), x k = ∑ k : n, ‖v k‖ ^ 2 := by
    have hsq (k : n) : ‖v k‖ ^ 2 = 2 * (if s k = 1 then x k else 0) - x k := by
      split_ifs with hk
      · simp only [hk, x, d, Units.val_one, Int.cast_one, one_mul]; ring
      · simp only [Int.units_ne_iff_eq_neg.mp hk, x, d, Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, neg_mul, one_mul]; ring
    simp only [hsq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hsum_x, sub_zero]
  have hpos_eq : 1 - 2 * t.re * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), x k = y - η := by
    rw [← hsum_pos_eq] at ht; linarith
  have hp_lt (k : n) :
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2 :=
    one_sub_two_mul_re_sum_filter_pos hx_sign hsum_x (by linarith) hy hη' (fun l ↦ o l < o k)
      (fun i j hi hj hjk ↦ (ho_pos i j hi hj).trans hjk)
  have hp_le (k : n) :
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2 :=
    one_sub_two_mul_re_sum_filter_pos hx_sign hsum_x (by linarith) hy hη' (fun l ↦ o l ≤ o k)
      (fun i j hi hj hjk ↦ (ho_pos i j hi hj).le.trans hjk)
  obtain ⟨h, b, hb_tri, hb_det, h_eq, hb_diag⟩ :=
    exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular hd ho_inj
      (by rwa [hd_coe]) hp_lt hp_le
  refine ⟨⟨h.val, by simpa only [hd_coe] using h.property⟩, b, hb_tri, hb_det,
    by simpa only [hd_coe] using h_eq, ?_⟩
  have hlog_bound := log_character_bound_of_sign_weight ho_inj ho_pos hu hB hB₂ hx_sign hsum_x
    hp_lt hp_le hpos_eq hy hη hη'
  calc ‖∏ k : n, b k k ^ u k‖
      = Real.exp ((∑ k : n,
          (Real.log (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) -
            Real.log (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k),
              d l * ‖v l‖ ^ 2)) * u k) / 2) := by
        simp only [hb_diag, norm_prod, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_mul_intCast, ← Real.exp_sum]
        congr 1; rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ Real.exp (2 * (B * η) - Real.log y * 2⁻¹) := Real.exp_le_exp.mpr hlog_bound
    _ = Real.exp (2 * B * η) / √y := by
        rw [Real.exp_sub, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), one_div, mul_assoc]

end CharacterDecay

end TauCeti
