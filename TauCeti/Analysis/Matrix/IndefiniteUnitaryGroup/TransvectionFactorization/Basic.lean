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
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart
import TauCeti.Algebra.Order.Ring.Units
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Completing-squares factorization for isotropic unitary transvections

For an indefinite diagonal Hermitian form `J = Matrix.diagonal (fun i ↦ (d i : ℂ))` with nonzero
real entries `d : n → ℝ` and an isotropic vector `v` (`star v ⬝ᵥ J *ᵥ v = 0`), the rank-one
unitary transvection `M = J.unitaryTransvection (starRingEnd ℂ) v (-t)` has determinant `1`
(`Matrix.det_unitaryTransvection`) and Gram matrix
`Mᴴ * J * M = J - ((2 * t.re : ℝ) : ℂ) • (J * vecMulVec v (star v) * J)`
(specializing `Matrix.transpose_map_unitaryTransvection_mul_mul`).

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

omit [DecidableEq n] in
/-- A product of nonzero real numbers cast to `ℂ` over any subtype is nonzero. -/
private theorem prod_ofReal_ne_zero {d : n → ℝ} (hd : ∀ i : n, d i ≠ 0) (P : n → Prop)
    [DecidablePred P] : (∏ i : {i // P i}, (d i : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hd i)

/-- Principal minor formula for the Gram matrix `Mᴴ * J * M` of an isotropic unitary transvection
`M = J.unitaryTransvection (starRingEnd ℂ) v (-t)` with `J = diagonal (fun i ↦ (d i : ℂ))`. -/
private theorem det_toSquareBlockProp_gram_unitaryTransvection {d : n → ℝ} {v : n → ℂ} {t : ℂ}
    (hv : star v ⬝ᵥ diagonal (fun i ↦ (d i : ℂ)) *ᵥ v = 0) (P : n → Prop) [DecidablePred P] :
    ((((diagonal fun i ↦ (d i : ℂ)).unitaryTransvection (starRingEnd ℂ) v (-t))ᴴ *
        (diagonal fun i ↦ (d i : ℂ)) *
        (diagonal fun i ↦ (d i : ℂ)).unitaryTransvection (starRingEnd ℂ) v (-t)).toSquareBlockProp
          P).det =
      (∏ i : {i // P i}, (d i : ℂ)) *
        ((1 - 2 * t.re * ∑ l ∈ Finset.univ.filter P, d l * ‖v l‖ ^ 2 : ℝ) : ℂ) := by
  set J : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ)
  have hG_eq : (J.unitaryTransvection (starRingEnd ℂ) v (-t))ᴴ * J *
      J.unitaryTransvection (starRingEnd ℂ) v (-t) =
      J - ((2 * t.re : ℝ) : ℂ) • (J * vecMulVec v (star v) * J) := by
    have hJ : (J.map (starRingEnd ℂ))ᵀ = (1 : ℂ) • J := by
      rw [one_smul, Matrix.transpose_map_starRingEnd]
      simpa only [J, Complex.coe_algebraMap] using
        (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) d).eq
    have h := Matrix.transpose_map_unitaryTransvection_mul_mul (v := v) (Q := J)
      (σ := starRingEnd ℂ) starRingEnd_self_apply hJ (-t)
    have hrank : vecMulVec (J *ᵥ v) (star v ᵥ* J) = J * vecMulVec v (star v) * J := by
      rw [← mul_vecMulVec, ← vecMulVec_mul, Matrix.mul_assoc]
    have hcoeff : -t + star (-t) = -((2 * t.re : ℝ) : ℂ) := by
      rw [star_neg, ← neg_add, ← starRingEnd_apply, Complex.add_conj]
    simpa only [Matrix.transpose_map_starRingEnd, TauCeti.starRingEnd_comp_eq_star, one_mul,
      starRingEnd_apply, hrank, hv, mul_zero, add_zero, hcoeff, neg_smul, ← sub_eq_add_neg] using h
  rw [hG_eq, Matrix.det_toSquareBlockProp_diagonal_sub_smul_vecMulVec]
  have hsum : ∑ l ∈ Finset.univ.filter P, star v l * (d l : ℂ) * v l =
      ((∑ l ∈ Finset.univ.filter P, d l * ‖v l‖ ^ 2 : ℝ) : ℂ) := by
    have hquad := Matrix.star_dotProduct_diagonal_mulVec
      (d := fun i : {i // P i} ↦ (d i : ℂ)) (v := fun i : {i // P i} ↦ v i)
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, ← mul_assoc] at hquad
    rw [Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ Finset.mem_filter_univ _)
        (fun l ↦ star v l * (d l : ℂ) * v l),
      Complex.ofReal_sum,
      Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ Finset.mem_filter_univ _)
        (fun l ↦ ((d l * ‖v l‖ ^ 2 : ℝ) : ℂ))]
    simpa only [Complex.ofReal_mul, Complex.coe_algebraMap, Pi.star_apply] using hquad
  rw [hsum]
  push_cast
  ring

/-- Hermitian block `LDU` factorization `G = Uᴴ * D * U` of the transvection Gram matrix `G`, with
explicit diagonal entries `D k k = d k * (p_le k / p_lt k)`. -/
private theorem exists_hermitian_blockLDU_gram [LinearOrder α] {d : n → ℝ} {o : n → α} {v : n → ℂ}
    {t : ℂ} (hd : ∀ i : n, d i ≠ 0) (ho : Function.Injective o)
    (hv : star v ⬝ᵥ diagonal (fun i ↦ (d i : ℂ)) *ᵥ v = 0)
    (hp_lt : ∀ k : n,
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2)
    (hp_le : ∀ k : n,
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) :
    ∃ U D : Matrix n n ℂ,
      U.BlockUnitriangular o ∧ D.BlockTriangular o ∧ D.BlockTriangular (toDual ∘ o) ∧
      ((diagonal fun i ↦ (d i : ℂ)).unitaryTransvection (starRingEnd ℂ) v (-t))ᴴ *
          (diagonal fun i ↦ (d i : ℂ)) *
          (diagonal fun i ↦ (d i : ℂ)).unitaryTransvection (starRingEnd ℂ) v (-t) =
        Uᴴ * D * U ∧
      ∀ k : n, D k k = (d k : ℂ) *
        (((1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), d l * ‖v l‖ ^ 2) /
          (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), d l * ‖v l‖ ^ 2) : ℝ) :
            ℂ) := by
  set J : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ)
  set G : Matrix n n ℂ :=
    (J.unitaryTransvection (starRingEnd ℂ) v (-t))ᴴ * J *
      J.unitaryTransvection (starRingEnd ℂ) v (-t)
  -- Every closed initial-segment principal minor of `G` is nonzero, so `G` admits a Hermitian LDU.
  have hminors : ∀ k : n, IsUnit (G.toSquareBlockProp fun j ↦ o j ≤ o k).det := fun k ↦ by
    rw [det_toSquareBlockProp_gram_unitaryTransvection hv]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (prod_ofReal_ne_zero hd _)
      (Complex.ofReal_ne_zero.mpr (hp_le k).ne'))
  obtain ⟨D, U, hD, hD₁, -, -, hU, hLDU⟩ :=
    Matrix.IsHermitian.exists_blockLDU (G := G)
      (Matrix.isHermitian_conjTranspose_mul_mul _ (by
        simpa only [J, Complex.coe_algebraMap] using Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) d))
      hminors
  refine ⟨U, D, hU, hD, hD₁, hLDU, fun k ↦ ?_⟩
  -- Compare closed and strict initial-segment minors of `G = Uᴴ * D * U` to read off `D k k`.
  have hdet_le := Matrix.det_toSquareBlockProp_blockLDU (D := D) hU.conjTranspose hU
    (p := fun j ↦ o j ≤ o k) (fun _ _ hji hi ↦ hji.trans hi)
  have hdet_lt := Matrix.det_toSquareBlockProp_blockLDU (D := D) hU.conjTranspose hU
    (p := fun j ↦ o j < o k) (fun _ _ hji hi ↦ hji.trans_lt hi)
  rw [← hLDU, det_toSquareBlockProp_gram_unitaryTransvection hv] at hdet_le hdet_lt
  have hrel := hD.det_toSquareBlockProp_le_eq_mul_lt ho k
  have hprod_split :
      (∏ j : {j // o j ≤ o k}, (d j : ℂ)) =
        (d k : ℂ) * ∏ j : {j // o j < o k}, (d j : ℂ) := by
    let _ : LinearOrder n := LinearOrder.lift' o ho
    let _ : LocallyFiniteOrderBot n :=
      LocallyFiniteOrderBot.ofIic' n (fun a ↦ Finset.univ.filter (· ≤ a)) (fun _ _ ↦ by simp)
    have hle : (∏ j : {j // o j ≤ o k}, (d j : ℂ)) = ∏ j ∈ Finset.Iic k, (d j : ℂ) :=
      (Finset.prod_subtype (Finset.Iic k) (fun _ ↦ Finset.mem_Iic) (fun j ↦ (d j : ℂ))).symm
    have hlt : (∏ j : {j // o j < o k}, (d j : ℂ)) = ∏ j ∈ Finset.Iio k, (d j : ℂ) :=
      (Finset.prod_subtype (Finset.Iio k) (fun _ ↦ Finset.mem_Iio) (fun j ↦ (d j : ℂ))).symm
    rw [hle, hlt, ← Finset.mul_prod_Iio_eq_prod_Iic]
  rw [← hdet_le, ← hdet_lt, hprod_split] at hrel
  have hDkk : D k k * ((1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k),
        d l * ‖v l‖ ^ 2 : ℝ) : ℂ) =
      (d k : ℂ) * ((1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k),
        d l * ‖v l‖ ^ 2 : ℝ) : ℂ) :=
    mul_left_cancel₀ (prod_ofReal_ne_zero hd _) (by linear_combination -hrel)
  rw [Complex.ofReal_div, ← mul_div_assoc]
  exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (hp_lt k).ne') hDkk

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
          have hsq := Matrix.conjTranspose_diagonal_sqrt_mul_diagonal_mul_diagonal_sqrt
            (𝕜 := ℂ) (d := d) (fun k ↦ (hq_pos k).le)
          have hD_eq : D = diagonal fun k ↦ (d k : ℂ) * (q k : ℂ) := by
            rw [Matrix.eq_diagonal_of_blockTriangular ho hD hD₁]
            exact congrArg diagonal (funext hD_diag)
          rw [hD_eq]
          simpa only [J, Complex.coe_algebraMap] using congrArg (fun X ↦ Uᴴ * X * U) hsq
      _ = Mᴴ * J * M := hG.symm
  have hJunit : IsUnit J :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
      isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hd i)))
  have hfix : star (M * b⁻¹) * J * (M * b⁻¹) = J := by
    let gb : GL n ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero b hb_det
    have hpull := Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq (A := J) (B := bᴴ * J * b)
      (by rw [star_eq_conjTranspose, hbGb.symm]) b⁻¹ b⁻¹
    have hinv := Matrix.conjTranspose_inv_mul_mul_mul_inv_mul (x := gb) (A := J) (B := bᴴ * J * b)
      (by simp [gb, star_eq_conjTranspose]) (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
    rw [star_eq_conjTranspose, hpull]
    simpa [gb] using hinv
  refine ⟨Matrix.unitaryGroupOf.ofMatrix hJunit (M * b⁻¹) hfix, b,
    (blockTriangular_diagonal _).mul hU.blockTriangular, hb_det, ?_, fun k ↦ ?_⟩
  · rw [Matrix.unitaryGroupOf.val_ofMatrix, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb_det), Matrix.mul_one]
  · simp only [b, Matrix.diagonal_mul, hU.apply_of_eq rfl, Matrix.one_apply_eq, mul_one]
    congr 1
    rw [← Real.log_div (hp_le k).ne' (hp_lt k).ne', Real.exp_half, Real.exp_log (hq_pos k)]

end BlockLDU

/-! ### Character decay along a positive-first ordering -/

section CharacterDecay

variable {n α : Type*} [Fintype n] [LinearOrder α]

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
    hsum_all (fun k _ hk ↦ (Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hsign k)).1 hk)
    (fun k _ hk ↦ (Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hsign k)).2 hk)
  rw [one_mul, hsum_pos] at hgap
  have hprod : 0 ≤ (B - 2⁻¹) * η := mul_nonneg (sub_nonneg.mpr hB₂) hη
  linarith

/-- For a balanced (`∑ k, f k = 0`), sign-coherent (`0 ≤ s k * f k`) family `f : n → ℝ`,
twice the sum over the `+1` indices equals the `L¹` norm `∑ k, |f k|`. -/
private theorem two_mul_sum_filter_pos_eq_sum_abs {s : n → ℤˣ} {f : n → ℝ}
    (hsum : ∑ k : n, f k = 0) (hsign : ∀ k : n, 0 ≤ (s k : ℝ) * f k) :
    2 * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), f k = ∑ k : n, |f k| := by
  have hbal := Finset.two_nsmul_sum_max_eq_sum_abs Finset.univ f hsum
  have hmax : ∑ k : n, max (f k) 0 = ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), f k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hs := Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hsign k)
    split_ifs with hsk <;> [exact max_eq_left (hs.1 hsk); exact max_eq_right (hs.2 hsk)]
  rwa [hmax, two_nsmul, ← two_mul] at hbal

/-- The `0 ≤ τ` branch of `log_character_bound_of_sign_weight`, using
`Finset.abs_sum_le_sum_abs`. -/
private theorem log_character_bound_of_nonneg {s : n → ℤˣ} {u : n → ℤ} {B η y : ℝ} {L : n → ℝ}
    (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2⁻¹ ≤ B) (hsum_all : ∑ k : n, L k = 0)
    (hsign : ∀ k : n, (s k : ℝ) * L k ≤ 0)
    (hsum_pos : ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k = Real.log (y - η))
    (hlog_ge : Real.log y - 2 * η ≤ Real.log (y - η)) (hy : 1 ≤ y) :
    (∑ k : n, L k * u k) / 2 ≤ 2 * (B * η) - Real.log y * 2⁻¹ := by
  have habs_L : ∑ k : n, |L k| = -(2 * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), L k) := by
    have hbal := two_mul_sum_filter_pos_eq_sum_abs (s := s) (f := fun k ↦ -L k)
      (by simp only [Finset.sum_neg_distrib, hsum_all, neg_zero]) (fun k ↦ by linarith [hsign k])
    simpa only [abs_neg, Finset.sum_neg_distrib, mul_neg] using hbal.symm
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
  have hprod₁ : 0 ≤ B * (Real.log (y - η) - Real.log y + 2 * η) :=
    mul_nonneg (by linarith) (by linarith)
  have hprod₂ : 0 ≤ (2 * B - 1) * Real.log y := mul_nonneg (by linarith) hlog_nonneg
  rw [hsum_pos] at hbound
  linarith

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
    let _ : LinearOrder n := LinearOrder.lift' o ho_inj
    let _ : LocallyFiniteOrderBot n :=
      LocallyFiniteOrderBot.ofIic' n (fun a ↦ Finset.univ.filter (· ≤ a)) (fun _ _ ↦ by simp)
    have hle_iff (a b : n) : a ≤ b ↔ o a ≤ o b := Iff.rfl
    have hlt_iff (a b : n) : a < b ↔ o a < o b := Iff.rfl
    have hsplit : Finset.univ.filter (fun l ↦ o l ≤ o k) =
        insert k (Finset.univ.filter fun l ↦ o l < o k) := by
      simp_rw [← hle_iff, ← hlt_iff, Finset.filter_ge_eq_Iic, Finset.filter_gt_eq_Iio]
      exact (Finset.insert_Iio k).symm
    rw [hsplit, Finset.sum_insert (by simp)]; ring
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
  have hlog_ge : Real.log y - 2 * η ≤ Real.log (y - η) := by
    have h := Real.mul_abs_log_sub_log_le (a := y) (b := y - η) (m := 2⁻¹)
      (by linarith) (by linarith)
    have hle : Real.log y - Real.log (y - η) ≤ |Real.log y - Real.log (y - η)| := le_abs_self _
    have habs : |y - (y - η)| = η := by rw [sub_sub_cancel, abs_of_nonneg hη]
    rw [habs] at h; linarith
  -- Split on the sign of `τ`: `τ ≤ 0` uses the bipartition gap; `0 ≤ τ` uses the `L¹` bound.
  rcases le_total τ 0 with hτ | hτ
  · have hsign (k : n) : 0 ≤ (s k : ℝ) * L k :=
      mul_log_sub_nonneg (hp_lt k) (hp_le k) (by
        have hmul : (s k : ℝ) * -(τ * x k) = (-τ) * ((s k : ℝ) * x k) := by ring
        rw [hdiff k, hmul]
        exact mul_nonneg (neg_nonneg.mpr hτ) (hx_sign k))
    exact log_character_bound_of_nonpos hu hB₂ hsum_all hsign hsum_pos hlog_ge hη
  · have hsign (k : n) : (s k : ℝ) * L k ≤ 0 := by
      have h := mul_log_sub_nonneg (hp_lt k) (hp_le k) (c := -(s k : ℝ)) (by
        have hmul : -(s k : ℝ) * -(τ * x k) = τ * ((s k : ℝ) * x k) := by ring
        rw [hdiff k, hmul]
        exact mul_nonneg hτ (hx_sign k))
      linarith
    exact log_character_bound_of_nonneg hB hB₂ hsum_all hsign hsum_pos hlog_ge hy

/-- Positivity of `1 - τ * ∑_{l ∈ q} x l` for any sign-downward-closed predicate `q` on a
zero-sum, sign-coherent family `x` when `0 < 1 - τ * ∑_{s l = 1} x l`. -/
private lemma one_sub_mul_sum_filter_pos {s : n → ℤˣ} {x : n → ℝ} {τ : ℝ}
    (hx_sign : ∀ k : n, 0 ≤ (s k : ℝ) * x k) (hsum_x : ∑ k : n, x k = 0)
    (hpos : 0 < 1 - τ * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), x k)
    (q : n → Prop) [DecidablePred q] (hq : ∀ i j, s i = 1 → s j = -1 → q j → q i) :
    0 < 1 - τ * ∑ l ∈ Finset.univ.filter q, x l := by
  have hnn : 0 ≤ ∑ l ∈ Finset.univ.filter q, x l :=
    sum_filter_nonneg_of_sum_eq_zero (S := Finset.univ) (p := fun k ↦ s k = 1) (q := q)
      (fun i _ j _ hsi hsj hqj ↦ hq i j hsi (Int.units_ne_iff_eq_neg.mp hsj) hqj)
      hsum_x (fun k _ hsk ↦ (Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hx_sign k)).1 hsk)
      (fun k _ hsk ↦ (Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hx_sign k)).2 hsk)
  have hle : ∑ l ∈ Finset.univ.filter q, x l ≤
      ∑ l ∈ Finset.univ.filter (fun l ↦ s l = 1), x l := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hs := Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hx_sign l)
    split_ifs with hql hsl hsl
    · exact le_rfl
    · exact hs.2 hsl
    · exact hs.1 hsl
    · exact le_rfl
  rcases le_total τ 0 with hc | hc
  · have hcmul := mul_nonpos_of_nonpos_of_nonneg hc hnn
    linarith
  · have hcmul := mul_le_mul_of_nonneg_left hle hc
    linarith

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
  -- 1. Set up the zero-sum, sign-coherent weights `x k = s k * ‖v k‖ ^ 2` and positive-sign sum.
  set d : n → ℝ := fun k ↦ (s k : ℝ) with hd_def
  have hd : ∀ k : n, d k ≠ 0 := fun k ↦ Int.cast_ne_zero.mpr (Units.ne_zero (s k))
  have hd_coe : (fun k : n ↦ (d k : ℂ)) = fun k : n ↦ (s k : ℂ) := funext fun k ↦ by simp [hd_def]
  set x : n → ℝ := fun k ↦ d k * ‖v k‖ ^ 2
  have hx (k : n) : x k = d k * ‖v k‖ ^ 2 := rfl
  have hx_sign (k : n) : 0 ≤ (s k : ℝ) * x k := by
    rw [hx, hd_def, ← mul_assoc]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hsum_x : ∑ k : n, x k = 0 := by
    simpa only [← hx] using
      sum_mul_norm_sq_eq_zero_of_isotropic (d := d) (by simpa [hd_def] using hv)
  have hsum_pos_eq : 2 * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), x k = ∑ k : n, ‖v k‖ ^ 2 :=
    (two_mul_sum_filter_pos_eq_sum_abs hsum_x hx_sign).trans (Finset.sum_congr rfl fun k _ ↦ by
      rcases Int.units_eq_one_or (s k) with h | h <;> simp [hx, hd_def, h])
  have hpos_eq : 1 - 2 * t.re * ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), x k = y - η := by
    rw [← hsum_pos_eq] at ht; linarith
  -- 2. Verify positivity of all prefix Gram minors and invoke the completing-squares factorization.
  have hp_lt (k : n) :
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l :=
    one_sub_mul_sum_filter_pos hx_sign hsum_x (by linarith) (fun l ↦ o l < o k)
      (fun i j hi hj hjk ↦ (ho_pos i j hi hj).trans hjk)
  have hp_le (k : n) :
      0 < 1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l :=
    one_sub_mul_sum_filter_pos hx_sign hsum_x (by linarith) (fun l ↦ o l ≤ o k)
      (fun i j hi hj hjk ↦ (ho_pos i j hi hj).le.trans hjk)
  obtain ⟨h, b, hb_tri, hb_det, h_eq, hb_diag⟩ :=
    exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular hd ho_inj
      (by rwa [hd_coe]) (fun k ↦ by simpa only [hx] using hp_lt k)
      (fun k ↦ by simpa only [hx] using hp_le k)
  refine ⟨⟨h.val, by simpa only [hd_coe] using h.property⟩, b, hb_tri, hb_det,
    by simpa only [hd_coe] using h_eq, ?_⟩
  -- 3. Exponentiate the logarithmic character bound to control `‖∏ k, b k k ^ u k‖`.
  have hlog_bound := log_character_bound_of_sign_weight ho_inj ho_pos hu hB hB₂ hx_sign hsum_x
    hp_lt hp_le hpos_eq hy hη hη'
  calc ‖∏ k : n, b k k ^ u k‖
      = Real.exp ((∑ k : n,
          (Real.log (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l ≤ o k), x l) -
            Real.log (1 - 2 * t.re * ∑ l ∈ Finset.univ.filter (fun l ↦ o l < o k), x l)) *
              u k) / 2) := by
        simp only [hb_diag, ← hx, norm_prod, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_mul_intCast, ← Real.exp_sum]
        congr 1; rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ Real.exp (2 * (B * η) - Real.log y * 2⁻¹) := Real.exp_le_exp.mpr hlog_bound
    _ = Real.exp (2 * B * η) / √y := by
        rw [Real.exp_sub, ← div_eq_mul_inv, Real.exp_half, Real.exp_log (by linarith), mul_assoc]

end CharacterDecay

end TauCeti
