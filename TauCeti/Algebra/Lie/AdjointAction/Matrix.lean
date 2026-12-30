/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.LinearAlgebra.Matrix.Exponential.Truncated
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Matrices of nilpotent adjoint exponentials

`Module.Basis.toMatrixAlgEquiv_expAd` expresses the matrix of the inner automorphism
`exp(ad(t • e))` as `Matrix.expSeries` in the matrix of `ad e`. Any truncation degree
annihilating `ad e` suffices. This identifies adjoint exponentials with polynomial matrix
families in the scalar parameter, without assumptions on Cartan subalgebras or roots.

Over any commutative ring, the matrix of a nilpotent `ad y` is nilpotent
(`Module.Basis.isNilpotent_toMatrixAlgEquiv_ad`), and the invertible matrix `Module.Basis.toGL` of
the inner automorphism `exp (ad y)` is the exponential of that matrix (`Module.Basis.toGL_expAd`).
Conjugating the matrix of `ad x` by the matrix of a Lie automorphism `e` gives the matrix of
`ad (e x)` (`Module.Basis.toGL_mul_toMatrixAlgEquiv_ad_mul_inv`), and the matrix of an endomorphism
commutes with the matrix of `ad y` exactly when the endomorphism commutes with bracketing by `y`
(`Module.Basis.commute_toMatrix_ad_iff`).
-/

public section

namespace Module.Basis

open LieAlgebra Matrix TauCeti

variable {L : Type*} [LieRing L]

section NilpotentAd

variable {R : Type*} [CommRing R] [LieAlgebra R L] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι R L)

/-- The matrix of `ad x` in a basis is nilpotent when `ad x` is. -/
theorem isNilpotent_toMatrixAlgEquiv_ad {x : L} (hx : IsNilpotent (ad R L x)) :
    IsNilpotent (LinearMap.toMatrixAlgEquiv b (ad R L x)) :=
  hx.map (LinearMap.toMatrixAlgEquiv b)

/-- The matrix of an endomorphism `f` commutes with the matrix of `ad y` exactly when `f`
commutes with bracketing by `y`. -/
theorem commute_toMatrix_ad_iff {f : Module.End R L} {y : L} :
    Commute (LinearMap.toMatrix b b f) (LinearMap.toMatrix b b (ad R L y)) ↔
      ∀ x, f ⁅y, x⁆ = ⁅y, f x⁆ := by
  rw [commute_iff_eq, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    (LinearMap.toMatrix b b).injective.eq_iff, LinearMap.ext_iff]
  simp

/-- Conjugating the matrix of `ad x` by the invertible matrix of a Lie automorphism `e` gives the
matrix of `ad (e x)`. -/
theorem toGL_mul_toMatrixAlgEquiv_ad_mul_inv (e : L ≃ₗ⁅R⁆ L) (x : L) :
    (b.toGL e.toLinearEquiv : Matrix ι ι R) * LinearMap.toMatrixAlgEquiv b (ad R L x) *
        ((b.toGL e.toLinearEquiv)⁻¹ : GL ι R) =
      LinearMap.toMatrixAlgEquiv b (ad R L (e x)) := by
  rw [LinearMap.toMatrixAlgEquiv_eq_toMatrix, LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    Units.mul_inv_eq_iff_eq_mul, ← LinearEquiv.toMatrixGL_eq_toGL]
  -- `e` intertwines `ad x` with `ad (e x)`; pointwise this is `e.map_lie`, since `e` and
  -- `e.toLinearEquiv` have the same coercion to a function.
  exact e.toLinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b b
    (LinearMap.ext fun y ↦ e.map_lie x y)

/-- The invertible matrix in the basis `b` of the inner automorphism `exp (ad y)` is the
exponential of the matrix of `ad y`. -/
theorem toGL_expAd [Algebra ℚ R] [LieAlgebra ℚ L] {y : L} (hy : IsNilpotent (ad R L y)) :
    b.toGL (expAd y hy.exists_pow_apply_eq_zero).toLinearEquiv =
      nilpotentExpUnit (b.isNilpotent_toMatrixAlgEquiv_ad hy) := by
  refine Units.ext ?_
  rw [coe_toGL, coe_nilpotentExpUnit, ← LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    ← IsNilpotent.map_exp hy (LinearMap.toMatrixAlgEquiv b)]
  exact congrArg _ (LinearMap.ext (expAd_apply y hy))

end NilpotentAd

section Exponential

variable {K : Type*} [Field K] [LieAlgebra K L] [LieAlgebra ℚ L]

/-- The truncated exponential series of the matrix of `ad e` is the matrix of `exp (ad (t • e))`,
once the truncation degree kills `ad e`. -/
theorem toMatrixAlgEquiv_expAd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) {e : L} {d : ℕ} (hd : ad K L e ^ d = 0) (t : K)
    (ht : IsNilpotent (ad K L (t • e))) :
    LinearMap.toMatrixAlgEquiv b
        (expAd (t • e) ht.exists_pow_apply_eq_zero).toLinearEquiv.toLinearMap =
      expSeries (LinearMap.toMatrixAlgEquiv b (ad K L e)) d t := by
  -- the `ℚ`-module `L` is trivial unless `K` has characteristic zero
  have : HasUniqueDiv L := .of_module_rat L
  rcases subsingleton_or_nontrivial L with _ | _
  · -- `L` is trivial, so `ι` is empty
    have : IsEmpty ι := (linearIndependent_subsingleton_iff b).mp b.linearIndependent
    exact Subsingleton.elim _ _
  have := CharZero.of_hasUniqueDiv K L
  have hlin : (expAd (t • e) ht.exists_pow_apply_eq_zero).toLinearEquiv.toLinearMap =
      ∑ k ∈ Finset.range d, ((k.factorial : K)⁻¹) • (t • ad K L e) ^ k := by
    ext y
    have hy : (ad K L (t • e) ^ d) y = 0 := by
      rw [map_smul, smul_pow, hd, smul_zero, LinearMap.zero_apply]
    simp only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv, LinearMap.sum_apply,
      expAd_apply_eq_sum ht.exists_pow_apply_eq_zero hy]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hq := ratCast_smul_eq ℚ K ((k.factorial : ℚ)⁻¹) (((t • ad K L e) ^ k) y)
    rw [Rat.cast_id] at hq
    rw [map_smul, hq, LinearMap.smul_apply, Rat.cast_inv, Rat.cast_natCast]
  rw [hlin, expSeries_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_pow, map_smul, smul_pow, smul_smul, mul_comm]
  simp [Algebra.algebraMap_self]

end Exponential

end Module.Basis
