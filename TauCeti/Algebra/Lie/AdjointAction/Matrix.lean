/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.LinearAlgebra.Matrix.Exponential.Truncated
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrices of nilpotent adjoint exponentials

`Module.Basis.toMatrixAlgEquiv_expAd` expresses the matrix of the inner automorphism
`exp(ad(t • e))` as `Matrix.expSeries` in the matrix of `ad e`. Any truncation degree
annihilating `ad e` suffices. This identifies adjoint exponentials with polynomial matrix
families in the scalar parameter, without assumptions on Cartan subalgebras or roots.

Over any commutative ring, the matrix of a nilpotent `ad y` is nilpotent
(`Module.Basis.isNilpotent_toMatrixAlgEquiv_ad`), and the matrix of the generator `exp (ad y)` of
the group `TauCeti.intLieAlgebra` of inner automorphisms is the exponential of that matrix
(`Module.Basis.mapEquiv_toMatrixAlgEquiv_ofLinearEquiv_expAd`).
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

/-- The matrix in the basis `b` of the generator `exp (ad y)` of `Int(L)` is the exponential of
the matrix of `ad y`. -/
theorem mapEquiv_toMatrixAlgEquiv_ofLinearEquiv_expAd [Algebra ℚ R] [LieAlgebra ℚ L] {y : L}
    (hy : IsNilpotent (ad R L y)) :
    Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv
        (LinearMap.GeneralLinearGroup.ofLinearEquiv
          (expAd y hy.exists_pow_apply_eq_zero).toLinearEquiv) =
      nilpotentExpUnit (b.isNilpotent_toMatrixAlgEquiv_ad hy) := by
  refine Units.ext ?_
  rw [Units.coe_mapEquiv, coe_ofLinearEquiv_expAd _ hy, coe_nilpotentExpUnit]
  exact IsNilpotent.map_exp hy (LinearMap.toMatrixAlgEquiv b)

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
