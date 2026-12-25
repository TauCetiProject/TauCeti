/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.Killing.DualBasis
public import TauCeti.LinearAlgebra.PerfectPairing.Casimir

/-!
# The Killing duality `L ≃ L*` and invariance of the Killing Casimir tensor

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form `κ` is
nondegenerate. The Killing form is invariant, `κ ⁅x, y⁆ z = -κ y ⁅x, z⁆`, so `x ↦ κ x` is an
equivalence of Lie modules from the adjoint module `L` to the coadjoint module `L*`. This file
records that equivalence, the case of `LinearMap.BilinForm.lieModuleEquivDual` for the Killing
form, with its evaluation lemmas, equips `killingForm K L` with its `LinearMap.IsPerfPair`
instance (`TauCeti.killingForm_isPerfPair`), and proves that the canonical perfect-pairing Casimir
`(killingForm K L).casimir` (`LinearMap.casimir`) is invariant under the diagonal adjoint action of
`L`.

## Main definitions

* `TauCeti.killingDuality`: the Killing form as a Lie module equivalence `L ≃ L*`.

## Main results

* `TauCeti.killingDuality_apply`: the Killing duality sends `x` to `y ↦ κ(x, y)`.
* `TauCeti.killingForm_killingDuality_symm_apply`: its inverse sends `f` to the `x` with
  `κ(x, -) = f`.
* `TauCeti.toLinearMap_killingDuality`: its underlying linear map is the Killing form.
* `TauCeti.killingForm_isPerfPair`: `killingForm K L` is a perfect pairing.
* `TauCeti.killingDuality_symm_coord`: `killingDuality.symm` sends `b.coord i` to
  `killingDualBasis b i`.
* `TauCeti.casimir_killingForm_eq_sum`: `(killingForm K L).casimir` expands as
  `∑ i, b i ⊗ₜ[K] killingDualBasis b i` in any finite basis `b`.
* `TauCeti.lie_casimir_killingForm_eq_zero`: `(killingForm K L).casimir` is invariant under the
  diagonal adjoint action of `L`.
* `TauCeti.toModuleHom_casimir_killingForm_eq_zero`: the bracket of `(killingForm K L).casimir` is
  zero.
* `TauCeti.lift_casimir_killingForm_eq_sum`, `TauCeti.lift_smul_casimir_killingForm`,
  `TauCeti.lift_killingForm_casimir_eq_finrank`: the contraction of `(killingForm K L).casimir` with
  a bilinear form in a basis, with a scalar multiple of a form, and with the Killing form, where it
  is `dim L`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §5.1 for the
  Killing form and §23.1 for its use to identify `L` with `L*`.
-/

public section

namespace TauCeti

open LieAlgebra Module TensorProduct

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L]

/-- The **Killing duality** of a Lie algebra with nondegenerate Killing form `κ`: the equivalence
`x ↦ κ x` of the adjoint module `L` with the coadjoint module `L*`. -/
noncomputable def killingDuality : L ≃ₗ⁅K,L⁆ Dual K L :=
  (killingForm K L).lieModuleEquivDual (IsKilling.killingForm_nondegenerate K L)
    (LieModule.traceForm_lieInvariant K L L)

/-- The Killing duality sends `x` to the linear form `y ↦ κ(x, y)`. -/
@[simp]
theorem killingDuality_apply (x y : L) : killingDuality K L x y = killingForm K L x y :=
  LinearMap.BilinForm.lieModuleEquivDual_apply _ _ _ x y

/-- The inverse of the Killing duality sends a linear form `f` to the element `x` with
`κ(x, y) = f y` for all `y`. -/
@[simp]
theorem killingForm_killingDuality_symm_apply (f : Dual K L) (y : L) :
    killingForm K L ((killingDuality K L).symm f) y = f y :=
  LinearMap.BilinForm.apply_lieModuleEquivDual_symm_apply _ _ _ f y

/-- The linear map underlying the Killing duality is the Killing form, read as a linear map
`L → L*`. -/
theorem toLinearMap_killingDuality :
    ((killingDuality K L : L ≃ₗ[K] Dual K L) : L →ₗ[K] Dual K L) = killingForm K L :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ killingDuality_apply K L x y

/-- The nondegenerate Killing form of a finite-dimensional Lie algebra is a perfect pairing. -/
instance killingForm_isPerfPair : (killingForm K L).IsPerfPair := by
  rw [← toLinearMap_killingDuality K L]
  exact LinearMap.IsPerfPair.of_bijective _ (killingDuality K L : L ≃ₗ[K] Dual K L).bijective

variable {K L} in
/-- The inverse of the Killing duality sends the `i`-th coordinate functional of a basis `b` to
the `i`-th element of the Killing-dual basis of `b`. -/
@[simp]
theorem killingDuality_symm_coord {ι : Type*} [DecidableEq ι] [Finite ι]
    (b : Module.Basis ι K L) (i : ι) :
    (killingDuality K L).symm (b.coord i) = killingDualBasis b i := by
  refine sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate K L).1 _ fun y ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, killingForm_killingDuality_symm_apply, Basis.coord_apply]
  rw [LinearMap.BilinForm.repr_apply_eq_apply_dualBasis (IsKilling.killingForm_nondegenerate K L),
    sub_self]

variable {K L} in
/-- **The Killing Casimir tensor in any basis.** For every finite basis `b` of `L`,
`(killingForm K L).casimir` equals `∑ i, b i ⊗ₜ[K] killingDualBasis b i`. -/
theorem casimir_killingForm_eq_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι K L) :
    (killingForm K L).casimir = ∑ i, b i ⊗ₜ[K] killingDualBasis b i := by
  have hdb : ⇑((killingForm K L).leftDualBasis b) = killingDualBasis b :=
    (((killingForm K L).eq_leftDualBasis_iff b).2
      (LinearMap.BilinForm.apply_dualBasis_left
        (IsKilling.killingForm_nondegenerate K L) b)).symm
  rw [LinearMap.casimir_eq_sum_tmul_leftDualBasis (killingForm K L) b]
  simp only [hdb]

variable {K L} in
/-- **The contraction of the Killing Casimir tensor with a bilinear form in any basis.** For every
finite basis `b` of `L`, contracting `(killingForm K L).casimir` with a bilinear form `B` gives
`∑ i, B (b i) (killingDualBasis b i)`. -/
theorem lift_casimir_killingForm_eq_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι K L) (B : LinearMap.BilinForm K L) :
    TensorProduct.lift B (killingForm K L).casimir = ∑ i, B (b i) (killingDualBasis b i) := by
  simp only [casimir_killingForm_eq_sum b, map_sum, TensorProduct.lift.tmul]

variable {K L} in
/-- The contraction of the Killing Casimir tensor with a bilinear form `B` is linear in `B`: a
scalar multiple `r • B` contributes the factor `r`. -/
theorem lift_smul_casimir_killingForm (r : K) (B : LinearMap.BilinForm K L) :
    TensorProduct.lift (r • B) (killingForm K L).casimir =
      r * TensorProduct.lift B (killingForm K L).casimir := by
  simp only [lift_casimir_killingForm_eq_sum (Module.finBasis K L), LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]

/-- **The Killing Casimir tensor `(killingForm K L).casimir` is invariant under the diagonal
adjoint action.** -/
@[simp]
theorem lie_casimir_killingForm_eq_zero (z : L) : ⁅z, (killingForm K L).casimir⁆ = 0 := by
  set b := Module.finBasis K L
  rw [casimir_killingForm_eq_sum b, lie_sum]
  simp_rw [TensorProduct.LieModule.lie_tmul_right, Finset.sum_add_distrib]
  exact sum_apply_lie_killingDualBasis_add_eq_zero (TensorProduct.mk K L L) b z

/-- The bracket `L ⊗ L → L` sends the Killing Casimir tensor to zero. -/
@[simp]
theorem toModuleHom_casimir_killingForm_eq_zero :
    LieModule.toModuleHom K L L (killingForm K L).casimir = 0 := by
  rw [casimir_killingForm_eq_sum (Module.finBasis K L), map_sum]
  simp only [LieModule.toModuleHom_apply, sum_lie_killingDualBasis_eq_zero]

/-- Contracting the Killing Casimir tensor with the Killing form gives the dimension of `L`. -/
@[simp]
theorem lift_killingForm_casimir_eq_finrank :
    TensorProduct.lift (killingForm K L) (killingForm K L).casimir = Module.finrank K L := by
  rw [LinearMap.lift_casimir_eq_sum _ (Module.finBasis K L) 1 fun _ _ ↦ by
    rw [Pi.one_apply, one_mul, LieModule.traceForm_comm]]
  simp

end TauCeti
