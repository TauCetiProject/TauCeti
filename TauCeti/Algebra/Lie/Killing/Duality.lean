/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.LinearAlgebra.Coevaluation
public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.Killing.DualBasis

/-!
# The Killing duality `L ≃ L*` and the Killing Casimir tensor

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form `κ` is
nondegenerate. The Killing form is invariant, `κ ⁅x, y⁆ z = -κ y ⁅x, z⁆`, so `x ↦ κ x` is an
equivalence of Lie modules from the adjoint module `L` to the coadjoint module `L*`. This file
records that equivalence, the case of `LinearMap.BilinForm.lieModuleEquivDual` for the Killing
form, with its evaluation lemmas, and constructs the canonical Killing Casimir tensor
`∑ᵢ xᵢ ⊗ yᵢ ∈ L ⊗[K] L` by applying `killingDuality.symm` to the second factor of
`coevaluation K L 1`.

## Main definitions

* `TauCeti.killingDuality`: the Killing form as a Lie module equivalence `L ≃ L*`.
* `TauCeti.killingCasimirTensor`: the canonical Killing Casimir tensor `∑ᵢ xᵢ ⊗ yᵢ ∈ L ⊗[K] L`.

## Main results

* `TauCeti.killingDuality_apply`: the Killing duality sends `x` to `y ↦ κ(x, y)`.
* `TauCeti.killingForm_killingDuality_symm_apply`: its inverse sends `f` to the `x` with
  `κ(x, -) = f`.
* `TauCeti.toLinearMap_killingDuality`: its underlying linear map is the Killing form.
* `TauCeti.killingDuality_symm_coord`: `killingDuality.symm` sends `b.coord i` to
  `killingDualBasis b i`.
* `TauCeti.killingCasimirTensor_def`: `killingCasimirTensor K L` is the image of
  `coevaluation K L 1` under `killingDuality.symm` on the second factor.
* `TauCeti.killingCasimirTensor_eq_sum`: `killingCasimirTensor K L = ∑ᵢ bᵢ ⊗ b'ᵢ` in any finite
  basis `b` and its Killing-dual basis `b'`.
* `TauCeti.lie_killingCasimirTensor_eq_zero`: `killingCasimirTensor K L` is invariant under the
  diagonal adjoint action of `L`.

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

/-- **The Killing Casimir tensor** `∑ᵢ xᵢ ⊗ yᵢ ∈ L ⊗[K] L`, obtained by applying the inverse of
`TauCeti.killingDuality` to the second factor of `coevaluation K L 1`. -/
noncomputable def killingCasimirTensor : L ⊗[K] L :=
  ((killingDuality K L).symm : Dual K L →ₗ[K] L).lTensor L (_root_.coevaluation K L 1)

/-- The Killing Casimir tensor is obtained by applying the inverse of `TauCeti.killingDuality` to
the second factor of `coevaluation K L 1`. -/
theorem killingCasimirTensor_def :
    killingCasimirTensor K L =
      ((killingDuality K L).symm : Dual K L →ₗ[K] L).lTensor L (_root_.coevaluation K L 1) := by
  rw [killingCasimirTensor]

variable {K L} in
/-- **The Killing Casimir tensor expands as `∑ᵢ bᵢ ⊗ b'ᵢ` in every finite basis `b`** and its
Killing-dual basis `b'`. -/
theorem killingCasimirTensor_eq_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι K L) :
    killingCasimirTensor K L = ∑ i, b i ⊗ₜ[K] killingDualBasis b i := by
  classical
  rw [killingCasimirTensor, _root_.coevaluation_apply_one, map_sum]
  simp only [LinearMap.lTensor_tmul]
  trans ∑ i, (Basis.ofVectorSpace K L) i ⊗ₜ[K] killingDualBasis (Basis.ofVectorSpace K L) i
  · exact Finset.sum_congr rfl fun i _ ↦
      congrArg (_ ⊗ₜ[K] ·) (killingDuality_symm_coord (Basis.ofVectorSpace K L) i)
  · exact (TensorProduct.mk K L L).sum_apply_dualBasis_eq
      (IsKilling.killingForm_nondegenerate K L) (Basis.ofVectorSpace K L) b

/-- **The Killing Casimir tensor is invariant under the diagonal adjoint action.** -/
@[simp]
theorem lie_killingCasimirTensor_eq_zero (z : L) : ⁅z, killingCasimirTensor K L⁆ = 0 := by
  rw [killingCasimirTensor_eq_sum (Module.finBasis K L), lie_sum]
  simp_rw [TensorProduct.LieModule.lie_tmul_right, Finset.sum_add_distrib]
  exact sum_apply_lie_killingDualBasis_add_eq_zero (TensorProduct.mk K L L)
    (Module.finBasis K L) z

end TauCeti
