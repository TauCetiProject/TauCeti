/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Restriction of a function to a translate of a subgroup

Let `N` and `L` be affine monoid schemes over `R` with coordinate rings `D` and `C`, let
`f : C → D` be the restriction of functions along a homomorphism `N → L`, and let `g` be an
`R`-point of `L`. This file defines the restrictions of a function `x` on `L` along the two maps
`n ↦ n * g` and `n ↦ g * n` from `N` to `L`. The ring `C` is not assumed to be commutative.

For `N = L` and `f` the identity these are the translations of functions on `L`, which are treated
for affine groups in `TauCeti.Algebra.AlgebraicGroup.Hopf.Translation` and
`TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation`.

## Main definitions

* `BialgHom.restrictMulRight` and `BialgHom.restrictMulLeft`: the functions `n ↦ x (n * g)` and
  `n ↦ x (g * n)` on `N`.

## Main results

* `BialgHom.restrictMulRight_baseChange` and `BialgHom.restrictMulLeft_baseChange`: compatibility
  with base change.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.7 (regular representations).
-/

public section

open Coalgebra TensorProduct WithConv

namespace BialgHom

section Definitions

variable {R C D : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [CommSemiring D]
  [Bialgebra R D] (f : C →ₐc[R] D) (g : WithConv (C →ₐ[R] R))

/-- The function `n ↦ x (n * g)` on `N`, for a function `x` on `L` and a point `g` of `L`. Here
`f : C → D` is the restriction of functions along a homomorphism `N → L`. -/
noncomputable def restrictMulRight : C →ₐ[R] D :=
  (toConv (f : C →ₐ[R] D) * AlgHom.mapValue (Algebra.ofId R D) g).ofConv

/-- The function `n ↦ x (g * n)` on `N`, for a function `x` on `L` and a point `g` of `L`. Here
`f : C → D` is the restriction of functions along a homomorphism `N → L`. -/
noncomputable def restrictMulLeft : C →ₐ[R] D :=
  (AlgHom.mapValue (Algebra.ofId R D) g * toConv (f : C →ₐ[R] D)).ofConv

/-- As a `D`-valued point of `L`, `restrictMulRight f g` is the product of the point given by
`N → L` and the constant point `g`. -/
theorem toConv_restrictMulRight :
    toConv (restrictMulRight f g) =
      toConv (f : C →ₐ[R] D) * AlgHom.mapValue (Algebra.ofId R D) g := by
  rw [restrictMulRight, toConv_ofConv]

/-- As a `D`-valued point of `L`, `restrictMulLeft f g` is the product of the constant point `g` and
the point given by `N → L`. -/
theorem toConv_restrictMulLeft :
    toConv (restrictMulLeft f g) =
      AlgHom.mapValue (Algebra.ofId R D) g * toConv (f : C →ₐ[R] D) := by
  rw [restrictMulLeft, toConv_ofConv]

/-- `n ↦ x (n * g)` is the restriction to `N` of the contraction of `comul x` with `g` on the right.
-/
theorem toLinearMap_restrictMulRight :
    (restrictMulRight f g).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ LinearMap.tensorComponent g.ofConv.toLinearMap ∘ₗ comul := by
  have h : (Algebra.TensorProduct.lift (f : C →ₐ[R] D) ((Algebra.ofId R D).comp g.ofConv)
      fun _ _ ↦ .all _ _).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ LinearMap.tensorComponent g.ofConv.toLinearMap := by
    ext a b
    simp [Algebra.ofId_apply, Algebra.smul_def, mul_comm, AlgHomClass.commutes]
  ext x
  rw [restrictMulRight, AlgHom.mapValue_apply]
  exact (AlgHom.convMul_apply _ _ x).trans (LinearMap.congr_fun h (comul x))

/-- `n ↦ x (g * n)` is the restriction to `N` of the contraction of `comul x` with `g` on the left.
-/
theorem toLinearMap_restrictMulLeft :
    (restrictMulLeft f g).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ
        g.ofConv.toLinearMap.rTensor C ∘ₗ comul := by
  have h : (Algebra.TensorProduct.lift ((Algebra.ofId R D).comp g.ofConv) (f : C →ₐ[R] D)
      fun _ _ ↦ .all _ _).toLinearMap =
      (f : C →ₐ[R] D).toLinearMap ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ
        g.ofConv.toLinearMap.rTensor C := by
    ext a b
    simp [Algebra.ofId_apply, Algebra.smul_def, AlgHomClass.commutes]
  ext x
  rw [restrictMulLeft, AlgHom.mapValue_apply]
  exact (AlgHom.convMul_apply _ _ x).trans (LinearMap.congr_fun h (comul x))

/-- Translation by the identity does nothing. -/
@[simp]
theorem restrictMulRight_one : restrictMulRight f 1 = (f : C →ₐ[R] D) := by
  rw [restrictMulRight, map_one, mul_one, ofConv_toConv]

/-- Translation by the identity does nothing. -/
@[simp]
theorem restrictMulLeft_one : restrictMulLeft f 1 = (f : C →ₐ[R] D) := by
  rw [restrictMulLeft, map_one, one_mul, ofConv_toConv]

/-- The value of `n ↦ x (n * g)` at the identity is `x g`. -/
@[simp]
theorem counit_restrictMulRight (x : C) :
    counit (R := R) (restrictMulRight f g x) = g.ofConv x := by
  have h : (Bialgebra.counitAlgHom R D).comp (restrictMulRight f g) = g.ofConv := by
    rw [restrictMulRight, AlgHom.comp_convMul_distrib, AlgHom.mapValue_apply, ofConv_toConv,
      ofConv_toConv, ← AlgHom.comp_assoc, Algebra.comp_ofId, Algebra.ofId_self, AlgHom.id_comp,
      counitAlgHom_comp, TauCeti.Bialgebra.toConv_counitAlgHom, toConv_ofConv, one_mul]
  exact DFunLike.congr_fun h x

/-- The value of `n ↦ x (g * n)` at the identity is `x g`. -/
@[simp]
theorem counit_restrictMulLeft (x : C) :
    counit (R := R) (restrictMulLeft f g x) = g.ofConv x := by
  have h : (Bialgebra.counitAlgHom R D).comp (restrictMulLeft f g) = g.ofConv := by
    rw [restrictMulLeft, AlgHom.comp_convMul_distrib, AlgHom.mapValue_apply, ofConv_toConv,
      ofConv_toConv, ← AlgHom.comp_assoc, Algebra.comp_ofId, Algebra.ofId_self, AlgHom.id_comp,
      counitAlgHom_comp, TauCeti.Bialgebra.toConv_counitAlgHom, toConv_ofConv, mul_one]
  exact DFunLike.congr_fun h x

end Definitions

section BaseChange

variable {R C D A D' : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [CommSemiring D]
  [Bialgebra R D] {f : C →ₐc[R] D} [CommSemiring A] [Algebra R A] [CommSemiring D']
  [Bialgebra A D']

/-- Right translation by a point commutes with base change. -/
theorem restrictMulRight_baseChange (e : A ⊗[R] D ≃ₐc[A] D') (g : WithConv (C →ₐ[R] R)) (a : A)
    (x : C) :
    restrictMulRight (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
        (TauCeti.AlgHom.pointsBaseChange A g) (a ⊗ₜ x) =
      e (a ⊗ₜ restrictMulRight f g x) := by
  rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply, toLinearMap_restrictMulRight,
    toLinearMap_restrictMulRight]
  simp only [LinearMap.comp_apply, TensorProduct.comul_tmul]
  induction comul (R := R) x with
  | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | tmul y z => simp [mul_comm a, ← Algebra.smul_def, TensorProduct.smul_tmul']

/-- Left translation by a point commutes with base change. -/
theorem restrictMulLeft_baseChange (e : A ⊗[R] D ≃ₐc[A] D') (g : WithConv (C →ₐ[R] R)) (a : A)
    (x : C) :
    restrictMulLeft (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
        (TauCeti.AlgHom.pointsBaseChange A g) (a ⊗ₜ x) =
      e (a ⊗ₜ restrictMulLeft f g x) := by
  rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply, toLinearMap_restrictMulLeft,
    toLinearMap_restrictMulLeft]
  simp only [LinearMap.comp_apply, TensorProduct.comul_tmul]
  induction comul (R := R) x with
  | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | tmul y z => simp

end BaseChange

end BialgHom
