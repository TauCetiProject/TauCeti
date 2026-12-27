/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Translation

/-!
# Restriction of a function to a translate of a subgroup

Let `N → L` be a homomorphism from an affine monoid scheme to an affine group scheme over `R`, with
coordinate rings `D` and `C`, let `f : C → D` be the restriction of functions, and let `g` be an
`R`-point of `L`. This file defines the restrictions of a function `x` on `L` along the two maps
`n ↦ n * g` and `n ↦ g * n` from `N` to `L`. They are the compositions of `f` with the translations
`TauCeti.HopfAlgebra.rightTranslationAlgHom` and `TauCeti.HopfAlgebra.leftTranslationAlgEquiv`.

## Main definitions

* `BialgHom.restrictMulRight` and `BialgHom.restrictMulLeft`: the functions `n ↦ x (n * g)` and
  `n ↦ x (g * n)` on `N`.

## Main results

* `BialgHom.toConv_comp_restrictMulRight` and `BialgHom.toConv_comp_restrictMulLeft`: a point `n` of
  `N`, composed with `restrictMulRight` or `restrictMulLeft`, is the point `n * g` or `g * n` of
  `L`.
* `BialgHom.comulAlgHom_comp_restrictMulRight` and `BialgHom.comul_restrictMulRight`: restriction
  along `n ↦ n * g` commutes with left translations by `N`.
* `BialgHom.comulAlgHom_comp_restrictMulLeft` and `BialgHom.comul_restrictMulLeft`: restriction
  along `n ↦ g * n` commutes with right translations by `N`.
* `BialgHom.restrictMulRight_baseChange` and `BialgHom.restrictMulLeft_baseChange`: compatibility
  with base change.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.7 (regular representations).
-/

public section

open Coalgebra TensorProduct WithConv TauCeti.HopfAlgebra

namespace BialgHom

section Definitions

variable {R C D : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D] (f : C →ₐc[R] D) (g : WithConv (C →ₐ[R] R))

/-- The function `n ↦ x (n * g)` on `N`, for a function `x` on `L` and a point `g` of `L`. Here
`f : C → D` is the restriction of functions along a homomorphism `N → L`. -/
noncomputable def restrictMulRight : C →ₐ[R] D :=
  (f : C →ₐ[R] D).comp (rightTranslationAlgHom g)

/-- The function `n ↦ x (g * n)` on `N`, for a function `x` on `L` and a point `g` of `L`. Here
`f : C → D` is the restriction of functions along a homomorphism `N → L`. -/
noncomputable def restrictMulLeft : C →ₐ[R] D :=
  (f : C →ₐ[R] D).comp (leftTranslationAlgEquiv g).toAlgHom

/-- `n ↦ x (n * g)` is the restriction to `N` of the right translate of `x` by `g`. -/
theorem restrictMulRight_apply (x : C) :
    restrictMulRight f g x = f (rightTranslationAlgHom g x) :=
  (rfl)

/-- `n ↦ x (g * n)` is the restriction to `N` of the left translate of `x` by `g`. -/
theorem restrictMulLeft_apply (x : C) :
    restrictMulLeft f g x = f (leftTranslationAlgEquiv g x) :=
  (rfl)

/-- As a `D`-valued point of `L`, `restrictMulRight f g` is the product of the point given by
`N → L` and the constant point `g`. -/
theorem toConv_restrictMulRight :
    toConv (restrictMulRight f g) =
      toConv (f : C →ₐ[R] D) * AlgHom.mapValue (Algebra.ofId R D) g :=
  TauCeti.HopfAlgebra.comp_rightTranslationAlgHom (toConv (f : C →ₐ[R] D)) g

/-- As a `D`-valued point of `L`, `restrictMulLeft f g` is the product of the constant point `g` and
the point given by `N → L`. -/
theorem toConv_restrictMulLeft :
    toConv (restrictMulLeft f g) =
      AlgHom.mapValue (Algebra.ofId R D) g * toConv (f : C →ₐ[R] D) :=
  toConv_comp_leftTranslationAlgEquiv g (toConv (f : C →ₐ[R] D))

/-- Translation by the identity does nothing. -/
@[simp]
theorem restrictMulRight_one : restrictMulRight f 1 = (f : C →ₐ[R] D) := by
  ext x
  simp [restrictMulRight_apply]

/-- Translation by the identity does nothing. -/
@[simp]
theorem restrictMulLeft_one : restrictMulLeft f 1 = (f : C →ₐ[R] D) := by
  ext x
  simp [restrictMulLeft_apply]

/-- The identity `n * (g * h) = (n * g) * h`, applied to a function `x` on `L`. -/
theorem restrictMulRight_mul_apply (h : WithConv (C →ₐ[R] R)) (x : C) :
    restrictMulRight f (g * h) x = restrictMulRight f g (rightTranslationAlgHom h x) := by
  rw [restrictMulRight_apply, restrictMulRight_apply, map_mul, AlgHom.mul_apply]

/-- The identity `(g * h) * n = g * (h * n)`, applied to a function `x` on `L`. -/
theorem restrictMulLeft_mul_apply (h : WithConv (C →ₐ[R] R)) (x : C) :
    restrictMulLeft f (g * h) x = restrictMulLeft f h (leftTranslationAlgEquiv g x) := by
  rw [restrictMulLeft_apply, restrictMulLeft_apply, leftTranslationAlgEquiv_mul, AlgEquiv.mul_apply]

/-- The value of `n ↦ x (n * g)` at the identity is `x g`. -/
@[simp]
theorem counit_restrictMulRight (x : C) :
    counit (R := R) (restrictMulRight f g x) = g.ofConv x := by
  rw [restrictMulRight_apply, CoalgHomClass.counit_comp_apply]
  exact DFunLike.congr_fun (counitAlgHom_comp_rightTranslationAlgHom g) x

/-- The value of `n ↦ x (g * n)` at the identity is `x g`. -/
@[simp]
theorem counit_restrictMulLeft (x : C) :
    counit (R := R) (restrictMulLeft f g x) = g.ofConv x := by
  -- The counit is the unit of the group of points, so this is the identity `g * 1 = g`.
  have h := toConv_comp_leftTranslationAlgEquiv g (1 : WithConv (C →ₐ[R] R))
  simpa [restrictMulLeft_apply] using congr(($h).ofConv x)

/-- An `A`-valued point `n` of `N`, composed with restriction along `n ↦ n * g`, is the point
`n * g` of `L`. -/
theorem toConv_comp_restrictMulRight {A : Type*} [CommSemiring A] [Algebra R A] (n : D →ₐ[R] A) :
    toConv (n.comp (restrictMulRight f g)) =
      f.mapDomain (toConv n) * AlgHom.mapValue (Algebra.ofId R A) g := by
  rw [← TauCeti.HopfAlgebra.comp_rightTranslationAlgHom, BialgHom.mapDomain_apply,
    ofConv_toConv, ofConv_toConv, AlgHom.comp_assoc, restrictMulRight]

/-- Restriction along `n ↦ n * g` commutes with left translations by `N`:
`(n * n') * g = n * (n' * g)`. -/
theorem comulAlgHom_comp_restrictMulRight :
    (Bialgebra.comulAlgHom R D).comp (restrictMulRight f g) =
      (Algebra.TensorProduct.map (f : C →ₐ[R] D) (restrictMulRight f g)).comp
        (Bialgebra.comulAlgHom R C) := by
  rw [restrictMulRight, ← AlgHom.comp_assoc, ← BialgHom.map_comp_comulAlgHom, AlgHom.comp_assoc,
    ← map_id_rightTranslationAlgHom_comp_comulAlgHom, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- The elementwise form of `BialgHom.comulAlgHom_comp_restrictMulRight`, with the restrictions of
the two factors written as linear maps. -/
theorem comul_restrictMulRight (x : C) :
    comul (R := R) (restrictMulRight f g x) =
      (restrictMulRight f g).toLinearMap.lTensor D
        ((f : C →ₐ[R] D).toLinearMap.rTensor C (comul (R := R) x)) := by
  have h := LinearMap.congr_fun (congrArg AlgHom.toLinearMap
    (comulAlgHom_comp_restrictMulRight f g)) x
  simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply] using h

/-- An `A`-valued point `n` of `N`, composed with restriction along `n ↦ g * n`, is the point
`g * n` of `L`. -/
theorem toConv_comp_restrictMulLeft {A : Type*} [CommSemiring A] [Algebra R A] (n : D →ₐ[R] A) :
    toConv (n.comp (restrictMulLeft f g)) =
      AlgHom.mapValue (Algebra.ofId R A) g * f.mapDomain (toConv n) := by
  rw [← toConv_comp_leftTranslationAlgEquiv, BialgHom.mapDomain_apply,
    ofConv_toConv, ofConv_toConv, AlgHom.comp_assoc, restrictMulLeft]

/-- Restriction along `n ↦ g * n` commutes with right translations by `N`:
`g * (n * n') = (g * n) * n'`. -/
theorem comulAlgHom_comp_restrictMulLeft :
    (Bialgebra.comulAlgHom R D).comp (restrictMulLeft f g) =
      (Algebra.TensorProduct.map (restrictMulLeft f g) (f : C →ₐ[R] D)).comp
        (Bialgebra.comulAlgHom R C) := by
  rw [restrictMulLeft, ← AlgHom.comp_assoc, ← BialgHom.map_comp_comulAlgHom, AlgHom.comp_assoc,
    ← map_leftTranslationAlgEquiv_id_comp_comulAlgHom, ← AlgHom.comp_assoc,
    ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- The elementwise form of `BialgHom.comulAlgHom_comp_restrictMulLeft`, with the restrictions of
the two factors written as linear maps. -/
theorem comul_restrictMulLeft (x : C) :
    comul (R := R) (restrictMulLeft f g x) =
      (restrictMulLeft f g).toLinearMap.rTensor D
        ((f : C →ₐ[R] D).toLinearMap.lTensor C (comul (R := R) x)) := by
  have h := LinearMap.congr_fun (congrArg AlgHom.toLinearMap
    (comulAlgHom_comp_restrictMulLeft f g)) x
  simpa only [AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply] using h

section Comp

variable {C' : Type*} [CommSemiring C'] [HopfAlgebra R C'] (e : C' →ₐc[R] C)

/-- For the homomorphism `L → L'` given by `e`, the function `n ↦ x (n * g)` of a function `x` on
`L'` and of the image of the point `g` is that of the pullback of `x` to `L`. -/
-- Not `simp`, like the next lemma: `simp` first unfolds `mapDomain e g` on the left side.
theorem restrictMulRight_comp (x : C') :
    restrictMulRight (f.comp e) (mapDomain e g) x = restrictMulRight f g (e x) :=
  congrArg f (e.semiconj_rightTranslationAlgHom_mapDomain g x)

/-- For the homomorphism `L → L'` given by `e`, the function `n ↦ x (g * n)` of a function `x` on
`L'` and of the image of the point `g` is that of the pullback of `x` to `L`. -/
theorem restrictMulLeft_comp (x : C') :
    restrictMulLeft (f.comp e) (mapDomain e g) x = restrictMulLeft f g (e x) :=
  congrArg f (DFunLike.congr_fun (e.comp_leftTranslationAlgEquiv g) x)

end Comp

end Definitions

section BaseChange

variable {R C D A D' : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D] {f : C →ₐc[R] D} [CommSemiring A] [Algebra R A] [CommSemiring D']
  [Bialgebra A D']

/-- Right translation by a point commutes with base change. -/
theorem restrictMulRight_baseChange (e : A ⊗[R] D ≃ₐc[A] D') (g : WithConv (C →ₐ[R] R)) (a : A)
    (x : C) :
    restrictMulRight (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
        (TauCeti.AlgHom.pointsBaseChange A g) (a ⊗ₜ x) =
      e (a ⊗ₜ restrictMulRight f g x) := by
  rw [restrictMulRight_apply, restrictMulRight_apply, rightTranslationAlgHom_pointsBaseChange_tmul]
  simp

/-- Left translation by a point commutes with base change. -/
theorem restrictMulLeft_baseChange (e : A ⊗[R] D ≃ₐc[A] D') (g : WithConv (C →ₐ[R] R)) (a : A)
    (x : C) :
    restrictMulLeft (e.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id A A) f))
        (TauCeti.AlgHom.pointsBaseChange A g) (a ⊗ₜ x) =
      e (a ⊗ₜ restrictMulLeft f g x) := by
  rw [restrictMulLeft_apply, restrictMulLeft_apply, leftTranslationAlgEquiv_pointsBaseChange_tmul]
  simp

end BaseChange

end BialgHom
