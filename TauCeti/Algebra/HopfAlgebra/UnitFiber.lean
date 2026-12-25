/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Coalgebra.Convolution

import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.LeftTranslation
import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange

/-!
# Unit fibers of translated morphisms to an affine group

Let `G = Spec H` be an affine group over a commutative ring `R`, let `X = Spec B` be an affine
scheme over `R`, and let `X → G` be a morphism, given by an algebra map `f : H → B`. This file
studies the translated morphism `X × G → G`, `(x, g) ↦ f(x) * g`. It is the automorphism
`(x, g) ↦ (x, f(x) * g)` of `X × G`, followed by the second projection. So the translated morphism
is flat if `X` is flat over `R`. Its fiber over the unit is `X`, embedded by `x ↦ (x, f(x)⁻¹)`.

On coordinate rings the order is reversed: the algebra map of the translated morphism is the second
inclusion `H → B ⊗ H`, followed by the automorphism `AlgHom.translationAlgEquiv f` of `B ⊗ H`. This
automorphism is the left translation of the base-changed Hopf algebra `B ⊗ H` by the `B`-point `f`.

For the identity morphism of `G`, the translated morphism is the multiplication `G × G → G`. Its
unit fiber is the set of the pairs `(g, g⁻¹)`. If `G` is flat over `R`, then the multiplication is
flat, and its derived fiber over the unit is the ordinary fiber.

## Main definitions and results

* `AlgHom.translationAlgEquiv`: the automorphism of `B ⊗ H` that carries the second inclusion to
  `AlgHom.translatedAlgHom f`, the algebra map of the translated morphism.
* `AlgHom.flat_translatedAlgHom`: the translated morphism is flat if `X` is flat over `R`.
* `AlgHom.ker_unitFiberAlgHom`: the equations of the unit fiber.
* `TauCeti.HopfAlgebra.pointsFunctor_map_translationAlgEquiv_universalPoint`: left translation
  by `g` sends the universal point `u` to `g * u`.
* `AlgHom.unitFiberEquiv`: the unit fiber is `X`.
* `TauCeti.HopfAlgebra.flat_comulAlgHom`: the multiplication of a flat affine group is flat.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.5.13](https://arxiv.org/abs/2102.13459)
* Formal precursor: `TauCeti.HopfAlgebra.tensorShearMulRight` is the automorphism
  `(g, h) ↦ (g, g * h)` of `G × G`. `AlgHom.translationAlgEquiv` generalizes it from the
  universal `H`-valued point `AlgHom.id R H` of `G` to an arbitrary point `f`.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct WithConv

namespace AlgHom

/-! ### The translation automorphism -/

section Translation

variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommSemiring B]
  [Algebra R B]

/-- The algebra map of the automorphism `(x, g) ↦ (x, f(x) * g)` of `X × G`. It is the left
translation of the Hopf algebra `B ⊗ H` by the `B`-point `f`. -/
noncomputable def translationAlgEquiv (f : H →ₐ[R] B) : B ⊗[R] H ≃ₐ[B] B ⊗[R] H :=
  TauCeti.HopfAlgebra.leftTranslationAlgEquiv (R := B) (H := B ⊗[R] H)
    (TauCeti.AlgHom.baseChangePointsMulEquiv (K := B) (toConv f))

/-- The second inclusion, followed by the automorphism `translationAlgEquiv f`, is the algebra map
of the translated morphism. -/
@[simp]
theorem translationAlgEquiv_one_tmul (f : H →ₐ[R] B) (h : H) :
    f.translationAlgEquiv (1 ⊗ₜ[R] h) = f.translatedAlgHom h := by
  let e := TauCeti.AlgHom.baseChangePointsMulEquiv (k := R) (K := B) (A := H) (R := B ⊗[R] H)
  let p := TauCeti.AlgHom.baseChangePointsMulEquiv (K := B) (toConv f)
  have hp : e.symm (AlgHom.mapValue (Algebra.ofId B (B ⊗[R] H)) p) =
      toConv ((includeLeft : B →ₐ[R] B ⊗[R] H).comp f) := by
    ext a
    simp [e, p]
  have hid : e.symm (toConv (AlgHom.id B (B ⊗[R] H))) = toConv includeRight := by
    ext a
    simp [e]
  have key := congrArg e.symm
    (TauCeti.HopfAlgebra.toConv_leftTranslationAlgEquiv (R := B) (H := B ⊗[R] H) p)
  rw [map_mul, hp, hid, ← toConv_translatedAlgHom] at key
  simpa [e, p, translationAlgEquiv] using DFunLike.congr_fun (congrArg ofConv key) h

/-- The inverse of the translation by `f` is the translation by the inverse point `x ↦ f(x)⁻¹`. -/
theorem translationAlgEquiv_symm (f : H →ₐ[R] B) :
    f.translationAlgEquiv.symm = ((toConv f)⁻¹).ofConv.translationAlgEquiv := by
  rw [translationAlgEquiv, translationAlgEquiv, toConv_ofConv, map_inv,
    TauCeti.HopfAlgebra.leftTranslationAlgEquiv_inv, AlgEquiv.aut_inv]

/-- The inverse of the translation by `f` carries the second inclusion to the algebra map of
`(x, g) ↦ f(x)⁻¹ * g`. -/
@[simp]
theorem translationAlgEquiv_symm_one_tmul (f : H →ₐ[R] B) (h : H) :
    f.translationAlgEquiv.symm (1 ⊗ₜ[R] h) = ((toConv f)⁻¹).ofConv.translatedAlgHom h := by
  rw [translationAlgEquiv_symm, translationAlgEquiv_one_tmul]

end Translation

end AlgHom

namespace TauCeti.HopfAlgebra

universe u v w

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {A : CommAlgCat.{max v w} k}

/-- The left translation by an `A`-point `g` sends the universal point `u` over `A ⊗ H` to
`g * u`. -/
@[simp]
theorem pointsFunctor_map_translationAlgEquiv_universalPoint
    (g : (pointsFunctor (R := k) (H := H)).obj A) :
    (pointsFunctor (R := k) (H := H)).map
        (CommAlgCat.ofHom (g.ofConv.translationAlgEquiv.toAlgHom.restrictScalars k))
        (universalPoint H A) =
      (pointsFunctor (R := k) (H := H)).map
          (CommAlgCat.ofHom (includeLeft : A →ₐ[k] A ⊗[k] H)) g * universalPoint H A := by
  have hg : (pointsFunctor (R := k) (H := H)).map
        (CommAlgCat.ofHom (includeLeft : A →ₐ[k] A ⊗[k] H)) g =
      toConv ((includeLeft : A →ₐ[k] A ⊗[k] H).comp g.ofConv) := by
    refine (pointsFunctor_map_eq_mapValue _ g).trans ((AlgHom.mapValue_apply _ _).trans ?_)
    rw [CommAlgCat.hom_ofHom]
  have ht : (pointsFunctor (R := k) (H := H)).map
        (CommAlgCat.ofHom (g.ofConv.translationAlgEquiv.toAlgHom.restrictScalars k))
        (universalPoint H A) = toConv g.ofConv.translatedAlgHom := by
    refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
    refine (pointsFunctor_map_apply_apply _ _ h).trans ?_
    rw [ofConv_universalPoint_apply, CommAlgCat.hom_ofHom, AlgHom.restrictScalars_apply,
      AlgEquiv.toAlgHom_apply, AlgHom.translationAlgEquiv_one_tmul]
  rw [ht, hg, universalPoint_eq_toConv_includeRight]
  -- The group of points of the functor is by definition the convolution group
  -- `WithConv (H →ₐ[k] _)`, so the product on the right is the convolution product of
  -- `AlgHom.toConv_translatedAlgHom`.
  exact AlgHom.toConv_translatedAlgHom _

end TauCeti.HopfAlgebra

namespace AlgHom

/-! ### The embedding of the unit fiber -/

section UnitFiber

variable {R H B : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring B]
  [Algebra R B]

/-- The embedding `x ↦ (x, f(x)⁻¹)` of the unit fiber, as the algebra map `b ⊗ h ↦ b * f(S h)`. -/
noncomputable def unitFiberAlgHom (f : H →ₐ[R] B) : B ⊗[R] H →ₐ[B] B :=
  ((TauCeti.AlgHom.baseChangePointsMulEquiv (K := B) (toConv f))⁻¹).ofConv

@[simp]
theorem unitFiberAlgHom_tmul (f : H →ₐ[R] B) (b : B) (h : H) :
    f.unitFiberAlgHom (b ⊗ₜ[R] h) = b * f (HopfAlgebraStruct.antipode R h) :=
  TauCeti.AlgHom.baseChangePointsMulEquiv_inv_apply_tmul (toConv f) b h

/-- On the unit fiber, the translated morphism is the unit of `G`. -/
@[simp]
theorem unitFiberAlgHom_translatedAlgHom (f : H →ₐ[R] B) (h : H) :
    f.unitFiberAlgHom (f.translatedAlgHom h) = algebraMap R B (Coalgebra.counit h) := by
  have := DFunLike.congr_fun (congrArg ofConv (mul_inv_cancel (toConv f))) h
  rw [translatedAlgHom_apply, ← AlgHom.restrictScalars_apply R, ← AlgHom.comp_apply]
  refine Eq.trans ?_ (this.trans (AlgHom.convOne_apply h))
  rw [AlgHom.convMul_apply]
  congr 1
  ext <;> simp

end UnitFiber

/-! ### Flatness and the equations of the unit fiber -/

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]

/-- The algebra map of the translated morphism is the second inclusion, followed by the
automorphism `translationAlgEquiv f`. -/
private theorem translatedAlgHom_eq_comp (f : H →ₐ[R] B) : (f.translatedAlgHom : H →+* B ⊗[R] H) =
    (f.translationAlgEquiv : B ⊗[R] H →+* B ⊗[R] H).comp includeRightRingHom :=
  RingHom.ext fun h ↦ by simp

/-- **Translated morphisms are flat.** If `X` is flat over `R`, then `(x, g) ↦ f(x) * g` is a flat
morphism `X × G → G`. -/
theorem flat_translatedAlgHom [Module.Flat R B] (f : H →ₐ[R] B) :
    (f.translatedAlgHom : H →+* B ⊗[R] H).Flat := by
  rw [translatedAlgHom_eq_comp]
  refine RingHom.Flat.comp ?_ (RingHom.Flat.of_bijective f.translationAlgEquiv.bijective)
  have h : (includeRightRingHom : H →+* B ⊗[R] H) =
      (Algebra.TensorProduct.comm R H B : H ⊗[R] B →+* B ⊗[R] H).comp
        (algebraMap H (H ⊗[R] B)) := RingHom.ext fun x ↦ by simp
  rw [h]
  exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
    (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R H B).bijective)

/-- The embedding of the unit fiber, after the translation, is the counit of `B ⊗ H`. -/
private theorem unitFiberAlgHom_comp_translationAlgEquiv (f : H →ₐ[R] B) :
    f.unitFiberAlgHom.comp f.translationAlgEquiv.toAlgHom =
      Bialgebra.counitAlgHom B (B ⊗[R] H) := by
  apply Algebra.TensorProduct.ext_ring
  ext h
  simp

/-- **The equations of the unit fiber.** The ideal of the unit fiber of `(x, g) ↦ f(x) * g` is
generated by the image of the augmentation ideal of `H`. -/
theorem ker_unitFiberAlgHom (f : H →ₐ[R] B) : RingHom.ker (f.unitFiberAlgHom : B ⊗[R] H →+* B) =
    (RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)).map
      (f.translatedAlgHom : H →+* B ⊗[R] H) := by
  have hker : (RingHom.ker (f.unitFiberAlgHom : B ⊗[R] H →+* B)).comap
      (f.translationAlgEquiv : B ⊗[R] H →+* B ⊗[R] H) =
      (RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)).map includeRightRingHom := by
    refine Eq.trans ?_ (TauCeti.Bialgebra.augmentationIdeal_baseChange R B H)
    rw [RingHom.comap_ker, ← AlgEquiv.toAlgHom_toRingHom, ← AlgHom.comp_toRingHom,
      unitFiberAlgHom_comp_translationAlgEquiv]
  rw [translatedAlgHom_eq_comp, ← Ideal.map_map, ← hker]
  exact (Ideal.map_comap_of_surjective _ f.translationAlgEquiv.surjective _).symm

/-- **The unit fiber.** The fiber of `(x, g) ↦ f(x) * g` over the unit of `G` is `X`. -/
noncomputable def unitFiberEquiv (f : H →ₐ[R] B) :
    ((B ⊗[R] H) ⧸ (RingHom.ker (Bialgebra.counitAlgHom R H : H →+* R)).map
      (f.translatedAlgHom : H →+* B ⊗[R] H)) ≃ₐ[B] B :=
  (Ideal.quotientEquivAlgOfEq B f.ker_unitFiberAlgHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective f.unitFiberAlgHom.augmentation_surjective)

@[simp]
theorem unitFiberEquiv_mk (f : H →ₐ[R] B) (z : B ⊗[R] H) :
    f.unitFiberEquiv (Ideal.Quotient.mk _ z) = f.unitFiberAlgHom z := by
  simp [unitFiberEquiv]

end AlgHom

namespace TauCeti.HopfAlgebra

variable (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The multiplication `G × G → G` of a flat affine group is a flat morphism. -/
theorem flat_comulAlgHom [Module.Flat R H] :
    (Bialgebra.comulAlgHom R H : H →+* H ⊗[R] H).Flat := by
  rw [← AlgHom.translatedAlgHom_id]
  exact AlgHom.flat_translatedAlgHom _

end TauCeti.HopfAlgebra
