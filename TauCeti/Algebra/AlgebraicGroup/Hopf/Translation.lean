/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.HopfAlgebra.Augmentation
public import Mathlib.RingTheory.Ideal.Height

/-!
# Translations of an affine group

A `k`-point of an affine group acts on its coordinate algebra by translation. For a
commutative Hopf algebra `H` over `k`, a point `g : H →ₐ[k] k` defines the algebra endomorphism

```text
x ↦ ∑ x₍₁₎ g(x₍₂₎).
```

The regular-comodule action shows that this endomorphism is bijective, with inverse obtained from
the convolution inverse point. This file packages it as a monoid homomorphism into
the algebra automorphisms, and identifies its action on the prime spectrum.

## Main declarations

* `TauCeti.HopfAlgebra.rightTranslationAlgHom`: pullback by right translation by a point, as a
  monoid homomorphism from the convolution group of points to algebra endomorphisms.
* `TauCeti.HopfAlgebra.rightTranslationAlgEquiv`: right translation as a monoid homomorphism
  into the group of algebra automorphisms.
* `TauCeti.HopfAlgebra.comap_rightTranslationAlgEquiv_augmentationPoint`: the translated counit
  point is the given point.
* `TauCeti.HopfAlgebra.rightTranslationHomeomorph`: right translation on the prime spectrum.
* `TauCeti.HopfAlgebra.height_kernel_eq_height_augmentation`: translation preserves the height
  of the augmentation ideal.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 2.37.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 6.7.
-/

public section

open AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v

section CommRing

variable {k : Type u} [CommRing k]
variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- The convolution formula for pullback by right translation by a point. -/
private noncomputable def rightTranslationFun (g : WithConv (H →ₐ[k] k)) : H →ₐ[k] H :=
  (WithConv.toConv (AlgHom.id k H) *
    WithConv.toConv ((Algebra.ofId k H).comp g.ofConv)).ofConv

private theorem rightTranslationFun_apply (g : WithConv (H →ₐ[k] k)) (x : H) :
    rightTranslationFun g x =
      TensorProduct.rid k H
        (TensorProduct.map LinearMap.id g.ofConv.toLinearMap (Coalgebra.comul x)) := by
  rw [rightTranslationFun, AlgHom.convMul_apply]
  induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
  | add z w hz hw => simp [hz, hw]
  | tmul z w => simp [Algebra.smul_def, mul_comm]

/-- The linear equivalence underlying right translation. -/
private noncomputable def rightTranslationLinearEquiv (g : WithConv (H →ₐ[k] k)) :
    H ≃ₗ[k] H :=
  (TensorProduct.lid k H).symm.trans
    ((Comodule.pointsAction H g).trans (TensorProduct.lid k H))

private theorem rightTranslationLinearEquiv_apply (g : WithConv (H →ₐ[k] k)) (x : H) :
    rightTranslationLinearEquiv g x = rightTranslationFun g x := by
  rw [rightTranslationLinearEquiv]
  -- Composition of the three linear equivalences is intentionally reduced to application here;
  -- the public monoid homomorphisms below prevent consumers from relying on this representation.
  change TensorProduct.lid k H
      (Comodule.pointsAction H g ((TensorProduct.lid k H).symm x)) =
    rightTranslationFun g x
  rw [TensorProduct.lid_symm_apply]
  have haction : Comodule.pointsAction H g (1 ⊗ₜ[k] x) =
      Comodule.endOfPoint H g.ofConv (1 ⊗ₜ[k] x) :=
    DFunLike.congr_fun (Comodule.pointsAction_toLinearMap H g) (1 ⊗ₜ[k] x)
  rw [haction, Comodule.endOfPoint_tmul, Comodule.instSelf_coact, rightTranslationFun_apply]
  simp [LinearMap.lTensor_def]

private theorem rightTranslationLinearEquiv_one :
    rightTranslationLinearEquiv (1 : WithConv (H →ₐ[k] k)) = 1 := by
  ext x
  simp [rightTranslationLinearEquiv]

private theorem rightTranslationLinearEquiv_mul
    (g h : WithConv (H →ₐ[k] k)) :
    rightTranslationLinearEquiv (g * h) =
      rightTranslationLinearEquiv g * rightTranslationLinearEquiv h := by
  ext x
  simp [rightTranslationLinearEquiv]

/-- Pullback by right translation by a `k`-point of an affine group, on its coordinate algebra.
Translation by a convolution product is the composite of the two translations, so this is a
monoid homomorphism from the convolution group of points. -/
noncomputable def rightTranslationAlgHom : WithConv (H →ₐ[k] k) →* (H →ₐ[k] H) where
  toFun := rightTranslationFun
  map_one' := by
    ext x
    rw [← rightTranslationLinearEquiv_apply, rightTranslationLinearEquiv_one]
    rfl
  map_mul' g h := by
    ext x
    rw [AlgHom.mul_apply, ← rightTranslationLinearEquiv_apply, ← rightTranslationLinearEquiv_apply,
      ← rightTranslationLinearEquiv_apply, rightTranslationLinearEquiv_mul]
    rfl

private theorem rightTranslationAlgHom_eq (g : WithConv (H →ₐ[k] k)) :
    rightTranslationAlgHom g =
      (WithConv.toConv (AlgHom.id k H) *
        WithConv.toConv ((Algebra.ofId k H).comp g.ofConv)).ofConv :=
  rfl

/-- Right translation evaluates by applying the point to the second tensor factor of the
comultiplication. -/
theorem rightTranslationAlgHom_apply (g : WithConv (H →ₐ[k] k)) (x : H) :
    rightTranslationAlgHom g x =
      TensorProduct.rid k H
        (TensorProduct.map LinearMap.id g.ofConv.toLinearMap (Coalgebra.comul x)) :=
  rightTranslationFun_apply g x

/-- Composing a point with right translation is convolution by the translating point. -/
@[simp]
theorem toConv_comp_rightTranslationAlgHom (f g : WithConv (H →ₐ[k] k)) :
    WithConv.toConv (f.ofConv.comp (rightTranslationAlgHom g)) = f * g := by
  apply WithConv.ofConv_injective
  ext x
  -- Composition must be exposed at application level before the translation formula rewrites.
  change f.ofConv (rightTranslationAlgHom g x) = (f * g).ofConv x
  rw [rightTranslationAlgHom_apply, AlgHom.convMul_apply]
  induction Coalgebra.comul (R := k) x using TensorProduct.inductionOn with
  | add y z hy hz => simp [hy, hz]
  | tmul y z => simp [Algebra.smul_def, mul_comm]

/-- Applying a point to a right-translated function is convolution by the translating point. -/
@[simp]
theorem ofConv_rightTranslationAlgHom (f g : WithConv (H →ₐ[k] k)) (x : H) :
    f.ofConv (rightTranslationAlgHom g x) = (f * g).ofConv x := by
  exact DFunLike.congr_fun
    (congrArg WithConv.ofConv (toConv_comp_rightTranslationAlgHom f g)) x

private theorem rightTranslationAlgHom_bijective (g : WithConv (H →ₐ[k] k)) :
    Function.Bijective (rightTranslationAlgHom g) := by
  have h : ⇑(rightTranslationAlgHom g) = rightTranslationLinearEquiv g :=
    funext fun x ↦ (rightTranslationLinearEquiv_apply g x).symm
  rw [h]
  exact (rightTranslationLinearEquiv g).bijective

/-- Pullback by right translation by a `k`-point, as an algebra automorphism of the coordinate
algebra. This is a monoid homomorphism from the convolution group of points, so it also sends
inverse points to inverse automorphisms (`map_inv`). The points whose translation fixes a
function `x` form the subgroup
`(MulAction.stabilizer (H ≃ₐ[k] H) x).comap rightTranslationAlgEquiv`. -/
noncomputable def rightTranslationAlgEquiv : WithConv (H →ₐ[k] k) →* (H ≃ₐ[k] H) where
  toFun g := AlgEquiv.ofBijective (rightTranslationAlgHom g) (rightTranslationAlgHom_bijective g)
  map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (map_one rightTranslationAlgHom) x
  map_mul' g h := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (map_mul rightTranslationAlgHom g h) x

/-- The algebra equivalence underlying right translation is the right-translation algebra
homomorphism. -/
@[simp]
theorem rightTranslationAlgEquiv_toAlgHom (g : WithConv (H →ₐ[k] k)) :
    (rightTranslationAlgEquiv g).toAlgHom = rightTranslationAlgHom g :=
  AlgEquiv.toAlgHom_ofBijective _ _

/-- The coordinate map of right translation is convolution of the universal point
with the constant translating point. -/
theorem toConv_rightTranslationAlgEquiv (g : WithConv (H →ₐ[k] k)) :
    WithConv.toConv (rightTranslationAlgEquiv g).toAlgHom =
      WithConv.toConv (AlgHom.id k H) * AlgHom.mapValue (Algebra.ofId k H) g := by
  rw [rightTranslationAlgEquiv_toAlgHom, rightTranslationAlgHom_eq, AlgHom.mapValue_apply]

/-- Right translation as an algebra equivalence has the expected evaluation formula. -/
theorem rightTranslationAlgEquiv_apply (g : WithConv (H →ₐ[k] k)) (x : H) :
    rightTranslationAlgEquiv g x =
      TensorProduct.rid k H
        (TensorProduct.map LinearMap.id g.ofConv.toLinearMap (Coalgebra.comul x)) := by
  calc
    rightTranslationAlgEquiv g x = (rightTranslationAlgEquiv g).toAlgHom x :=
      (rightTranslationAlgEquiv g).toAlgHom_apply x |>.symm
    _ = rightTranslationAlgHom g x :=
      DFunLike.congr_fun (rightTranslationAlgEquiv_toAlgHom g) x
    _ = _ := rightTranslationAlgHom_apply g x

/-- Evaluating a right-translated function at the identity evaluates the original function at
the translating point. -/
@[simp]
theorem counitAlgHom_comp_rightTranslationAlgHom (g : WithConv (H →ₐ[k] k)) :
    (_root_.Bialgebra.counitAlgHom k H).comp (rightTranslationAlgHom g) = g.ofConv := by
  rw [rightTranslationAlgHom_eq, AlgHom.comp_convMul_distrib]
  have hcounit :
      (_root_.Bialgebra.counitAlgHom k H).comp (AlgHom.id k H) =
        _root_.Bialgebra.counitAlgHom k H := by
    rw [AlgHom.comp_id]
  have hpoint :
      (_root_.Bialgebra.counitAlgHom k H).comp
          ((Algebra.ofId k H).comp g.ofConv) = g.ofConv := by
    ext x
    simp
  rw [hcounit, hpoint]
  -- `WithConv.ofConv` is the wrapper field, so expose it once to use the point-group identity.
  change (1 * g).ofConv = g.ofConv
  rw [one_mul]

/-- Translation identifies the height of the ideal of any rational point with the height of
the augmentation ideal. -/
@[simp]
theorem height_kernel_eq_height_augmentation (g : WithConv (H →ₐ[k] k)) :
    (RingHom.ker (g.ofConv : H →+* k)).height =
      (RingHom.ker (_root_.Bialgebra.counitAlgHom k H : H →+* k)).height := by
  have h : (RingHom.ker (_root_.Bialgebra.counitAlgHom k H : H →+* k)).comap
      (rightTranslationAlgEquiv g).toRingEquiv = RingHom.ker (g.ofConv : H →+* k) := by
    rw [← Ideal.comap_coe (f := (rightTranslationAlgEquiv g).toRingEquiv)]
    simpa only [RingHom.comap_ker, AlgHom.comp_toRingHom,
      ← rightTranslationAlgEquiv_toAlgHom, AlgEquiv.toAlgHom_toRingHom,
      AlgEquiv.toRingEquiv_toRingHom] using
      congrArg (fun f : H →ₐ[k] k ↦ RingHom.ker (f : H →+* k))
        (counitAlgHom_comp_rightTranslationAlgHom g)
  rw [← h]
  exact (rightTranslationAlgEquiv g).toRingEquiv.height_comap _

/-- Right translation on the prime spectrum. The inverse algebra equivalence occurs because
`Spec` is contravariant. -/
noncomputable def rightTranslationHomeomorph (g : WithConv (H →ₐ[k] k)) :
    Spec (CommRingCat.of H) ≃ₜ Spec (CommRingCat.of H) :=
  PrimeSpectrum.homeomorphOfRingEquiv (rightTranslationAlgEquiv g).symm.toRingEquiv

/-- Right translation on the prime spectrum is contraction along the right-translation algebra
automorphism. -/
@[simp]
theorem rightTranslationHomeomorph_apply (g : WithConv (H →ₐ[k] k))
    (x : Spec (CommRingCat.of H)) :
    rightTranslationHomeomorph g x =
      PrimeSpectrum.comap ((rightTranslationAlgEquiv g).toRingEquiv : H →+* H) x := by
  rw [rightTranslationHomeomorph]
  rfl

end CommRing

section IsDomain

variable {k : Type u} [CommRing k] [IsDomain k]
variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- Contraction of the augmentation point along right translation gives the translating point. -/
@[simp]
theorem comap_rightTranslationAlgEquiv_augmentationPoint
    (g : WithConv (H →ₐ[k] k)) :
    PrimeSpectrum.comap (rightTranslationAlgEquiv g)
        (Bialgebra.augmentationPoint k H) =
      AlgHom.kernelPoint g.ofConv := by
  -- These abbreviations reduce `Spec H` points to kernels of their representing algebra maps.
  change PrimeSpectrum.comap
      ((rightTranslationAlgEquiv g).toAlgHom : H →+* H)
        (AlgHom.kernelPoint (_root_.Bialgebra.counitAlgHom k H)) =
    AlgHom.kernelPoint g.ofConv
  rw [rightTranslationAlgEquiv_toAlgHom, AlgHom.comap_kernelPoint,
    counitAlgHom_comp_rightTranslationAlgHom]

end IsDomain

end TauCeti.HopfAlgebra

namespace BialgHom

open TauCeti WithConv

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K]
  [HopfAlgebra R H] [HopfAlgebra R K]

/-- A homomorphism of affine groups commutes with right translation by a point and its image. -/
theorem comp_rightTranslationAlgHom (f : H →ₐc[R] K) (g : WithConv (K →ₐ[R] R)) :
    f.toAlgHom.comp (TauCeti.HopfAlgebra.rightTranslationAlgHom (BialgHom.mapDomain f g)) =
      (TauCeti.HopfAlgebra.rightTranslationAlgHom g).comp f.toAlgHom := by
  simp only [TauCeti.HopfAlgebra.rightTranslationAlgHom_eq,
    _root_.AlgHom.comp_convMul_distrib, _root_.AlgHom.convMul_comp_bialgHom_distrib,
    _root_.AlgHom.comp_id, _root_.AlgHom.id_comp,
    BialgHom.mapDomain_apply, ← _root_.AlgHom.comp_assoc, Algebra.comp_ofId]

end BialgHom
