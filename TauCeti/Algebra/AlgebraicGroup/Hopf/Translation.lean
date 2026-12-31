/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.HopfAlgebra.Augmentation
public import Mathlib.RingTheory.Ideal.Height
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.LinearAlgebra.End.TensorProduct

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
* `TauCeti.Comodule.lid_endOfPoint_regular`: under the tensor unitor, a base-valued point acts
  on the regular comodule by right translation.
* `TauCeti.Comodule.basePointsRepresentation_self_eq_rightTranslationAlgHom`: the representation
  of the base-valued points on the regular comodule is right translation.
* `TauCeti.HopfAlgebra.rightTranslationAlgAut`: right translation as a monoid homomorphism
  into the group of algebra automorphisms.
* `TauCeti.HopfAlgebra.comp_rightTranslationAlgHom`: on points with values in any algebra,
  precomposition with right translation by `g` is right multiplication by `g`.
* `TauCeti.HopfAlgebra.map_id_rightTranslationAlgHom_comp_comulAlgHom`: right translation commutes
  with the comultiplication on the second factor, `(ρ_g f)(x y) = f(x (y g))`.
* `TauCeti.HopfAlgebra.comul_rightTranslationAlgHom`: the same commutation on elements,
  `Δ (ρ_g x) = (id ⊗ ρ_g) (Δ x)`.
* `TauCeti.HopfAlgebra.comap_rightTranslationAlgAut_augmentationPoint`: over a domain, the
  translated counit point is the given point.
* `TauCeti.HopfAlgebra.rightTranslationHomeomorph`: over a commutative ring, right translation on
  the prime spectrum.
* `TauCeti.HopfAlgebra.height_kernel_eq_height_augmentation`: over a commutative ring, the ideal of
  a rational point has the same height as the augmentation ideal.
* `exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_convolutionAction` in
  `TauCeti.HopfAlgebra`: if the functionals vanishing at `1` act locally nilpotently on the
  regular representation, every point is locally unipotent.
* `exists_pow_rightTranslationAlgHom_pow_sub_one_apply_eq_zero` and
  `exists_pow_rightTranslationAlgHom_inv_sub_one_apply_eq_zero` in `TauCeti.HopfAlgebra`: powers
  and inverses of locally unipotent points are locally unipotent.
* `BialgHom.mapValue_rightTranslationAlgHom`: a homomorphism `f` from an affine group to an affine
  monoid, after right translation by `g`, is `x ↦ f(x) f(g)`.
* `BialgHom.exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero`: a homomorphism of
  affine groups carries locally unipotent points to locally unipotent points.
* `BialgHom.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_surjective`: a point of a
  closed subgroup which is locally unipotent in the ambient group is locally unipotent in the
  subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 4.d, p. 87 (the right regular representation,
  `(g f)(x) = f(x g)`).
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 6.7.
-/

public section

open AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v

section CommSemiring

variable {k : Type u} [CommSemiring k]
variable {H : Type v} [CommSemiring H] [_root_.HopfAlgebra k H]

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
    rw [← rightTranslationLinearEquiv_apply, rightTranslationLinearEquiv_one,
      one_apply_eq_self, AlgHom.one_apply]
  map_mul' g h := by
    ext x
    rw [AlgHom.mul_apply, ← rightTranslationLinearEquiv_apply, ← rightTranslationLinearEquiv_apply,
      ← rightTranslationLinearEquiv_apply, rightTranslationLinearEquiv_mul, mul_apply_eq_comp]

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

/-- **Base-valued points act on the regular comodule by right translation.** Under
`k ⊗[k] H ≃ H`, the action of a rational point `g` on `f` for the regular coaction `Δ` is the
pullback of `f` along right translation by `g`, that is, the function `x ↦ f(x g)`. -/
theorem _root_.TauCeti.Comodule.lid_endOfPoint_regular (g : WithConv (H →ₐ[k] k)) (f : H) :
    TensorProduct.lid k H (Comodule.endOfPoint H g.ofConv (1 ⊗ₜ f)) =
      HopfAlgebra.rightTranslationAlgHom g f := by
  rw [Comodule.endOfPoint_tmul, one_smul, Comodule.instSelf_coact,
    HopfAlgebra.rightTranslationAlgHom_apply]
  simp only [TensorProduct.lid_comm, LinearMap.lTensor_def]

/-- The representation of the base-valued points on the regular comodule is right translation. -/
@[simp]
theorem _root_.TauCeti.Comodule.basePointsRepresentation_self_eq_rightTranslationAlgHom
    (g : WithConv (H →ₐ[k] k)) :
    Comodule.basePointsRepresentation (H := H) H g =
      (HopfAlgebra.rightTranslationAlgHom g).toLinearMap :=
  LinearMap.ext fun f ↦ by
    rw [Comodule.basePointsRepresentation_apply, Comodule.lid_endOfPoint_regular,
      AlgHom.toLinearMap_apply]

/-- Base-valued points act on the regular comodule by right translation. -/
theorem _root_.TauCeti.Comodule.basePointsRepresentation_regular (g : WithConv (H →ₐ[k] k))
    (f : H) :
    Comodule.basePointsRepresentation (H := H) H g f = HopfAlgebra.rightTranslationAlgHom g f := by
  rw [Comodule.basePointsRepresentation_apply, Comodule.lid_endOfPoint_regular]

/-- Right translation by a point contracts the comultiplication against the point:
`ρ_g x = ∑ x₍₁₎ g(x₍₂₎)`. -/
theorem rightTranslationAlgHom_apply_eq_tensorComponent (g : WithConv (H →ₐ[k] k)) (x : H) :
    rightTranslationAlgHom g x =
      LinearMap.tensorComponent g.ofConv.toLinearMap (Coalgebra.comul (R := k) x) := by
  rw [rightTranslationAlgHom_apply, LinearMap.tensorComponent_def, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.lTensor_def]

/-- The coordinate map of right translation is convolution of the universal point
with the constant translating point. -/
theorem toConv_rightTranslationAlgHom (g : WithConv (H →ₐ[k] k)) :
    WithConv.toConv (rightTranslationAlgHom g) =
      WithConv.toConv (AlgHom.id k H) * AlgHom.mapValue (Algebra.ofId k H) g := by
  rw [rightTranslationAlgHom_eq, AlgHom.mapValue_apply]

/-- Precomposition by right translation is right multiplication by the corresponding constant
point: `(x ∘ ρ_g)(f) = f(x g)` for a point `x` with values in any commutative algebra. For a point
with values in the base ring this is `toConv_comp_rightTranslationAlgHom`. -/
theorem comp_rightTranslationAlgHom {A : Type*} [CommSemiring A] [Algebra k A]
    (x : WithConv (H →ₐ[k] A)) (g : WithConv (H →ₐ[k] k)) :
    WithConv.toConv (x.ofConv.comp (rightTranslationAlgHom g)) =
      x * AlgHom.mapValue (H := H) (Algebra.ofId k A) g := by
  have h := congrArg (AlgHom.mapValue (H := H) x.ofConv) (toConv_rightTranslationAlgHom g)
  rw [map_mul, AlgHom.mapValue_mapValue_ofId] at h
  simpa [AlgHom.mapValue_apply] using h

/-- Composing a point with right translation is convolution by the translating point. -/
@[simp]
theorem toConv_comp_rightTranslationAlgHom (f g : WithConv (H →ₐ[k] k)) :
    WithConv.toConv (f.ofConv.comp (rightTranslationAlgHom g)) = f * g := by
  rw [comp_rightTranslationAlgHom, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- Applying a point to a right-translated function is convolution by the translating point. -/
@[simp]
theorem ofConv_rightTranslationAlgHom (f g : WithConv (H →ₐ[k] k)) (x : H) :
    f.ofConv (rightTranslationAlgHom g x) = (f * g).ofConv x := by
  exact DFunLike.congr_fun
    (congrArg WithConv.ofConv (toConv_comp_rightTranslationAlgHom f g)) x

/-- Pullback by right translation by a `k`-point, as an algebra automorphism of the coordinate
algebra: the values of the monoid hom `rightTranslationAlgHom` out of a group are units, and
units of `H →ₐ[k] H` are automorphisms. It sends inverse points to inverse automorphisms
(`map_inv`), and the points whose translation fixes a function `x` form the subgroup
`(MulAction.stabilizer (H ≃ₐ[k] H) x).comap rightTranslationAlgAut`. -/
noncomputable def rightTranslationAlgAut : WithConv (H →ₐ[k] k) →* (H ≃ₐ[k] H) :=
  (AlgEquiv.algHomUnitsEquiv k H).toMonoidHom.comp rightTranslationAlgHom.toHomUnits

/-- The algebra automorphism given by right translation acts as the right-translation algebra
homomorphism. -/
@[simp]
theorem coe_rightTranslationAlgAut (g : WithConv (H →ₐ[k] k)) :
    ⇑(rightTranslationAlgAut g) = rightTranslationAlgHom g :=
  (rfl)

/-- The algebra equivalence underlying right translation is the right-translation algebra
homomorphism. -/
@[simp]
theorem rightTranslationAlgAut_toAlgHom (g : WithConv (H →ₐ[k] k)) :
    (rightTranslationAlgAut g).toAlgHom = rightTranslationAlgHom g :=
  (rfl)

/-- Right translation by the inverse point undoes right translation. -/
@[simp]
theorem rightTranslationAlgHom_inv_rightTranslationAlgHom (g : WithConv (H →ₐ[k] k)) (x : H) :
    rightTranslationAlgHom g⁻¹ (rightTranslationAlgHom g x) = x := by
  rw [← coe_rightTranslationAlgAut, ← coe_rightTranslationAlgAut, map_inv, AlgEquiv.aut_inv,
    AlgEquiv.symm_apply_apply]

/-- Right translation undoes right translation by the inverse point. -/
@[simp]
theorem rightTranslationAlgHom_rightTranslationAlgHom_inv (g : WithConv (H →ₐ[k] k)) (x : H) :
    rightTranslationAlgHom g (rightTranslationAlgHom g⁻¹ x) = x := by
  rw [← coe_rightTranslationAlgAut, ← coe_rightTranslationAlgAut, map_inv, AlgEquiv.aut_inv,
    AlgEquiv.apply_symm_apply]

/-- Right translation by a point is injective. -/
theorem rightTranslationAlgHom_injective (g : WithConv (H →ₐ[k] k)) :
    Function.Injective (rightTranslationAlgHom g) := by
  rw [← coe_rightTranslationAlgAut]
  exact (rightTranslationAlgAut g).injective

/-- Right translation by a point stays injective after tensoring on the right with any module:
it is the linear equivalence induced by `rightTranslationAlgAut`. -/
theorem rTensor_rightTranslationAlgHom_injective (M : Type*) [AddCommMonoid M] [Module k M]
    (g : WithConv (H →ₐ[k] k)) :
    Function.Injective ((rightTranslationAlgHom g).toLinearMap.rTensor M) := by
  rw [← rightTranslationAlgAut_toAlgHom, AlgEquiv.toAlgHom_toLinearMap, ← LinearEquiv.coe_rTensor]
  exact (LinearEquiv.rTensor M (rightTranslationAlgAut g).toLinearEquiv).injective

/-- **Right translation commutes with left translation.** The comultiplication of a
right-translated function is the right translate, in the second variable, of its
comultiplication: `(ρ_g f)(x y) = f(x (y g))`. -/
theorem map_id_rightTranslationAlgHom_comp_comulAlgHom (g : WithConv (H →ₐ[k] k)) :
    (Algebra.TensorProduct.map (AlgHom.id k H) (rightTranslationAlgHom g)).comp
        (_root_.Bialgebra.comulAlgHom k H) =
      (_root_.Bialgebra.comulAlgHom k H).comp (rightTranslationAlgHom g) := by
  apply WithConv.toConv_injective
  rw [_root_.AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id,
    comp_rightTranslationAlgHom
      (x := WithConv.toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)),
    comp_rightTranslationAlgHom, Bialgebra.comulPoint_eq_include_mul, mul_assoc]

/-- Right translation commutes with left translation, on elements: `Δ (ρ_g x) = (id ⊗ ρ_g) (Δ x)`.
This is `map_id_rightTranslationAlgHom_comp_comulAlgHom` applied to an element, in the linear form
which intertwining arguments consume. -/
theorem comul_rightTranslationAlgHom (g : WithConv (H →ₐ[k] k)) (x : H) :
    Coalgebra.comul (R := k) (rightTranslationAlgHom g x) =
      (rightTranslationAlgHom g).toLinearMap.lTensor H (Coalgebra.comul (R := k) x) := by
  have h := LinearMap.congr_fun (congrArg _root_.AlgHom.toLinearMap
    (map_id_rightTranslationAlgHom_comp_comulAlgHom g)) x
  simp only [_root_.AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, _root_.AlgHom.toLinearMap_id,
    ← LinearMap.lTensor_def, LinearMap.comp_apply, _root_.AlgHom.toLinearMap_apply,
    _root_.Bialgebra.comulAlgHom_apply] at h
  exact h.symm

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

end CommSemiring

section CommRing

variable {k : Type u} [CommRing k]
variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- Translation identifies the height of the ideal of any rational point with the height of
the augmentation ideal. -/
@[simp]
theorem height_kernel_eq_height_augmentation (g : WithConv (H →ₐ[k] k)) :
    (RingHom.ker (g.ofConv : H →+* k)).height =
      (RingHom.ker (_root_.Bialgebra.counitAlgHom k H : H →+* k)).height := by
  have h : (RingHom.ker (_root_.Bialgebra.counitAlgHom k H : H →+* k)).comap
      (rightTranslationAlgAut g).toRingEquiv = RingHom.ker (g.ofConv : H →+* k) := by
    simpa only [RingHom.comap_ker, AlgHom.comp_toRingHom,
      ← rightTranslationAlgAut_toAlgHom, AlgEquiv.toAlgHom_toRingHom,
      AlgEquiv.toRingEquiv_toRingHom] using
      congrArg (fun f : H →ₐ[k] k ↦ RingHom.ker (f : H →+* k))
        (counitAlgHom_comp_rightTranslationAlgHom g)
  rw [← h]
  exact (rightTranslationAlgAut g).toRingEquiv.height_comap _

/-- Right translation on the prime spectrum. The inverse algebra equivalence occurs because
`Spec` is contravariant. -/
noncomputable def rightTranslationHomeomorph (g : WithConv (H →ₐ[k] k)) :
    Spec (CommRingCat.of H) ≃ₜ Spec (CommRingCat.of H) :=
  PrimeSpectrum.homeomorphOfRingEquiv (rightTranslationAlgAut g).symm.toRingEquiv

/-- Right translation on the prime spectrum is contraction along the right-translation algebra
automorphism. -/
@[simp]
theorem rightTranslationHomeomorph_apply (g : WithConv (H →ₐ[k] k))
    (x : Spec (CommRingCat.of H)) :
    rightTranslationHomeomorph g x =
      PrimeSpectrum.comap ((rightTranslationAlgAut g).toRingEquiv : H →+* H) x := by
  rw [rightTranslationHomeomorph]
  rfl

end CommRing

section IsDomain

variable {k : Type u} [CommRing k] [IsDomain k]
variable {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- Over a domain, contraction of the augmentation point along right translation gives the
translating point. -/
@[simp]
theorem comap_rightTranslationAlgAut_augmentationPoint
    (g : WithConv (H →ₐ[k] k)) :
    PrimeSpectrum.comap (rightTranslationAlgAut g)
        (Bialgebra.augmentationPoint k H) =
      AlgHom.kernelPoint g.ofConv := by
  -- These abbreviations reduce `Spec H` points to kernels of their representing algebra maps.
  change PrimeSpectrum.comap
      ((rightTranslationAlgAut g).toAlgHom : H →+* H)
        (AlgHom.kernelPoint (_root_.Bialgebra.counitAlgHom k H)) =
    AlgHom.kernelPoint g.ofConv
  rw [rightTranslationAlgAut_toAlgHom, AlgHom.comap_kernelPoint,
    counitAlgHom_comp_rightTranslationAlgHom]

end IsDomain

end TauCeti.HopfAlgebra

namespace BialgHom

open TauCeti WithConv

variable {R H K : Type*} [CommSemiring R] [CommSemiring H] [CommSemiring K]
  [HopfAlgebra R H] [HopfAlgebra R K]

/-- A homomorphism of affine groups commutes with right translation by a point and its image. -/
theorem comp_rightTranslationAlgHom (f : H →ₐc[R] K) (g : WithConv (K →ₐ[R] R)) :
    f.toAlgHom.comp (TauCeti.HopfAlgebra.rightTranslationAlgHom (BialgHom.mapDomain f g)) =
      (TauCeti.HopfAlgebra.rightTranslationAlgHom g).comp f.toAlgHom := by
  simp only [TauCeti.HopfAlgebra.rightTranslationAlgHom_eq,
    _root_.AlgHom.comp_convMul_distrib, _root_.AlgHom.convMul_comp_bialgHom_distrib,
    _root_.AlgHom.comp_id, _root_.AlgHom.id_comp,
    BialgHom.mapDomain_apply, ← _root_.AlgHom.comp_assoc, Algebra.comp_ofId]

/-- **Right translation of a homomorphism to an affine monoid.** In terms of points: right
translation by `g`, followed by the homomorphism `f`, is `x ↦ f(x) f(g)`. Only the source of `f`, on
points, has to be a group. -/
theorem mapValue_rightTranslationAlgHom {H : Type*} [Semiring H] [Bialgebra R H] (f : H →ₐc[R] K)
    (g : WithConv (K →ₐ[R] R)) :
    AlgHom.mapValue (TauCeti.HopfAlgebra.rightTranslationAlgHom g) (toConv f.toAlgHom) =
      toConv f.toAlgHom * AlgHom.mapValue (Algebra.ofId R K) (BialgHom.mapDomain f g) := by
  rw [← BialgHom.mapDomain_mapValue_apply, ← BialgHom.mapDomain_toConv,
    TauCeti.HopfAlgebra.toConv_rightTranslationAlgHom, map_mul, BialgHom.mapDomain_toConv,
    AlgHom.mapValue_id, MonoidHom.id_apply]

/-- A homomorphism of affine groups intertwines right translation by the image of a point with
right translation by the point: `f ∘ ρ_{f(g)} = ρ_g ∘ f`, pointwise. -/
theorem semiconj_rightTranslationAlgHom_mapDomain (f : H →ₐc[R] K) (g : WithConv (K →ₐ[R] R)) :
    Function.Semiconj f
      (TauCeti.HopfAlgebra.rightTranslationAlgHom (BialgHom.mapDomain f g)).toLinearMap
      (TauCeti.HopfAlgebra.rightTranslationAlgHom g).toLinearMap :=
  fun a ↦ _root_.AlgHom.congr_fun (f.comp_rightTranslationAlgHom g) a

end BialgHom

/-!
### Locally unipotent points

A point `g` of an affine group is *locally unipotent* when right translation by `g` is: every
function is killed by some power of `ρ_g - 1`. Homomorphisms of affine groups preserve locally
unipotent points, and reflect them along closed immersions. Every point is locally unipotent
when the functionals vanishing at `1` act locally nilpotently on the regular representation.
-/

namespace TauCeti.HopfAlgebra

open WithConv Comodule

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- **Points are locally unipotent when the regular representation is locally unipotent.** Let
`H` be a commutative Hopf algebra over a commutative ring. If every linear functional on `H`
vanishing at `1` acts locally nilpotently on the regular representation, then right translation
by every point `g` is locally unipotent: every function is killed by a power of `ρ_g - 1`. -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_convolutionAction
    (hH : ∀ f : WithConv (H →ₗ[R] R), f.ofConv 1 = 0 →
      ∀ x : H, ∃ n : ℕ, (convolutionAction (R := R) (C := H) (M := H) f ^ n) x = 0)
    (g : WithConv (H →ₐ[R] R)) (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0 := by
  -- Right translation is the action of the point on the regular representation, and the
  -- identity is the action of the counit.
  have hg : (rightTranslationAlgHom g).toLinearMap - 1 =
      convolutionAction (R := R) (C := H) (M := H) (toConv g.ofConv.toLinearMap - 1) := by
    ext y
    simp [rightTranslationAlgHom_apply_eq_tensorComponent]
  rw [hg]
  exact hH _ (by simp) x

variable {g : WithConv (H →ₐ[R] R)}
  (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0)

include hg

/-- **A power of a locally unipotent point is locally unipotent.** -/
theorem exists_pow_rightTranslationAlgHom_pow_sub_one_apply_eq_zero (m : ℕ) (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom (g ^ m)).toLinearMap - 1) ^ n) x = 0 := by
  have h : (rightTranslationAlgHom (g ^ m)).toLinearMap =
      (rightTranslationAlgHom g).toLinearMap ^ m := by
    rw [map_pow, ← AlgHom.toEnd_apply, map_pow, AlgHom.toEnd_apply]
  rw [h, ← geom_sum_mul]
  exact Module.End.exists_pow_mul_apply_eq_zero_of_commute
    (.sum_left _ _ _ fun _ _ ↦ ((Commute.refl _).sub_right (.one_right _)).pow_left _) hg x

/-- **The inverse of a locally unipotent point is locally unipotent.** -/
theorem exists_pow_rightTranslationAlgHom_inv_sub_one_apply_eq_zero (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom g⁻¹).toLinearMap - 1) ^ n) x = 0 := by
  simp only [← AlgHom.toEnd_apply] at hg ⊢
  have e : AlgHom.toEnd (rightTranslationAlgHom g⁻¹) *
      AlgHom.toEnd (rightTranslationAlgHom g) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have h : AlgHom.toEnd (rightTranslationAlgHom g⁻¹) - 1 =
      -AlgHom.toEnd (rightTranslationAlgHom g⁻¹) *
        (AlgHom.toEnd (rightTranslationAlgHom g) - 1) := by
    noncomm_ring [e]
  have hc := (((Commute.refl g).inv_left.map rightTranslationAlgHom).map
    (AlgHom.toEnd (R := R) (A := H))).sub_right (.one_right _)
  rw [h]
  exact Module.End.exists_pow_mul_apply_eq_zero_of_commute hc.neg_left hg x

end TauCeti.HopfAlgebra

namespace BialgHom

open TauCeti TauCeti.HopfAlgebra WithConv

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K] [HopfAlgebra R H]
  [HopfAlgebra R K] (f : H →ₐc[R] K) (g : WithConv (K →ₐ[R] R))

/-- **Homomorphisms preserve locally unipotent points.** If right translation by a point `g` is
locally unipotent, so is right translation by the image of `g` under a homomorphism of affine
groups, here a bialgebra homomorphism `f` of coordinate rings in the opposite direction. -/
theorem exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero
    (hg : ∀ y, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) y = 0) (x : H) :
    ∃ n : ℕ, (((rightTranslationAlgHom (mapDomain f g)).toLinearMap - 1) ^ n) x = 0 := by
  -- The coaction `j = (id ⊗ f) ∘ Δ` of the source group on the target embeds `H` in `H ⊗ K` and
  -- intertwines translation by the image of `g` with `id ⊗ ρ_g`.
  let j : H →ₗ[R] H ⊗[R] K := f.toLinearMap.lTensor H ∘ₗ Coalgebra.comul
  have hj : Function.Semiconj j (rightTranslationAlgHom (mapDomain f g)).toLinearMap
      ((rightTranslationAlgHom g).toLinearMap.lTensor H) := fun y ↦ by
    have hf : f.toLinearMap ∘ₗ (rightTranslationAlgHom (mapDomain f g)).toLinearMap =
        (rightTranslationAlgHom g).toLinearMap ∘ₗ f.toLinearMap :=
      LinearMap.ext (f.semiconj_rightTranslationAlgHom_mapDomain g)
    simp only [j, LinearMap.comp_apply, _root_.AlgHom.toLinearMap_apply]
    rw [comul_rightTranslationAlgHom, ← LinearMap.lTensor_comp_apply, hf,
      LinearMap.lTensor_comp_apply]
  have hinj (y : H) (hy : j y = 0) : y = 0 := by
    have h := congrArg
      ((TensorProduct.rid R H).toLinearMap ∘ₗ (Coalgebra.counit (R := R)).lTensor H) hy
    simpa [j, ← LinearMap.lTensor_comp_apply, f.counit_comp,
      Coalgebra.lTensor_counit_comul] using h
  obtain ⟨n, hn⟩ := LinearMap.exists_pow_lTensor_sub_one_apply_eq_zero H hg (j x)
  exact ⟨n, hinj _ (by rw [Module.End.map_pow_sub_one_apply j hj, hn])⟩

/-- **Locally unipotent points of a closed subgroup.** Let `f` be a surjective bialgebra
homomorphism, the inclusion of a closed subgroup. A point of the subgroup whose image is locally
unipotent in the ambient group is locally unipotent in the subgroup. -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_surjective
    (hf : Function.Surjective f)
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom (mapDomain f g)).toLinearMap - 1) ^ n) x = 0)
    (y : K) : ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) y = 0 := by
  obtain ⟨x, rfl⟩ := hf y
  exact (hg x).imp fun n hn ↦ by
    rw [← Module.End.map_pow_sub_one_apply f (f.semiconj_rightTranslationAlgHom_mapDomain g), hn,
      map_zero]

end BialgHom
