/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# The adjoint representation on the base Lie algebra

For a commutative Hopf algebra `H` over a commutative ring `R`, the adjoint action is initially
defined on the coefficient-dependent tangent modules

`Derivation R H (Bialgebra.CounitAlgebra R H A)`.

When the augmentation cotangent space is finite projective, these tangent modules are scalar
extensions of the single `R`-module dual to the cotangent space. This file transports the
coefficient-natural adjoint action across that equivalence. The result is a point representation,
its corresponding comodule, and, after choosing a finite basis, the coordinate morphism
`O(GL_n) ⟶ H` opposite to `Ad : Spec H ⟶ GL_n`.

## Main declarations

* `Derivation.mapValue_tangentScalarExtensionEquiv`: scalar extension of tangent vectors
  is natural in the coefficient algebra, with `Derivation.tangentScalarExtensionEquiv_symm_mapValue`
  its inverse form.
* `Derivation.tangentScalarExtensionEquiv_symm_mapValue_sub_mem_baseChange`: extension of values
  preserves the affine spaces `f + A ⊗ p` for a submodule `p` of `𝔤`.
* `Derivation.adjointPointRepresentation`: the adjoint action on the base Lie algebra as a
  natural point representation.
* `Derivation.adjointComodule`: the corresponding right `H`-comodule.
* `Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint` and
  `Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv`: the points act on the
  scalar extensions of the adjoint comodule by the adjoint action on tangent vectors.
* `AlgHom.adjointComodule_endOfPoint_eq_self_of_isCocomm` and
  `Derivation.coact_adjointComodule_eq_tmul_one_of_isCocomm`: a commutative group acts trivially on
  its Lie algebra.
* `Derivation.adjointCoordinateBialgHom`: the coordinate morphism of the adjoint
  representation in a finite basis.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.

This is the fixed-module packaging of the adjoint representation.
-/

public section

open CategoryTheory TensorProduct WithConv
open scoped TensorProduct

namespace Derivation

open TauCeti

universe u v w x

variable {R : Type u} {H : Type v}
variable [CommRing R] [CommRing H]

section Bialgebra

variable [Bialgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- Scalar extension of tangent vectors commutes with a coefficient-algebra morphism even when
the source and target algebras live in different universes. -/
@[simp] theorem mapValue_tangentScalarExtensionEquiv
    {A : Type w} {B : Type x} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (phi : A →ₐ[R] B)
    (x : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    mapValue phi (tangentScalarExtensionEquiv (R := R) (A := H) (B := A) x) =
      tangentScalarExtensionEquiv (R := R) (A := H) (B := B)
        (LinearMap.rTensor (Module.Dual R (Bialgebra.CotangentSpace R H))
          phi.toLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul a f =>
      ext h
      rw [mapValue_apply, tangentScalarExtensionEquiv_tmul_apply,
        LinearMap.rTensor_tmul, tangentScalarExtensionEquiv_tmul_apply]
      rw [map_mul, phi.commutes]
      rfl

/-- In the coordinates `A ⊗ 𝔤`, extension of the values of tangent vectors along `phi : A → B` is
`phi ⊗ 𝔤`. -/
@[simp] theorem tangentScalarExtensionEquiv_symm_mapValue
    {A : Type w} {B : Type x} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (phi : A →ₐ[R] B) (d : Derivation R H (Bialgebra.CounitAlgebra R H A)) :
    tangentScalarExtensionEquiv.symm (mapValue phi d) =
      LinearMap.rTensor (Module.Dual R (Bialgebra.CotangentSpace R H)) phi.toLinearMap
        (tangentScalarExtensionEquiv.symm d) := by
  rw [LinearEquiv.symm_apply_eq, ← mapValue_tangentScalarExtensionEquiv,
    LinearEquiv.apply_symm_apply]

/-- Let `p` be a submodule of `𝔤` and `f` an element of `𝔤`. In the coordinates `A ⊗ 𝔤`, extension
of the values of tangent vectors along `phi : A → B` carries `1 ⊗ f + A ⊗ p` into
`1 ⊗ f + B ⊗ p`. -/
theorem tangentScalarExtensionEquiv_symm_mapValue_sub_mem_baseChange
    {A : Type w} {B : Type x} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (phi : A →ₐ[R] B) {p : Submodule R (Module.Dual R (Bialgebra.CotangentSpace R H))}
    {f : Module.Dual R (Bialgebra.CotangentSpace R H)}
    {d : Derivation R H (Bialgebra.CounitAlgebra R H A)}
    (hd : tangentScalarExtensionEquiv.symm d - 1 ⊗ₜ f ∈ p.baseChange A) :
    tangentScalarExtensionEquiv.symm (mapValue phi d) - 1 ⊗ₜ f ∈ p.baseChange B := by
  have h := Submodule.map_mem_baseChange p phi.toLinearMap .id hd
  rwa [Submodule.map_id, ← LinearMap.rTensor_def, map_sub, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one, ← tangentScalarExtensionEquiv_symm_mapValue] at h

end Bialgebra

variable [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- Regard a point with values in `A` as one with values in the indexed copy of `A` carrying the
counit-induced `H`-algebra structure. -/
noncomputable def pointInCounitAlgebra
    (A : Type w) [CommRing A] [Algebra R A] :
    WithConv (H →ₐ[R] A) →*
      WithConv (H →ₐ[R] Bialgebra.CounitAlgebra R H A) :=
  AlgHom.mapValue
    (Bialgebra.CounitAlgebra.algEquivSelf R H A).symm.toAlgHom

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- Regarding a point as counit-algebra-valued does not change its values. -/
@[simp]
theorem pointInCounitAlgebra_apply
    (A : Type w) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) (h : H) :
    (pointInCounitAlgebra A g).ofConv h = g.ofConv h := by
  unfold pointInCounitAlgebra
  rw [AlgHom.mapValue_apply]
  simp only [AlgHom.comp_apply]
  exact Bialgebra.CounitAlgebra.algEquivSelf_symm_apply
    (R := R) (A := H) (B := A) (g.ofConv h)

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- Regarding a point as counit-algebra-valued is transporting it along
`Bialgebra.CounitAlgebra.pointsMulEquiv`. -/
theorem pointInCounitAlgebra_eq_pointsMulEquiv_symm
    (A : Type w) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) :
    pointInCounitAlgebra A g = (Bialgebra.CounitAlgebra.pointsMulEquiv R H A).symm g := by
  apply WithConv.ofConv_injective
  ext b
  simp only [pointInCounitAlgebra_apply, Bialgebra.CounitAlgebra.pointsMulEquiv_symm_apply]
  exact (Bialgebra.CounitAlgebra.algEquivSelf_symm_apply R H A _).symm

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- Extending a base-ring point along `Algebra.ofId R (CounitAlgebra R H R)` agrees with
`pointInCounitAlgebra`. -/
theorem mapValue_ofId_eq_pointInCounitAlgebra (g : WithConv (H →ₐ[R] R)) :
    AlgHom.mapValue (H := H) (Algebra.ofId R (Bialgebra.CounitAlgebra R H R)) g =
      pointInCounitAlgebra R g := by
  apply WithConv.ofConv_injective
  ext x
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
  simp [AlgHom.mapValue_apply]

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- The counit-indexed copy of a point commutes with any change of value algebra. -/
theorem pointInCounitAlgebra_mapValue {A : Type w} {B : Type x} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) :
    pointInCounitAlgebra B (AlgHom.mapValue φ g) =
      AlgHom.mapValue (Bialgebra.CounitAlgebra.mapAlgHom (R := R) (A := H) (B := A) (C := B) φ)
        (pointInCounitAlgebra A g) := by
  apply WithConv.ofConv_injective
  ext h
  simp only [pointInCounitAlgebra_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  exact (Bialgebra.CounitAlgebra.mapAlgHom_apply (R := R) (A := H) (B := A) (C := B) φ _).symm

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- Changing the value algebra of a point commutes with regarding it as a point valued in the
counit-indexed copy of that algebra. -/
@[simp]
theorem pointInCounitAlgebra_mapPoints
    {A B : CommAlgCat.{max u v} R} (phi : A ⟶ B)
    (g : HopfAlgebra.points (H := H) A) :
    pointInCounitAlgebra B (HopfAlgebra.mapPoints (H := H) phi g) =
      AlgHom.mapValue (Bialgebra.CounitAlgebra.mapAlgHom
        (R := R) (A := H) (B := A) (C := B) phi.hom)
        (pointInCounitAlgebra A g) := by
  rw [HopfAlgebra.mapPoints_apply, ← AlgHom.mapValue_apply]
  exact pointInCounitAlgebra_mapValue phi.hom g

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- Regarding a point as counit-algebra-valued commutes with restricting it along a bialgebra
morphism `φ : H →ₐc[R] L`. -/
theorem pointInCounitAlgebra_comp {L : Type x} [CommRing L] [HopfAlgebra R L]
    (A : Type w) [CommRing A] [Algebra R A] (φ : H →ₐc[R] L) (g : L →ₐ[R] A) :
    pointInCounitAlgebra (H := H) A (toConv (g.comp (φ : H →ₐ[R] L))) =
      BialgHom.mapDomain (A := Bialgebra.CounitAlgebra R H A) φ
        (pointInCounitAlgebra (H := L) A (toConv g)) := by
  erw [BialgHom.mapDomain_apply]
  apply WithConv.ofConv_injective
  ext h
  have h₁ := pointInCounitAlgebra_apply (H := H) A (toConv (g.comp (φ : H →ₐ[R] L))) h
  have h₂ := pointInCounitAlgebra_apply (H := L) A (toConv g) (φ h)
  exact h₁.trans h₂.symm

/-- The linear adjoint action on the scalar-extended cotangent dual, for value algebras
in an arbitrary universe. -/
noncomputable def adjointActionHom (A : CommAlgCat.{w} R) :
    HopfAlgebra.points (H := H) A →*
      GeneralLinear.scalarExtensionAutomorphisms
        (V := Module.Dual R (Bialgebra.CotangentSpace R H)) A :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv
    (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)).symm).toMonoidHom.comp
      ((adRepresentation A).asGroupHom.comp (pointInCounitAlgebra A))

/-- The adjoint action as a morphism between group objects in a common universe. -/
noncomputable def adjointAction (A : CommAlgCat.{max u v w} R) :
    HopfAlgebra.points (H := H) A ⟶
      GeneralLinear.scalarExtensionAutomorphisms
        (V := Module.Dual R (Bialgebra.CotangentSpace R H)) A :=
  GrpCat.ofHom (adjointActionHom A)

/-- The underlying homomorphism of the categorical adjoint action is the adjoint
homomorphism on points. This form also simplifies the action applied to a point. -/
@[simp]
theorem hom_adjointAction (A : CommAlgCat.{max u v w} R) :
    CategoryTheory.ConcreteCategory.hom (adjointAction (H := H) A) = adjointActionHom A := by
  unfold adjointAction
  rfl

/-- The transported adjoint action is conjugation of the coefficient-valued adjoint operator by
the tangent scalar-extension equivalence. -/
theorem adjointAction_apply
    (A : CommAlgCat.{max u v w} R) (g : HopfAlgebra.points (H := H) A) :
    adjointAction A g =
      LinearMap.GeneralLinearGroup.congrLinearEquiv
        (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)).symm
        ((adRepresentation A).asGroupHom (pointInCounitAlgebra A g)) := by
  unfold adjointAction adjointActionHom
  rfl

/-- Transporting the fixed-module adjoint action to coefficient-valued derivations recovers
convolution conjugation. -/
@[simp]
theorem tangentScalarExtensionEquiv_adjointActionHom
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A)
    (x : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := R) (A := H) (B := A)
        ((adjointActionHom A g).val x) =
      adDerivation A (pointInCounitAlgebra A g)
        (tangentScalarExtensionEquiv (R := R) (A := H) (B := A) x) := by
  unfold adjointActionHom
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply]
  simp only [LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.trans_apply]
  rw [(tangentScalarExtensionEquiv (R := R) (A := H) (B := A)).apply_symm_apply]
  have h := DFunLike.congr_fun
    (Representation.asGroupHom_apply (adRepresentation A) (pointInCounitAlgebra A g))
    (tangentScalarExtensionEquiv (R := R) (A := H) (B := A) x)
  simpa only [LinearEquiv.symm_symm, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    adRepresentation_apply] using h

/-- The tangent action commutes with coefficient maps between algebras in different universes. -/
theorem rTensor_adjointActionHom {A : CommAlgCat.{w} R} {B : CommAlgCat.{x} R}
    (φ : A →ₐ[R] B) (g : HopfAlgebra.points (H := H) A)
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    φ.toLinearMap.rTensor _ ((adjointActionHom A g).val z) =
      (adjointActionHom B (AlgHom.mapValue φ g)).val (φ.toLinearMap.rTensor _ z) := by
  apply (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).injective
  rw [← mapValue_tangentScalarExtensionEquiv, tangentScalarExtensionEquiv_adjointActionHom,
    tangentScalarExtensionEquiv_adjointActionHom, ← mapValue_tangentScalarExtensionEquiv,
    pointInCounitAlgebra_mapValue, mapValue_adDerivation]

private theorem adjointAction_naturality
    {A B : CommAlgCat.{max u v} R} (phi : A ⟶ B)
    (g : HopfAlgebra.points (H := H) A) :
    GeneralLinear.mapScalarExtensionAutomorphisms
        (V := Module.Dual R (Bialgebra.CotangentSpace R H)) phi (adjointAction A g) =
      adjointAction B (HopfAlgebra.mapPoints (H := H) phi g) := by
  symm
  apply GeneralLinear.eq_mapScalarExtensionAutomorphisms_of_apply_scalarExtensionMap_eq
  intro x
  rw [GeneralLinear.scalarExtensionMap_eq_map, ← LinearMap.rTensor_def]
  rw [HopfAlgebra.mapPoints_apply, ← AlgHom.mapValue_apply]
  simp only [hom_adjointAction]
  exact (rTensor_adjointActionHom phi.hom g x).symm

/-- The adjoint action on the base Lie algebra, expressed as a natural point representation on
the dual of the augmentation cotangent space. -/
noncomputable def adjointPointRepresentation :
    HopfAlgebra.PointRepresentation (R := R) (H := H)
      (V := Module.Dual R (Bialgebra.CotangentSpace R H)) where
  app A := adjointAction A ≫
    eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
      (V := Module.Dual R (Bialgebra.CotangentSpace R H)) A).symm
  naturality A B phi := by
    -- The functor object is definitionally the concrete scalar-extension automorphism group,
    -- but that equality is opaque; no rewrite lemma exposes this natural-transformation field.
    change
      HopfAlgebra.mapPoints (H := H) phi ≫ adjointAction B ≫
          eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
            (V := Module.Dual R (Bialgebra.CotangentSpace R H)) B).symm =
        adjointAction A ≫
          eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
            (V := Module.Dual R (Bialgebra.CotangentSpace R H)) A).symm ≫
          (GeneralLinear.scalarExtensionAutomorphismsFunctor
            (V := Module.Dual R (Bialgebra.CotangentSpace R H))).map phi
    have hraw :
        HopfAlgebra.mapPoints (H := H) phi ≫ adjointAction B =
          adjointAction A ≫
            GeneralLinear.mapScalarExtensionAutomorphisms
              (V := Module.Dual R (Bialgebra.CotangentSpace R H)) phi := by
      apply GrpCat.ext
      intro g
      exact (adjointAction_naturality phi g).symm
    rw [GeneralLinear.scalarExtensionAutomorphismsFunctor_map]
    rw [← Category.assoc, hraw]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The concrete action of the adjoint point representation is the transported convolution
adjoint action. -/
@[simp]
theorem adjointPointRepresentation_action
    (A : CommAlgCat.{max u v} R) (g : HopfAlgebra.points (H := H) A) :
    (adjointPointRepresentation (R := R) (H := H)).action A g = adjointAction A g := by
  rw [HopfAlgebra.PointRepresentation.action_def]
  unfold adjointPointRepresentation
  -- The concrete action inserts and then removes the functor object's equality transport.
  change
    ((adjointAction A ≫
      eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
        (V := Module.Dual R (Bialgebra.CotangentSpace R H)) A).symm) ≫
      eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
        (V := Module.Dual R (Bialgebra.CotangentSpace R H)) A)) g = adjointAction A g
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The adjoint comodule on the dual of the augmentation cotangent space. -/
@[irreducible]
noncomputable def adjointComodule :
    Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
  HopfAlgebra.PointRepresentation.toComodule (adjointPointRepresentation (R := R) (H := H))

/-- The adjoint coaction is the flipped action of the universal point. -/
@[simp]
theorem adjointComodule_coact_apply
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (adjointComodule (R := R) (H := H)).coact x =
      TensorProduct.comm R H (Module.Dual R (Bialgebra.CotangentSpace R H))
        (TensorProduct.map ULift.algEquiv.toLinearMap LinearMap.id
          (((adjointPointRepresentation (R := R) (H := H)).action
            (CommAlgCat.of R (ULift.{max u v} H))
            (toConv ULift.algEquiv.symm.toAlgHom)).val (1 ⊗ₜ[R] x))) := by
  unfold adjointComodule
  exact HopfAlgebra.PointRepresentation.toComodule_coact_apply _ x

/-- The point action of the adjoint comodule agrees with the adjoint action on scalar
extensions of the cotangent dual. -/
theorem adjointComodule_endOfPoint_eq_adjointActionHom
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A)
    (x : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (letI := adjointComodule (R := R) (H := H)
     Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv x) =
      (adjointActionHom A g).val x := by
  let V := Module.Dual R (Bialgebra.CotangentSpace R H)
  let : Comodule R H V := adjointComodule
  -- Evaluate at the lifted universal point, where the categorical action is available.
  let U := CommAlgCat.of R (ULift.{u} H)
  let p : HopfAlgebra.points (H := H) U := toConv ULift.algEquiv.symm.toAlgHom
  let φ : U →ₐ[R] A := g.ofConv.comp ULift.algEquiv.toAlgHom
  have hφ : φ.comp p.ofConv = g.ofConv := by ext h; rfl
  have hpoint : AlgHom.mapValue φ p = g := by rw [AlgHom.mapValue_apply, hφ, toConv_ofConv]
  have huniv := HopfAlgebra.PointRepresentation.ofComodule_action_val_eq_endOfPoint
    (adjointComodule (R := R) (H := H)) U p
  have hrecover : HopfAlgebra.PointRepresentation.ofComodule (adjointComodule (R := R) (H := H)) =
      adjointPointRepresentation := by
    unfold adjointComodule
    exact HopfAlgebra.PointRepresentation.ofComodule_toComodule _
  rw [hrecover, adjointPointRepresentation_action, hom_adjointAction] at huniv
  suffices he : Comodule.endOfPoint V g.ofConv = (adjointActionHom A g).val by
    exact LinearMap.congr_fun he x
  apply TensorProduct.AlgebraTensorModule.ext
  intro a v
  -- Naturality along φ transports both actions to A on tensors of the form 1 ⊗ v.
  have hco := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint V φ p.ofConv) (1 ⊗ₜ[R] v)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hφ, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one] at hco
  have had := rTensor_adjointActionHom φ p (1 ⊗ₜ[R] v)
  rw [hpoint, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at had
  rw [← huniv] at hco
  have hone := hco.symm.trans had
  -- Extend from 1 ⊗ v to a ⊗ v by A-linearity.
  have ht : a ⊗ₜ[R] v = a • ((1 : A) ⊗ₜ[R] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht, (Comodule.endOfPoint V g.ofConv).map_smul, ((adjointActionHom A g).val).map_smul, hone]

/-- A point acts on the corestricted adjoint comodule by the adjoint action of its
precomposition with the bialgebra morphism. -/
theorem adjointComodule_endOfPoint_corestrict_eq_adjointActionHom
    {L : Type x} [CommSemiring L] [Bialgebra R L] (φ : H →ₐc[R] L)
    (A : CommAlgCat.{w} R) (g : L →ₐ[R] A)
    (z : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (letI := adjointComodule (R := R) (H := H)
     letI := Comodule.Corestrict (M := Module.Dual R (Bialgebra.CotangentSpace R H)) φ.toCoalgHom
     Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g z) =
      (adjointActionHom A (toConv (g.comp φ.toAlgHom))).val z := by
  let := adjointComodule (R := R) (H := H)
  rw [Comodule.endOfPoint_corestrict φ, adjointComodule_endOfPoint_eq_adjointActionHom]

/-- The point action of the adjoint comodule is convolution conjugation after the canonical
scalar-extension identification of tangent vectors. -/
theorem tangentScalarExtensionEquiv_adjointComodule_endOfPoint
    (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (H := H) A)
    (x : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    tangentScalarExtensionEquiv (R := R) (A := H) (B := A)
        (letI := adjointComodule (R := R) (H := H)
         Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv x) =
      adDerivation A (pointInCounitAlgebra A g)
        (tangentScalarExtensionEquiv (R := R) (A := H) (B := A) x) := by
  rw [adjointComodule_endOfPoint_eq_adjointActionHom, tangentScalarExtensionEquiv_adjointActionHom]

/-- The adjoint action of a point of `G(A)` on tangent vectors is its action on the scalar extension
of the adjoint comodule. This is
`Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint`, with the point transported
along `Bialgebra.CounitAlgebra.pointsMulEquiv` as in the gauge action. -/
theorem adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv
    {A : Type w} [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
    (x : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    adDerivation A ((Bialgebra.CounitAlgebra.pointsMulEquiv R H A).symm g)
        (tangentScalarExtensionEquiv (R := R) (A := H) (B := A) x) =
      tangentScalarExtensionEquiv (R := R) (A := H) (B := A)
        (letI := adjointComodule (R := R) (H := H)
         Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv x) := by
  rw [← pointInCounitAlgebra_eq_pointsMulEquiv_symm]
  exact (tangentScalarExtensionEquiv_adjointComodule_endOfPoint (.of R A) g x).symm

/-- **A commutative group acts trivially on its Lie algebra.** If the coordinate Hopf algebra is
cocommutative, each point acts on the scalar extension of the adjoint comodule as the identity. -/
theorem _root_.AlgHom.adjointComodule_endOfPoint_eq_self_of_isCocomm
    [_root_.Coalgebra.IsCocomm R H] {A : Type w} [CommRing A] [Algebra R A] (g : H →ₐ[R] A)
    (x : A ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (letI := adjointComodule (R := R) (H := H)
     Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g x) = x :=
  (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)).injective <| by
    rw [← ofConv_toConv g,
      tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of R A),
      adDerivation_eq_self_of_isCocomm]

attribute [local instance] adjointComodule in
/-- A commutative affine group acts trivially on its Lie algebra. -/
@[simp]
theorem _root_.WithConv.basePointsRepresentation_adjointComodule_of_isCocomm
    [_root_.Coalgebra.IsCocomm R H] (g : WithConv (H →ₐ[R] R)) :
    Comodule.basePointsRepresentation (H := H)
      (Module.Dual R (Bialgebra.CotangentSpace R H)) g = LinearMap.id := by
  ext x
  rw [Comodule.basePointsRepresentation_apply,
    AlgHom.adjointComodule_endOfPoint_eq_self_of_isCocomm]
  simp

/-- **The adjoint coaction of a commutative group is trivial.** If the coordinate Hopf algebra is
cocommutative, every vector of the Lie algebra is fixed by the adjoint comodule. -/
theorem coact_adjointComodule_eq_tmul_one_of_isCocomm [_root_.Coalgebra.IsCocomm R H]
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    (adjointComodule (R := R) (H := H)).coact x = x ⊗ₜ[R] 1 := by
  let := adjointComodule (R := R) (H := H)
  -- The universal point of the group detects the fixed vectors, and it acts trivially.
  exact Comodule.mem_fixedSubcomodule.mp <| Comodule.mem_fixedSubcomodule_iff_endOfPoint_id.mpr <|
    (AlgHom.id R H).adjointComodule_endOfPoint_eq_self_of_isCocomm _

/-- The coordinate Hopf-algebra morphism opposite to the adjoint representation in a basis
indexed by `Fin n`. -/
noncomputable def adjointCoordinateBialgHom {n : ℕ}
    (b : Module.Basis (Fin n) R (Module.Dual R (Bialgebra.CotangentSpace R H))) :
    GeneralLinear.coordinateHopfAlgebra R n →ₐc[R] H := by
  letI := adjointComodule (R := R) (H := H)
  exact Comodule.coordinateBialgHom b

/-- In the basis `b`, `adjointCoordinateBialgHom` is `Comodule.coordinateBialgHom` for
`adjointComodule`. -/
theorem adjointCoordinateBialgHom_def {n : ℕ}
    (b : Module.Basis (Fin n) R (Module.Dual R (Bialgebra.CotangentSpace R H))) :
    adjointCoordinateBialgHom b =
      (letI := adjointComodule (R := R) (H := H)
       Comodule.coordinateBialgHom b) := by
  rfl

/-- The adjoint coordinate morphism sends a generic matrix entry to the corresponding matrix
coefficient of the adjoint comodule. -/
@[simp]
theorem adjointCoordinateBialgHom_X {n : ℕ}
    (b : Module.Basis (Fin n) R (Module.Dual R (Bialgebra.CotangentSpace R H)))
    (i j : Fin n) :
    adjointCoordinateBialgHom b
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n
          (GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      (let _ : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
          adjointComodule (R := R) (H := H)
       Comodule.coefficientMatrix (C := H) b i j) := by
  let : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  unfold adjointCoordinateBialgHom
  exact Comodule.coordinateBialgHom_X b i j

/-- The adjoint coordinate morphism sends an antipode generator to the antipode of the
corresponding matrix coefficient. -/
@[simp]
theorem adjointCoordinateBialgHom_antipode_X {n : ℕ}
    (b : Module.Basis (Fin n) R (Module.Dual R (Bialgebra.CotangentSpace R H)))
    (i j : Fin n) :
    adjointCoordinateBialgHom b
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv R n
          ((GeneralLinear.localizedGenericMatrix R n)⁻¹ i j)) =
      (let _ : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
          adjointComodule (R := R) (H := H)
       HopfAlgebra.antipode R (Comodule.coefficientMatrix (C := H) b i j)) := by
  let : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  unfold adjointCoordinateBialgHom
  exact Comodule.coordinateBialgHom_antipode_X b i j

end Derivation
