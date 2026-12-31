/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FreeModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.CoordinateBaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.Group.Prod
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv

/-!
# The product of the general linear group of a finite free module with `𝔾_m`

Let `V` be a finite free module over a commutative ring `R`. This file constructs the affine group
scheme `GL(V) × 𝔾_m`, whose points over a commutative `R`-algebra `A` are the pairs `(g, c)` of an
`A`-linear automorphism `g` of `A ⊗[R] V` and a unit `c` of `A`. It is the ambient group of the
similitude groups of forms on `V`, which consist of pairs `(g, c)` such that `g` multiplies the form
by `c`.

The comparisons with `GL(V)` in `TauCeti.GeneralLinear.FreeModule` extend to the product: a basis of
`V` identifies it with `GLₙ × 𝔾_m` (`TauCeti.ConstantFormSimilitude.ambientHopfAlgebra`), a linear
equivalence `V ≃ V'` acts by conjugation on the first component, and the base change along `R → K`
is `GL(K ⊗[R] V) × 𝔾_m`. All of them preserve the unit.

## Main declarations

* `TauCeti.GeneralLinear.FreeModule.ProdGm.coordinateHopfAlgebra` and
  `TauCeti.GeneralLinear.FreeModule.ProdGm.groupScheme`: the group scheme `GL(V) × 𝔾_m`, with the
  coordinate morphisms `inl` and `inr` of the two projections.
* `TauCeti.GeneralLinear.FreeModule.ProdGm.tensorProductIsoCoordinateHopfAlgebra`: the presentation
  of the coordinate Hopf algebra as a tensor product, under which `inl` and `inr` are the inclusions
  of the two factors.
* `TauCeti.GeneralLinear.FreeModule.ProdGm.isLimitGroupSchemeFan`: the universal property of the
  product, in group schemes over `Spec R`.
* `TauCeti.GeneralLinear.FreeModule.ProdGm.pointsMulEquiv`: its points.
* `TauCeti.GeneralLinear.FreeModule.ProdGm.isoOfBasis`,
  `TauCeti.GeneralLinear.FreeModule.ProdGm.congr` and
  `TauCeti.GeneralLinear.FreeModule.ProdGm.baseChangeIso`: the three comparisons, each with its
  value on points and its compatibility with `inl` and `inr`, and their versions
  `groupSchemeIsoOfBasis`, `groupSchemeCongr` and `groupSchemeBaseChangeIso` for group schemes.
-/

public section

open CategoryTheory Limits TensorProduct WithConv
open scoped LaurentPolynomial

namespace TauCeti.GeneralLinear.FreeModule.ProdGm

universe u v v' v'' w t

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  {V' : Type v'} [AddCommGroup V'] [Module R V']

/-! ### The points of `GLₙ × 𝔾_m` through a basis -/

section Basis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- **The points of `GLₙ × 𝔾_m` through a basis of `V`**: a pair of a matrix and a unit is sent to
the pair of the automorphism of `A ⊗[R] V` with this matrix in the basis `b.baseChange A` and the
unit. -/
noncomputable def pointsMulEquivOfBasis (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
        (CommAlgCat.of R A) ≃* ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ :=
  (ConstantFormSimilitude.ambientPointsMulEquiv R n A).trans
    ((b.baseChange A).matrixLinearEquiv.prodCongr (.refl Aˣ))

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The automorphism of a point of `GLₙ × 𝔾_m` is the action of its matrix through the basis. -/
@[simp↓]
theorem pointsMulEquivOfBasis_fst (p : HopfAlgebra.points (R := R)
      (H := ConstantFormSimilitude.ambientHopfAlgebra R n) (CommAlgCat.of R A)) :
    (pointsMulEquivOfBasis b A p).1 =
      (b.baseChange A).matrixLinearEquiv
        (ConstantFormSimilitude.ambientPointsMulEquiv R n A p).1 := by
  rw [pointsMulEquivOfBasis, MulEquiv.trans_apply, MulEquiv.prodCongr_apply]

/-- The unit of a point of `GLₙ × 𝔾_m`, read through a basis. -/
@[simp↓]
theorem pointsMulEquivOfBasis_snd (p : HopfAlgebra.points (R := R)
      (H := ConstantFormSimilitude.ambientHopfAlgebra R n) (CommAlgCat.of R A)) :
    (pointsMulEquivOfBasis b A p).2 = (ConstantFormSimilitude.ambientPointsMulEquiv R n A p).2 := by
  rw [pointsMulEquivOfBasis, MulEquiv.trans_apply, MulEquiv.prodCongr_apply, MulEquiv.refl_apply]

/-- **The points of `GLₙ × 𝔾_m` through a basis are natural in the value algebra**: the image of a
point along `φ : A →ₐ[R] B` extends its automorphism, and its unit is the image of the unit. -/
theorem pointsMulEquivOfBasis_mapValue {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    (∀ x, (pointsMulEquivOfBasis b B (AlgHom.mapValue
        (H := ConstantFormSimilitude.ambientHopfAlgebra R n) φ p)).1
          (φ.toLinearMap.rTensor V x) =
        φ.toLinearMap.rTensor V ((pointsMulEquivOfBasis b A p).1 x)) ∧
      (pointsMulEquivOfBasis b B (AlgHom.mapValue
        (H := ConstantFormSimilitude.ambientHopfAlgebra R n) φ p)).2 =
        Units.map (φ : A →* B) (pointsMulEquivOfBasis b A p).2 := by
  rw [pointsMulEquivOfBasis_fst, pointsMulEquivOfBasis_fst, pointsMulEquivOfBasis_snd,
    pointsMulEquivOfBasis_snd, ConstantFormSimilitude.ambientPointsMulEquiv_mapValue]
  exact ⟨fun x ↦ (b.rTensor_matrixLinearEquiv_baseChange φ _ x).symm, rfl⟩

end Basis

/-! ### The group `GL(V) × 𝔾_m` -/

variable [Module.Free R V] [Module.Finite R V] [Module.Free R V'] [Module.Finite R V']

variable (R V) in
/-- **The coordinate Hopf algebra `O(GL(V)) ⊗[R] R[T;T⁻¹]`** of `GL(V) × 𝔾_m`. -/
noncomputable def coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R (FreeModule.coordinateHopfAlgebra R V ⊗[R] R[T;T⁻¹])

variable (R V) in
/-- **The group scheme `GL(V) × 𝔾_m`** of a finite free module. -/
noncomputable abbrev groupScheme : Grp (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op (coordinateHopfAlgebra R V))

variable (R V) in
/-- The coordinate morphism `x ↦ x ⊗ 1` of the projection `GL(V) × 𝔾_m → GL(V)`. On points it is
`(g, c) ↦ g` (`pointsMulEquiv_fst`). -/
noncomputable def inl : FreeModule.coordinateHopfAlgebra R V ⟶ coordinateHopfAlgebra R V :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.includeLeft (R := R) (H₂ := R[T;T⁻¹]))

variable (R V) in
/-- The coordinate morphism `y ↦ 1 ⊗ y` of the projection `GL(V) × 𝔾_m → 𝔾_m`. On points it is
`(g, c) ↦ c` (`pointsMulEquiv_snd`). -/
noncomputable def inr : _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ coordinateHopfAlgebra R V :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.includeRight (R := R)
    (H₁ := FreeModule.coordinateHopfAlgebra R V) (H₂ := R[T;T⁻¹]))

variable (R V) in
/-- The coordinate Hopf algebra of `GL(V) × 𝔾_m`, presented as a tensor product. -/
noncomputable def tensorProductIsoCoordinateHopfAlgebra :
    _root_.CommHopfAlgCat.of R (FreeModule.coordinateHopfAlgebra R V ⊗[R] R[T;T⁻¹]) ≅
      coordinateHopfAlgebra R V :=
  Iso.refl _

variable (R V) in
/-- On the left tensor factor `tensorProductIsoCoordinateHopfAlgebra` is `inl`. -/
@[reassoc (attr := simp)]
theorem includeLeft_comp_tensorProductIsoCoordinateHopfAlgebra_hom :
    CommHopfAlgCat.includeLeft (FreeModule.coordinateHopfAlgebra R V) (.of R R[T;T⁻¹]) ≫
      (tensorProductIsoCoordinateHopfAlgebra R V).hom = inl R V :=
  -- The isomorphism is an identity, and `inl` is `includeLeft` by definition.
  Category.comp_id _

variable (R V) in
/-- On the right tensor factor `tensorProductIsoCoordinateHopfAlgebra` is `inr`. -/
@[reassoc (attr := simp)]
theorem includeRight_comp_tensorProductIsoCoordinateHopfAlgebra_hom :
    CommHopfAlgCat.includeRight (FreeModule.coordinateHopfAlgebra R V) (.of R R[T;T⁻¹]) ≫
      (tensorProductIsoCoordinateHopfAlgebra R V).hom = inr R V :=
  -- The isomorphism is an identity, and `inr` is `includeRight` by definition.
  Category.comp_id _

variable (R V) in
/-- The algebra map out of the tensor product of the coordinate algebras of the factors induced by
`inl` and `inr` is bijective: it is the identity. -/
private theorem bijective_lift_inl_inr :
    Function.Bijective (Algebra.TensorProduct.lift (inl R V).hom.toAlgHom (inr R V).hom.toAlgHom
      fun _ _ ↦ .all _ _) := by
  have h₁ : (inl R V).hom.toAlgHom = Algebra.TensorProduct.includeLeft :=
    Bialgebra.TensorProduct.includeLeft_toAlgHom
  have h₂ : (inr R V).hom.toAlgHom = Algebra.TensorProduct.includeRight :=
    Bialgebra.TensorProduct.includeRight_toAlgHom
  simp only [h₁, h₂]
  exact (congrArg (fun f : _ →ₐ[R] _ ↦ Function.Bijective f)
    Algebra.TensorProduct.lift_includeLeft_includeRight).mpr Function.bijective_id

variable (R V) in
/-- **The universal property of `GL(V) × 𝔾_m`**: with its projections to `GL(V)` and `𝔾_m`, it is
their product in the category of group schemes over `Spec R`. -/
noncomputable def isLimitGroupSchemeFan :
    IsLimit (BinaryFan.mk
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (inl R V).op)
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (inr R V).op)) :=
  have := isIso_lift_hopfSpec_map (inl R V) (inr R V) (bijective_lift_inl_inr R V)
  (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _).ofIsoLimit
    (BinaryFan.ext (asIso (CartesianMonoidalCategory.lift
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (inl R V).op)
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (inr R V).op)))
      (CartesianMonoidalCategory.lift_fst _ _).symm
      (CartesianMonoidalCategory.lift_snd _ _).symm).symm

variable (R V) in
/-- **The points of `GL(V) × 𝔾_m`** over a commutative `R`-algebra `A` are the pairs of an
`A`-linear automorphism of `A ⊗[R] V` and a unit of `A`. -/
noncomputable def pointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ :=
  (AffineGroup.Product.pointsMulEquiv (H₁ := FreeModule.coordinateHopfAlgebra R V)
    (H₂ := R[T;T⁻¹]) (A := A)).trans
    ((FreeModule.pointsMulEquiv R V A).prodCongr MultiplicativeGroup.pointsMulEquiv)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- A point of `GL(V) × 𝔾_m` corresponds to the pair of its restrictions to the two factors. -/
private theorem pointsMulEquiv_apply
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    pointsMulEquiv R V A p =
      (FreeModule.pointsMulEquiv R V A (BialgHom.mapDomain (inl R V).hom p),
        MultiplicativeGroup.pointsMulEquiv (BialgHom.mapDomain (inr R V).hom p)) := by
  rw [pointsMulEquiv]
  -- `coordinateHopfAlgebra R V` is by definition the tensor product of the coordinate algebras of
  -- the factors, and `inl` and `inr` are its two inclusions.
  exact (congrArg (MulEquiv.prodCongr _ _) (AffineGroup.Product.pointsMulEquiv_apply p)).trans
    (MulEquiv.prodCongr_apply _ _ _)

/-- The automorphism of a point of `GL(V) × 𝔾_m` is that of its projection to `GL(V)`. -/
@[simp↓]
theorem pointsMulEquiv_fst
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (pointsMulEquiv R V A p).1 = FreeModule.pointsMulEquiv R V A
      (toConv (p.ofConv.comp ((inl R V).hom :
        FreeModule.coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V))) := by
  rw [pointsMulEquiv_apply, BialgHom.mapDomain_apply]

/-- The unit of a point of `GL(V) × 𝔾_m` is that of its projection to `𝔾_m`. -/
@[simp↓]
theorem pointsMulEquiv_snd
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (pointsMulEquiv R V A p).2 = MultiplicativeGroup.pointsMulEquiv
      (toConv (p.ofConv.comp ((inr R V).hom : R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra R V))) := by
  rw [pointsMulEquiv_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]

/-- **The points of `GL(V) × 𝔾_m` are natural in the value algebra**: the image of a point along
`φ : A →ₐ[R] B` extends its automorphism, and its unit is the image of the unit. -/
theorem pointsMulEquiv_mapValue {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (∀ x, (pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)).1
          (φ.toLinearMap.rTensor V x) =
        φ.toLinearMap.rTensor V ((pointsMulEquiv R V A p).1 x)) ∧
      (pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)).2 =
        Units.map (φ : A →* B) (pointsMulEquiv R V A p).2 := by
  have h := FreeModule.pointsMulEquiv_mapValue_rTensor φ (toConv (p.ofConv.comp
    ((inl R V).hom : FreeModule.coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V)))
  have h' := MultiplicativeGroup.pointsMulEquiv_mapValue φ (toConv (p.ofConv.comp
    ((inr R V).hom : R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra R V)))
  rw [AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc] at h h'
  rw [pointsMulEquiv_fst, pointsMulEquiv_fst, pointsMulEquiv_snd, pointsMulEquiv_snd,
    AlgHom.mapValue_apply, ofConv_toConv]
  exact ⟨h, h'⟩

end Points

/-! ### Comparison with `GLₙ × 𝔾_m` -/

section IsoOfBasis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- Points of `GL(V) × 𝔾_m` and of `GLₙ × 𝔾_m` with the same pair still have the same pair after
changing the value algebra. -/
private theorem pointsMulEquivOfBasis_mapValue_congr {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
      (CommAlgCat.of R A))
    (h : pointsMulEquiv R V A x = pointsMulEquivOfBasis b A y) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ x) =
      pointsMulEquivOfBasis b B (AlgHom.mapValue
        (H := ConstantFormSimilitude.ambientHopfAlgebra R n) φ y) :=
  LinearEquiv.prod_eq_of_forall_apply_rTensor (pointsMulEquiv_mapValue φ x)
    (h ▸ pointsMulEquivOfBasis_mapValue b φ y)

/-- **`GL(V) × 𝔾_m` in a basis.** For every basis `b` of `V`, the coordinate Hopf algebra of
`GLₙ × 𝔾_m` is isomorphic to that of `GL(V) × 𝔾_m`. The isomorphism matches the points with the same
action on `A ⊗[R] V` and the same unit (`pointsMulEquivOfBasis_comp_isoOfBasis_hom`). -/
noncomputable def isoOfBasis :
    ConstantFormSimilitude.ambientHopfAlgebra R n ≅ coordinateHopfAlgebra R V :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ)
    (fun A ↦ pointsMulEquiv R V A) (fun A ↦ pointsMulEquivOfBasis b A)
    fun φ ↦ pointsMulEquivOfBasis_mapValue_congr b φ.hom

/-- **The comparison with `GLₙ × 𝔾_m` preserves the action on `A ⊗[R] V` and the unit.** -/
@[simp]
theorem pointsMulEquivOfBasis_comp_isoOfBasis_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    pointsMulEquivOfBasis b A (toConv (p.ofConv.comp ((isoOfBasis b).hom.hom :
        ConstantFormSimilitude.ambientHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R V))) =
      pointsMulEquiv R V A p := by
  unfold isoOfBasis
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ ↦ pointsMulEquivOfBasis_mapValue_congr b φ.hom) (pointsMulEquiv R V A)
    (pointsMulEquivOfBasis b A) (fun _ φ ↦ pointsMulEquivOfBasis_mapValue_congr b φ) p

/-- **The point of `GL(V) × 𝔾_m` induced by a matrix and a unit**: through the basis `b`, a point of
`GLₙ × 𝔾_m` induces the point of `GL(V) × 𝔾_m` with the same action on `A ⊗[R] V` and the same
unit. -/
@[simp]
theorem pointsMulEquiv_comp_isoOfBasis_inv (A : Type w) [CommRing A] [Algebra R A]
    (x : HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    pointsMulEquiv R V A (toConv (x.ofConv.comp ((isoOfBasis b).inv.hom :
        coordinateHopfAlgebra R V →ₐ[R] ConstantFormSimilitude.ambientHopfAlgebra R n))) =
      pointsMulEquivOfBasis b A x :=
  (pointsMulEquivOfBasis_comp_isoOfBasis_hom b A _).symm.trans
    (congrArg _ (CommHopfAlgCat.toConv_comp_inv_comp_hom (isoOfBasis b) x))

/-- The comparison with `GLₙ × 𝔾_m` is compatible with the projections to `GL(V)` and `GLₙ`. -/
@[reassoc (attr := simp)]
theorem inl_comp_isoOfBasis_hom :
    ConstantFormSimilitude.inl R n ≫ (isoOfBasis b).hom =
      (FreeModule.isoOfBasis b).hom ≫ inl R V :=
  CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ GeneralLinear.pointsMulEquivOfBasis b A)
    (fun A ↦ (GeneralLinear.pointsMulEquivOfBasis b A).injective) fun A p ↦ by
      have h := congrArg Prod.fst (pointsMulEquivOfBasis_comp_isoOfBasis_hom b A p)
      rw [pointsMulEquivOfBasis_fst, ConstantFormSimilitude.ambientPointsMulEquiv_apply,
        BialgHom.mapDomain_apply, pointsMulEquiv_fst] at h
      rw [CommHopfAlgCat.toConv_comp_comp_hom, CommHopfAlgCat.toConv_comp_comp_hom,
        FreeModule.pointsMulEquivOfBasis_comp_isoOfBasis_hom,
        GeneralLinear.pointsMulEquivOfBasis_apply]
      exact h

/-- The comparison with `GLₙ × 𝔾_m` is compatible with the projections to `𝔾_m`. -/
@[reassoc (attr := simp)]
theorem inr_comp_isoOfBasis_hom :
    ConstantFormSimilitude.inr R n ≫ (isoOfBasis b).hom = inr R V :=
  CommHopfAlgCat.hom_ext_of_apply_points (fun _ ↦ MultiplicativeGroup.pointsMulEquiv)
    (fun _ ↦ MultiplicativeGroup.pointsMulEquiv.injective) fun A p ↦ by
      have h := congrArg Prod.snd (pointsMulEquivOfBasis_comp_isoOfBasis_hom b A p)
      rw [pointsMulEquivOfBasis_snd, ConstantFormSimilitude.ambientPointsMulEquiv_apply,
        BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, pointsMulEquiv_snd] at h
      rw [CommHopfAlgCat.toConv_comp_comp_hom]
      exact h

/-- **`GL(V) × 𝔾_m` is the matrix group scheme `GLₙ × 𝔾_m` through every basis** `b` of `V`. -/
noncomputable def groupSchemeIsoOfBasis :
    groupScheme R V ≅ (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op (ConstantFormSimilitude.ambientHopfAlgebra R n)) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis b).op

/-- The comparison of group schemes is the spectrum of the comparison of coordinate algebras. -/
theorem groupSchemeIsoOfBasis_def :
    groupSchemeIsoOfBasis b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis b).op :=
  (rfl)

end IsoOfBasis

/-! ### Transport along linear equivalences -/

section Congr

variable (e : V ≃ₗ[R] V')

/-- The points of `GL(V) × 𝔾_m`, with the automorphism conjugated by `e`. -/
private noncomputable def congrPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V') ≃ₗ[A] (A ⊗[R] V')) × Aˣ :=
  (pointsMulEquiv R V A).trans
    ((LinearEquiv.autCongr (e.baseChange R A V V')).prodCongr (.refl Aˣ))

omit [Module.Free R V'] [Module.Finite R V'] in
private theorem congrPointsMulEquiv_apply (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    congrPointsMulEquiv e A p =
      Prod.map (LinearEquiv.autCongr (e.baseChange R A V V')) id (pointsMulEquiv R V A p) := by
  rw [congrPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.prodCongr_apply, MulEquiv.refl_apply,
    Prod.map_apply', id_eq]

/-- Points of `GL(V') × 𝔾_m` and of `GL(V) × 𝔾_m` whose pairs correspond under conjugation by `e`
still have this property after changing the value algebra. -/
private theorem pointsMulEquiv_mapValue_congr {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V') (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (h : pointsMulEquiv R V' A x = congrPointsMulEquiv e A y) :
    pointsMulEquiv R V' B (AlgHom.mapValue (H := coordinateHopfAlgebra R V') φ x) =
      congrPointsMulEquiv e B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ y) := by
  rw [congrPointsMulEquiv_apply] at h ⊢
  refine LinearEquiv.prod_eq_of_forall_apply_rTensor (pointsMulEquiv_mapValue φ x) ?_
  rw [h]
  exact ⟨LinearEquiv.autCongr_baseChange_apply_rTensor e (pointsMulEquiv_mapValue φ y).1,
    (pointsMulEquiv_mapValue φ y).2⟩

/-- **Transport of `GL(V) × 𝔾_m` along a linear equivalence** `V ≃ V'`, on coordinate Hopf algebras.
On points it is conjugation on the first component and the identity on the unit
(`prodMap_autCongr_pointsMulEquiv_comp_congr_hom`). -/
noncomputable def congr : coordinateHopfAlgebra R V ≅ coordinateHopfAlgebra R V' :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ ((A ⊗[R] V') ≃ₗ[A] (A ⊗[R] V')) × Aˣ)
    (fun A ↦ pointsMulEquiv R V' A) (fun A ↦ congrPointsMulEquiv e A)
    fun φ ↦ pointsMulEquiv_mapValue_congr e φ.hom

/-- **Transport along a linear equivalence is conjugation on points**: a point `(g, c)` of
`GL(V') × 𝔾_m` is `(e g₀ e⁻¹, c₀)` for the point `(g₀, c₀)` of `GL(V) × 𝔾_m` that it induces. -/
@[simp]
theorem prodMap_autCongr_pointsMulEquiv_comp_congr_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V') (CommAlgCat.of R A)) :
    Prod.map (LinearEquiv.autCongr (e.baseChange R A V V')) id (pointsMulEquiv R V A
        (toConv (p.ofConv.comp ((congr e).hom.hom :
          coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V')))) =
      pointsMulEquiv R V' A p := by
  rw [← congrPointsMulEquiv_apply]
  unfold congr
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ ↦ pointsMulEquiv_mapValue_congr e φ.hom) (pointsMulEquiv R V' A)
    (congrPointsMulEquiv e A) (fun _ φ ↦ pointsMulEquiv_mapValue_congr e φ) p

omit e in
/-- Transport along the identity is the identity. -/
@[simp]
theorem congr_refl : congr (.refl R V) = Iso.refl (coordinateHopfAlgebra R V) :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ pointsMulEquiv R V A)
    (fun A ↦ (pointsMulEquiv R V A).injective) fun A p ↦ by
      have h := prodMap_autCongr_pointsMulEquiv_comp_congr_hom (.refl R V) A p
      rw [LinearEquiv.baseChange_refl, LinearEquiv.autCongr_refl, MulEquiv.coe_refl, Prod.map_id,
        id_eq] at h
      exact h

/-- Transport respects composition of linear equivalences. -/
@[simp]
theorem congr_trans {V'' : Type v''} [AddCommGroup V''] [Module R V''] [Module.Free R V'']
    [Module.Finite R V''] (e' : V' ≃ₗ[R] V'') : congr (e.trans e') = congr e ≪≫ congr e' :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points
    (fun A ↦ congrPointsMulEquiv (e.trans e') A)
    (fun A ↦ (congrPointsMulEquiv (e.trans e') A).injective) fun A p ↦ by
      have h := prodMap_autCongr_pointsMulEquiv_comp_congr_hom e A
        (toConv (p.ofConv.comp ((congr e').hom.hom :
          coordinateHopfAlgebra R V' →ₐ[R] coordinateHopfAlgebra R V'')))
      rw [congrPointsMulEquiv_apply, congrPointsMulEquiv_apply,
        prodMap_autCongr_pointsMulEquiv_comp_congr_hom,
        ← prodMap_autCongr_pointsMulEquiv_comp_congr_hom e' A p, ← h, LinearEquiv.baseChange_trans,
        ← LinearEquiv.autCongr_trans, MulEquiv.coe_trans, Prod.map_map, Function.id_comp,
        Iso.trans_hom, CommHopfAlgCat.toConv_comp_comp_hom]

/-- The inverse of transport along `e` is transport along `e.symm`. -/
@[simp]
theorem congr_symm : (congr e).symm = congr e.symm :=
  Iso.ext ((Iso.hom_comp_eq_id (congr e)).1 (by
    rw [← Iso.trans_hom, ← congr_trans, LinearEquiv.self_trans_symm, congr_refl,
      Iso.refl_hom])).symm

/-- Transport along a linear equivalence is compatible with the projections to `GL(V)` and
`GL(V')`. -/
@[reassoc (attr := simp)]
theorem inl_comp_congr_hom :
    inl R V ≫ (congr e).hom = (FreeModule.congr e).hom ≫ inl R V' :=
  CommHopfAlgCat.hom_ext_of_apply_points
    (fun A x ↦ LinearEquiv.autCongr (e.baseChange R A V V') (FreeModule.pointsMulEquiv R V A x))
    (fun A ↦ (MulEquiv.injective _).comp (FreeModule.pointsMulEquiv R V A).injective)
    fun A p ↦ by
      have h := congrArg Prod.fst (prodMap_autCongr_pointsMulEquiv_comp_congr_hom e A p)
      rw [Prod.map_fst, pointsMulEquiv_fst, pointsMulEquiv_fst] at h
      rw [CommHopfAlgCat.toConv_comp_comp_hom, CommHopfAlgCat.toConv_comp_comp_hom,
        FreeModule.autCongr_pointsMulEquiv_comp_congr_hom]
      exact h

/-- Transport along a linear equivalence is compatible with the projections to `𝔾_m`. -/
@[reassoc (attr := simp)]
theorem inr_comp_congr_hom : inr R V ≫ (congr e).hom = inr R V' :=
  CommHopfAlgCat.hom_ext_of_apply_points (fun _ ↦ MultiplicativeGroup.pointsMulEquiv)
    (fun _ ↦ MultiplicativeGroup.pointsMulEquiv.injective) fun A p ↦ by
      have h := congrArg Prod.snd (prodMap_autCongr_pointsMulEquiv_comp_congr_hom e A p)
      rw [Prod.map_snd, id_eq, pointsMulEquiv_snd, pointsMulEquiv_snd] at h
      rw [CommHopfAlgCat.toConv_comp_comp_hom]
      exact h

/-- **Transport of the group scheme `GL(V) × 𝔾_m` along a linear equivalence** `V ≃ V'`. -/
noncomputable def groupSchemeCongr : groupScheme R V ≅ groupScheme R V' :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op

/-- Transport of group schemes is the spectrum of transport of coordinate algebras. -/
theorem groupSchemeCongr_def :
    groupSchemeCongr e =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op :=
  (rfl)

omit e in
/-- Transport of group schemes along the identity is the identity. -/
@[simp]
theorem groupSchemeCongr_refl : groupSchemeCongr (.refl R V) = Iso.refl (groupScheme R V) := by
  rw [groupSchemeCongr_def, congr_refl, Iso.refl_symm, Iso.op_refl, Functor.mapIso_refl]

/-- Transport of group schemes respects composition of linear equivalences. -/
@[simp]
theorem groupSchemeCongr_trans {V'' : Type v''} [AddCommGroup V''] [Module R V'']
    [Module.Free R V''] [Module.Finite R V''] (e' : V' ≃ₗ[R] V'') :
    groupSchemeCongr (e.trans e') = groupSchemeCongr e ≪≫ groupSchemeCongr e' := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, groupSchemeCongr_def, congr_trans,
    Iso.trans_symm, Iso.op_trans, Functor.mapIso_trans]

/-- The inverse of transport of group schemes along `e` is transport along `e.symm`. -/
@[simp]
theorem groupSchemeCongr_symm : (groupSchemeCongr e).symm = groupSchemeCongr e.symm := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, ← congr_symm, ← Functor.mapIso_symm,
    ← Iso.op_symm]

end Congr

/-! ### Base change -/

section BaseChange

section Points

variable {K : Type t} [CommRing K] [Algebra R K]

variable (R V K) in
/-- **The points of the base change of `GL(V) × 𝔾_m`** along `R → K`, over a `K`-algebra `A`: the
points of `GL(V) × 𝔾_m` over `A`, with the automorphism read on `A ⊗[K] (K ⊗[R] V)` through the
canonical equivalence with `A ⊗[R] V`. -/
noncomputable def baseChangePointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] :
    HopfAlgebra.points (R := K)
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A) ≃*
      ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) × Aˣ :=
  (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := coordinateHopfAlgebra R V)
      (R := A)).symm.trans <|
    (pointsMulEquiv R V A).trans
      ((LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm).prodCongr
        (.refl Aˣ))

variable {A : Type w} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

/-- The automorphism of a point of the base change of `GL(V) × 𝔾_m` is that of its restriction to
`GL(V) × 𝔾_m`, conjugated by the canonical equivalence. -/
@[simp↓]
theorem baseChangePointsMulEquiv_fst
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    (baseChangePointsMulEquiv R V K A p).1 =
      LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm
        (pointsMulEquiv R V A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
          (A := coordinateHopfAlgebra R V) (R := A)).symm p)).1 := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.prodCongr_apply]

/-- The unit of a point of the base change of `GL(V) × 𝔾_m` is that of its restriction to
`GL(V) × 𝔾_m`. -/
@[simp↓]
theorem baseChangePointsMulEquiv_snd
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    (baseChangePointsMulEquiv R V K A p).2 =
      (pointsMulEquiv R V A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra R V) (R := A)).symm p)).2 := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.prodCongr_apply, MulEquiv.refl_apply]

/-- **The points of the base change of `GL(V) × 𝔾_m` are natural in the value algebra.** -/
theorem baseChangePointsMulEquiv_mapValue {B : Type*} [CommRing B] [Algebra R B]
    [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    (∀ x, (baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ p)).1
          (φ.toLinearMap.rTensor (K ⊗[R] V) x) =
        φ.toLinearMap.rTensor (K ⊗[R] V) ((baseChangePointsMulEquiv R V K A p).1 x)) ∧
      (baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ p)).2 =
        Units.map (φ : A →* B) (baseChangePointsMulEquiv R V K A p).2 := by
  rw [baseChangePointsMulEquiv_fst, baseChangePointsMulEquiv_fst, baseChangePointsMulEquiv_snd,
    baseChangePointsMulEquiv_snd, AlgHom.baseChangePointsMulEquiv_symm_mapValue]
  have h := pointsMulEquiv_mapValue (φ.restrictScalars R) ((AlgHom.baseChangePointsMulEquiv
    (k := R) (K := K) (A := coordinateHopfAlgebra R V) (R := A)).symm p)
  exact ⟨LinearEquiv.autCongr_cancelBaseChange_symm_apply_rTensor h.1, h.2⟩

/-- Points of `GL(K ⊗[R] V) × 𝔾_m` and of the base change of `GL(V) × 𝔾_m` with the same pair still
have the same pair after changing the value algebra. -/
private theorem baseChangePointsMulEquiv_mapValue_congr {B : Type*} [CommRing B] [Algebra R B]
    [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V)) (CommAlgCat.of K A))
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A))
    (h : pointsMulEquiv K (K ⊗[R] V) A x = baseChangePointsMulEquiv R V K A y) :
    pointsMulEquiv K (K ⊗[R] V) B
        (AlgHom.mapValue (H := coordinateHopfAlgebra K (K ⊗[R] V)) φ x) =
      baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ y) :=
  LinearEquiv.prod_eq_of_forall_apply_rTensor (pointsMulEquiv_mapValue φ x)
    (h ▸ baseChangePointsMulEquiv_mapValue φ y)

end Points

variable (R V) (K : Type max u t) [CommRing K] [Algebra R K]

/-- **Base change of `GL(V) × 𝔾_m`**: the scalar extension along `R → K` of the coordinate Hopf
algebra of `GL(V) × 𝔾_m` is that of `GL(K ⊗[R] V) × 𝔾_m`. The isomorphism matches the points with
the same action and the same unit (`baseChangePointsMulEquiv_comp_baseChangeIso_hom`). -/
noncomputable def baseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) ≅
      coordinateHopfAlgebra K (K ⊗[R] V) :=
  CommHopfAlgCat.isoOfPointsTower (S := R)
    (fun A [CommRing A] [Algebra K A] ↦ ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) × Aˣ)
    (fun A ↦ pointsMulEquiv K (K ⊗[R] V) A) (fun A ↦ baseChangePointsMulEquiv R V K A)
    baseChangePointsMulEquiv_mapValue_congr

/-- **The base-change isomorphism preserves the action on `A ⊗[K] (K ⊗[R] V)` and the unit.** -/
@[simp]
theorem baseChangePointsMulEquiv_comp_baseChangeIso_hom (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V))
      (CommAlgCat.of K A)) :
    baseChangePointsMulEquiv R V K A (toConv (p.ofConv.comp ((baseChangeIso R V K).hom.hom :
        CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) →ₐ[K]
          coordinateHopfAlgebra K (K ⊗[R] V)))) =
      pointsMulEquiv K (K ⊗[R] V) A p := by
  unfold baseChangeIso
  exact CommHopfAlgCat.apply_comp_isoOfPointsTower_hom _ _ _
    baseChangePointsMulEquiv_mapValue_congr (pointsMulEquiv K (K ⊗[R] V) A)
    (baseChangePointsMulEquiv R V K A)
    (fun _ ↦ baseChangePointsMulEquiv_mapValue_congr) p

/-- **The point of `GL(K ⊗[R] V) × 𝔾_m` induced by a point of the base change of `GL(V) × 𝔾_m`** has
the same action on `A ⊗[K] (K ⊗[R] V)` and the same unit. -/
@[simp]
theorem pointsMulEquiv_comp_baseChangeIso_inv (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (x : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    pointsMulEquiv K (K ⊗[R] V) A (toConv (x.ofConv.comp ((baseChangeIso R V K).inv.hom :
        coordinateHopfAlgebra K (K ⊗[R] V) →ₐ[K]
          CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)))) =
      baseChangePointsMulEquiv R V K A x :=
  (baseChangePointsMulEquiv_comp_baseChangeIso_hom R V K A _).symm.trans
    (congrArg _ (CommHopfAlgCat.toConv_comp_inv_comp_hom (baseChangeIso R V K) x))

/-- Base change of `GL(V) × 𝔾_m` is compatible with the projections to `GL(V)` and
`GL(K ⊗[R] V)`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_inl_comp_baseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K) (inl R V) ≫ (baseChangeIso.{u, v, t} R V K).hom =
      (FreeModule.baseChangeIso.{u, v, t} R V K).hom ≫ inl K (K ⊗[R] V) :=
  CommHopfAlgCat.hom_ext_of_apply_points
    (fun A ↦
      letI : Algebra R A := Algebra.compHom A (algebraMap R K)
      haveI : IsScalarTower R K A := .of_algebraMap_eq' rfl
      FreeModule.baseChangePointsMulEquiv R V K A)
    (fun A ↦
      letI : Algebra R A := Algebra.compHom A (algebraMap R K)
      haveI : IsScalarTower R K A := .of_algebraMap_eq' rfl
      (FreeModule.baseChangePointsMulEquiv R V K A).injective) fun A p ↦ by
      let : Algebra R A := Algebra.compHom A (algebraMap R K)
      have : IsScalarTower R K A := .of_algebraMap_eq' rfl
      have h := congrArg Prod.fst (baseChangePointsMulEquiv_comp_baseChangeIso_hom R V K A p)
      rw [baseChangePointsMulEquiv_fst, pointsMulEquiv_fst, pointsMulEquiv_fst] at h
      have h' := CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp
        (inl R V) (baseChangeIso.{u, v, t} R V K).hom p
      rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply] at h'
      refine Eq.trans ?_ (h.trans ?_)
      · rw [FreeModule.baseChangePointsMulEquiv_apply, h']
      · rw [CommHopfAlgCat.toConv_comp_comp_hom,
          FreeModule.baseChangePointsMulEquiv_comp_baseChangeIso_hom]

/-- Base change of `GL(V) × 𝔾_m` is compatible with the projections to `𝔾_m`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_inr_comp_baseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K) (inr R V) ≫ (baseChangeIso.{u, v, t} R V K).hom =
      (MultiplicativeGroup.coordinateHopfAlgebraBaseChangeIso.{u, t} R K).hom ≫
        inr K (K ⊗[R] V) :=
  CommHopfAlgCat.hom_ext_of_apply_points
    (fun A ↦
      letI : Algebra R A := Algebra.compHom A (algebraMap R K)
      haveI : IsScalarTower R K A := .of_algebraMap_eq' rfl
      MultiplicativeGroup.baseChangePointsMulEquiv (k := R) (K := K) (A := A))
    (fun A ↦
      letI : Algebra R A := Algebra.compHom A (algebraMap R K)
      haveI : IsScalarTower R K A := .of_algebraMap_eq' rfl
      MultiplicativeGroup.baseChangePointsMulEquiv.injective) fun A p ↦ by
      let : Algebra R A := Algebra.compHom A (algebraMap R K)
      have : IsScalarTower R K A := .of_algebraMap_eq' rfl
      have h := congrArg Prod.snd (baseChangePointsMulEquiv_comp_baseChangeIso_hom R V K A p)
      rw [baseChangePointsMulEquiv_snd, pointsMulEquiv_snd, pointsMulEquiv_snd] at h
      have h' := CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp
        (inr R V) (baseChangeIso.{u, v, t} R V K).hom p
      rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply] at h'
      refine Eq.trans ?_ (h.trans ?_)
      · rw [← h']
        ext
        rw [MultiplicativeGroup.baseChangePointsMulEquiv_apply, ← MultiplicativeGroup.ofConv_T_one,
          AlgHom.baseChangePointsMulEquiv_symm_apply]
      · rw [CommHopfAlgCat.toConv_comp_comp_hom]
        exact Eq.symm <|
          MultiplicativeGroup.baseChangePointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom
            R K A _

end BaseChange

section GroupSchemeBaseChange

variable (R V) (K : Type u) [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `GL(V) × 𝔾_m`** along `R → K` is `GL(K ⊗[R] V) × 𝔾_m`. -/
noncomputable def groupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj (groupScheme R V) ≅
      groupScheme K (K ⊗[R] V) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso (baseChangeIso.{u, v, u} R V K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem groupSchemeBaseChangeIso_def :
    groupSchemeBaseChangeIso R V K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (baseChangeIso.{u, v, u} R V K).symm.op :=
  (rfl)

end GroupSchemeBaseChange

end TauCeti.GeneralLinear.FreeModule.ProdGm
