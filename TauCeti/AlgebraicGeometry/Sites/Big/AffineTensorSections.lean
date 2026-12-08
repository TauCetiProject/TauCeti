/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.SpecIndexedTensorProduct
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf

/-!
# Sections of the additive group on finite products of affine spectra

Over an affine base `Spec R`, the product of the spectra of a finite family of `R`-algebras is the
spectrum of their indexed tensor product (`AlgebraicGeometry.algSpecTensorIsoProduct`). Hence the
sections of the big additive structure sheaf `𝔾_a` on that product are the additive group of the
indexed tensor product. Under this identification, restriction along a map selecting product
projections is the fibrewise multiplication `PiTensorProduct.fiberwiseMul` of tensor factors.

## Main declarations

* `AlgebraicGeometry.gaTensorSectionIso`: the sections of `𝔾_a` on a finite product of affine
  spectra over `Spec R` are the indexed tensor product.
* `AlgebraicGeometry.map_lift_op_comp_gaTensorSectionIso_hom`: restriction along a selection of
  projections is fibrewise multiplication.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

universe u v

variable (R : CommRingCat.{max u v}) {ι : Type v} [Finite ι] [DecidableEq ι]
  (A : ι → CommAlgCat.{max u v} R)

/-- Sections of `𝔾_a` on a finite product of affine spectra over `Spec R` are the additive group
of the indexed tensor product of their algebras. -/
def gaTensorSectionIso :
    (Scheme.Ga (Spec R)).obj.obj (op (∏ᶜ fun i ↦ (algSpec R).obj (op (A i)))) ≅
      AddCommGrpCat.of (⨂[R] i, A i) :=
  (Scheme.Ga (Spec R)).obj.mapIso (algSpecTensorIsoProduct R A).op ≪≫
    (Scheme.gaObjSpecEquiv (Spec R) (CommRingCat.of (⨂[R] i, A i)) _).toAddCommGrpIso

/-- The comparison restricts a section to the spectrum of the tensor product and then reads it as
an element of the tensor product. -/
theorem gaTensorSectionIso_hom_apply
    (a : (Scheme.Ga (Spec R)).obj.obj (op (∏ᶜ fun i ↦ (algSpec R).obj (op (A i))))) :
    (gaTensorSectionIso R A).hom a =
      Scheme.gaObjSpecEquiv (Spec R) (CommRingCat.of (⨂[R] i, A i)) _
        ((Scheme.Ga (Spec R)).obj.map (algSpecTensorIsoProduct R A).hom.op a) := by
  rw [gaTensorSectionIso, Iso.trans_hom, CategoryTheory.comp_apply, Functor.mapIso_hom,
    Iso.op_hom]
  -- The domain of `gaObjSpecEquiv` is `Over.mk _` rather than the `algSpec` object of the
  -- composite, so `rw [AddEquiv.toAddCommGrpIso_hom]` finds no syntactic match; apply it instead.
  exact (ConcreteCategory.congr_hom (AddEquiv.toAddCommGrpIso_hom _) _).trans
    (AddCommGrpCat.ofHom_apply _ _)

/-- Restricting along the map of products selecting the projections `f k` is fibrewise
multiplication of tensor factors along `f`. -/
@[reassoc]
theorem map_lift_op_comp_gaTensorSectionIso_hom {κ : Type v} [Fintype κ] [DecidableEq κ]
    (f : κ → ι) :
    (Scheme.Ga (Spec R)).obj.map
        (Pi.lift fun k ↦ Pi.π (fun i ↦ (algSpec R).obj (op (A i))) (f k)).op ≫
        (gaTensorSectionIso R A).hom =
      (gaTensorSectionIso R (A ∘ f)).hom ≫ AddCommGrpCat.ofHom
        (PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i) f).toAddMonoidHom := by
  let φ := CommAlgCat.ofHom (PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i) f)
  have h := congrArg (fun g ↦ (Scheme.Ga (Spec R)).obj.map g.op)
    (algSpecTensorIsoProduct_hom_comp_lift R A f)
  simp only [op_comp, Functor.map_comp] at h
  ext a
  rw [CategoryTheory.comp_apply, gaTensorSectionIso_hom_apply, ← CategoryTheory.comp_apply, h,
    CategoryTheory.comp_apply, CategoryTheory.comp_apply, gaTensorSectionIso_hom_apply]
  -- The spectrum of `φ` is the underlying scheme map, and its ring map is `φ` itself.
  exact Scheme.gaObjSpecEquiv_map_apply _ _ _ (algSpec_map_left φ.op) _

end AlgebraicGeometry
