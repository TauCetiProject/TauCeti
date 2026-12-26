/-
Copyright (c) 2026 Axel Delaval. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pushforward.Determinant
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# The norm line of a finite locally free morphism

For a finite locally free morphism `f : X ⟶ Y`, the norm of an invertible sheaf `L` is
`det(f_* L) ⊗ det(f_* 𝒪_X)ᵛ`. The two determinants use the locally constant ranks of the direct
images, so the construction also applies when the degree varies across connected components.
The direct-image determinant functor and its comparisons are defined in
`LineBundle.Finite.Pushforward.Determinant`. The norm identity and pullback comparisons are natural
isomorphisms and agree with the canonical trivialization of the norm of the trivial line. The norm
on sections respects these comparisons and commutes with the action on line bundle morphisms.

## References

* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2)
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

namespace InvertibleSheaf

/-- The determinant norm as a functor on invertible sheaves. -/
def normFunctor : InvertibleSheaf X ⥤ InvertibleSheaf Y :=
  let B := pushforwardDetFunctor f
  let D := (B.obj (trivial X)).dual
  (B ⋙ tensorRight D).copyObj (fun L ↦ tensorProduct (B.obj L) D)
    (fun L ↦ (tensorProductIsoTensor (B.obj L) D).symm)

/-- The norm is the direct-image determinant tensored with the dual of the trivial-line
determinant. -/
theorem normFunctor_obj (L : InvertibleSheaf X) :
    (normFunctor f).obj L = tensorProduct ((pushforwardDetFunctor f).obj L)
      ((pushforwardDetFunctor f).obj (trivial X)).dual := (rfl)

/-- Compare the norm functor's value with the tensor of the direct-image determinant
and the dual of the trivial-line determinant. -/
def normTensorIso (L : InvertibleSheaf X) : (normFunctor f).obj L ≅
    (pushforwardDetFunctor f).obj L ⊗ ((pushforwardDetFunctor f).obj (trivial X)).dual :=
  tensorProductIsoTensor _ _

/-- The norm's tensor comparison is the canonical tensor product isomorphism. -/
theorem normTensorIso_def (L : InvertibleSheaf X) :
    normTensorIso f L = eqToIso (normFunctor_obj f L) ≪≫
      tensorProductIsoTensor ((pushforwardDetFunctor f).obj L)
        ((pushforwardDetFunctor f).obj (trivial X)).dual := by
  -- The object equation identifies the two presentations by reflexivity in this module.
  change _ = Iso.refl _ ≪≫ _
  exact (Iso.refl_trans _).symm

/-- The norm map tensors the determinant map with the dual of the trivial-line determinant
and conjugates it by the tensor comparisons. -/
theorem normFunctor_map_eq_tensor {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (normFunctor f).map φ = (normTensorIso f L).hom ≫
      ((pushforwardDetFunctor f).map φ ▷ ((pushforwardDetFunctor f).obj (trivial X)).dual) ≫
      (normTensorIso f M).inv := (rfl)

/-- The norm of the trivial line bundle is canonically trivial. -/
def normTrivialIso : (normFunctor f).obj (trivial X) ≅ trivial Y :=
  tensorDualIso ((pushforwardDetFunctor f).obj (trivial X))

/-- Under the tensor comparison, the trivial norm isomorphism evaluates the direct-image
determinant against its dual. -/
@[reassoc]
theorem normTensorIso_hom_comp_tensorDualUnitIso :
    (normTensorIso f (trivial X)).hom ≫
        (tensorDualUnitIso ((pushforwardDetFunctor f).obj (trivial X))).hom =
      (normTrivialIso f).hom ≫ (trivialIsoTensorUnit Y).hom := by
  rw [tensorDualUnitIso_def]
  -- The trivial norm object is the explicit tensor, so the two tensor comparisons cancel.
  change (normTensorIso f (trivial X)).hom ≫
    (normTensorIso f (trivial X)).inv ≫ (normTrivialIso f).hom ≫ (trivialIsoTensorUnit Y).hom = _
  rw [Iso.hom_inv_id_assoc]

private def normIdDualUnitIso (X : Scheme.{u}) :
    ((pushforwardDetFunctor (𝟙 X)).obj (trivial X)).dual ≅ 𝟙_ (InvertibleSheaf X) :=
  let D := (pushforwardDetFunctor (𝟙 X)).obj (trivial X)
  (λ_ D.dual).symm ≪≫
    whiskerRightIso (pushforwardDetIdIso (trivial X) ≪≫ trivialIsoTensorUnit X).symm D.dual ≪≫
    tensorDualUnitIso D

/-- The norm along the identity morphism is canonically isomorphic to the original line. -/
def normIdIso (L : InvertibleSheaf X) : (normFunctor (𝟙 X)).obj L ≅ L :=
  normTensorIso (𝟙 X) L ≪≫ (pushforwardDetIdIso L ⊗ᵢ normIdDualUnitIso X) ≪≫ ρ_ L

/-- The identity norm comparison uses the direct-image and rank-one determinant
isomorphisms. Its dual factor is evaluated against the identified trivial determinant. -/
theorem normIdIso_def (L : InvertibleSheaf X) :
    normIdIso L = normTensorIso (𝟙 X) L ≪≫
      (pushforwardDetIdIso L ⊗ᵢ
        ((λ_ ((pushforwardDetFunctor (𝟙 X)).obj (trivial X)).dual).symm ≪≫
          whiskerRightIso (pushforwardDetIdIso (trivial X) ≪≫ trivialIsoTensorUnit X).symm
            ((pushforwardDetFunctor (𝟙 X)).obj (trivial X)).dual ≪≫
          (normTensorIso (𝟙 X) (trivial X)).symm ≪≫ normTrivialIso (𝟙 X) ≪≫
          trivialIsoTensorUnit X)) ≪≫ ρ_ L := by
  simp only [normIdIso, normIdDualUnitIso, tensorDualUnitIso_def, normTensorIso, normTrivialIso]
  -- The copied norm of the trivial line is definitionally the explicit tensor product.
  rfl

/-- Along the identity, the norm comparison on the trivial line is its trivialization. -/
theorem normIdIso_trivial (X : Scheme.{u}) :
    normIdIso (trivial X) = normTrivialIso (𝟙 X) := by
  let e := pushforwardDetIdIso (trivial X)
  let i := trivialIsoTensorUnit X
  let D := (pushforwardDetFunctor (𝟙 X)).obj (trivial X)
  let d := normIdDualUnitIso X
  apply Iso.ext
  rw [← cancel_mono i.hom, ← cancel_epi (normTensorIso (𝟙 X) (trivial X)).inv]
  -- Evaluate on the monoidal tensor model of the norm of the trivial line.
  change (normTensorIso (𝟙 X) (trivial X)).inv ≫
      ((normTensorIso (𝟙 X) (trivial X)).hom ≫
        (e.hom ⊗ₘ d.hom) ≫ (ρ_ (trivial X)).hom) ≫ i.hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Compare both maps in the monoidal tensor model, where the trivialization is evaluation.
  change (e.hom ⊗ₘ d.hom) ≫ (ρ_ (trivial X)).hom ≫ i.hom =
    (normTensorIso (𝟙 X) (trivial X)).inv ≫ (normTrivialIso (𝟙 X)).hom ≫
      (trivialIsoTensorUnit X).hom
  rw [← normTensorIso_hom_comp_tensorDualUnitIso, Iso.inv_hom_id_assoc]
  rw [← rightUnitor_naturality i.hom, tensorHom_comp_whiskerRight_assoc, tensorHom_def_assoc,
    ← unitors_equal, leftUnitor_naturality]
  -- Expand the dual-factor map; the left unitor and trivial determinant transports cancel.
  change ((e ≪≫ i).hom ▷ D.dual) ≫ (λ_ D.dual).hom ≫
    (λ_ D.dual).inv ≫ ((e ≪≫ i).inv ▷ D.dual) ≫ (tensorDualUnitIso D).hom = _
  rw [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

/-- The inverse trivialization is induced by the identity of the direct-image determinant. -/
theorem normTrivialIso_inv_hom :
    (normTrivialIso f).inv.hom = (trivialObjIsoUnit Y).hom ≫
      ((pushforwardDetFunctor f).obj (trivial X)).homEquivUnitHom
        ((pushforwardDetFunctor f).obj (trivial X)).obj (𝟙 _) ≫
      (normTensorIso f (trivial X)).inv.hom := by
  let D := (pushforwardDetFunctor f).obj (trivial X)
  simp only [normTensorIso, tensorProductIsoTensor_inv_hom]
  -- Use the underlying tensor model to apply the duality equation.
  change _ = (trivialObjIsoUnit Y).hom ≫
    D.homEquivUnitHom D.obj (𝟙 D.obj) ≫ (tensorProductObjIso D D.dual).inv
  have h : (normTrivialIso f).inv.hom = (tensorDualIso D).inv.hom := (rfl)
  rw [h, homEquivUnitHom_id_comp_tensorProductObjIso_inv, Iso.hom_inv_id_assoc]

/-- Tensoring the norm line with `det(f_* 𝒪_X)` recovers `det(f_* L)`. -/
def normDetIso (L : InvertibleSheaf X) :
    (normFunctor f).obj L ⊗ (pushforwardDetFunctor f).obj (trivial X) ≅
      (pushforwardDetFunctor f).obj L :=
  let B := (pushforwardDetFunctor f).obj L
  let D := (pushforwardDetFunctor f).obj (trivial X)
  whiskerRightIso (normTensorIso f L) D ≪≫
    α_ B D.dual D ≪≫ whiskerLeftIso B (dualTensorUnitIso D) ≪≫ ρ_ B

/-- The determinant comparison first associates the tensor factors and then evaluates the
dual and the determinant of the trivial line. -/
theorem normDetIso_hom_hom (L : InvertibleSheaf X) :
    (normDetIso f L).hom.hom =
      ((normTensorIso f L).hom ▷ (pushforwardDetFunctor f).obj (trivial X)).hom ≫
      (α_ ((pushforwardDetFunctor f).obj L) ((pushforwardDetFunctor f).obj (trivial X)).dual
        ((pushforwardDetFunctor f).obj (trivial X))).hom.hom ≫
      (((pushforwardDetFunctor f).obj L) ◁
        (dualTensorUnitIso ((pushforwardDetFunctor f).obj (trivial X))).hom).hom ≫
      (ρ_ ((pushforwardDetFunctor f).obj L)).hom.hom := (rfl)

private def normBaseChangeDualIso {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] :
    (pullback g).obj ((pushforwardDetFunctor f).obj (trivial X)).dual ≅
      ((pushforwardDetFunctor f').obj (trivial X')).dual :=
  pullbackDualIso g ((pushforwardDetFunctor f).obj (trivial X)) ≪≫ dualCongr
    (pullbackPushforwardDetIso f H (trivial X) ≪≫
      (pushforwardDetFunctor f').mapIso (pullbackTrivialIso g'))

/-- The norm line commutes with arbitrary base change via the pullback comparisons for
determinants, direct images along finite morphisms, and duals. -/
def normBaseChangeIso {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (pullback g).obj ((normFunctor f).obj L) ≅ (normFunctor f').obj ((pullback g').obj L) :=
  let D := (pushforwardDetFunctor f).obj (trivial X)
  pullbackTensorProductIso g ((pushforwardDetFunctor f).obj L) D.dual ≪≫
    tensorProductCongrLeft (pullbackPushforwardDetIso f H L) ≪≫
    tensorProductCongrRight (normBaseChangeDualIso f H)

/-- The identity norm comparison is natural in the line bundle. -/
@[reassoc]
theorem normIdIso_naturality {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (normFunctor (𝟙 X)).map φ ≫ (normIdIso M).hom = (normIdIso L).hom ≫ φ := by
  rw [normFunctor_map_eq_tensor]
  simp only [normIdIso, Iso.trans_hom, tensorIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_def', rightUnitor_naturality]
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, pushforwardDetIdIso_naturality]

/-- The norm functor of the identity is naturally isomorphic to the identity functor. -/
def normIdNatIso (X : Scheme.{u}) : normFunctor (𝟙 X) ≅ 𝟭 (InvertibleSheaf X) :=
  NatIso.ofComponents normIdIso normIdIso_naturality

/-- The component of `normIdNatIso` at `L` is the canonical isomorphism `normIdIso L`
from the norm of `L` along the identity to `L`. -/
@[simp] theorem normIdNatIso_app (L : InvertibleSheaf X) :
    (normIdNatIso X).app L = normIdIso L := (rfl)

/-- The forward component of the identity norm comparison is the canonical norm map. -/
@[simp] theorem normIdNatIso_hom_app (L : InvertibleSheaf X) :
    (normIdNatIso X).hom.app L = (normIdIso L).hom := (rfl)

/-- The inverse component of the identity norm comparison is the inverse canonical norm map. -/
@[simp] theorem normIdNatIso_inv_app (L : InvertibleSheaf X) :
    (normIdNatIso X).inv.app L = (normIdIso L).inv := (rfl)

/-- The determinant comparison commutes with morphisms of line bundles, with the
norm morphism tensored with the identity of the direct-image determinant of the trivial line. -/
@[reassoc]
theorem normDetIso_naturality {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    ((normFunctor f).map φ ▷ (pushforwardDetFunctor f).obj (trivial X)) ≫
      (normDetIso f M).hom = (normDetIso f L).hom ≫ (pushforwardDetFunctor f).map φ := by
  rw [normFunctor_map_eq_tensor]
  simp only [normDetIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [
    inv_hom_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

@[reassoc]
private theorem normBaseChangeIso_hom_comp_normTensorIso_hom {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    let D := (pushforwardDetFunctor f).obj (trivial X)
    (normBaseChangeIso f H L).hom ≫ (normTensorIso f' ((pullback g').obj L)).hom =
      (pullback g).map (normTensorIso f L).hom ≫
        Functor.OplaxMonoidal.δ (pullback g) ((pushforwardDetFunctor f).obj L) D.dual ≫
        ((pullbackPushforwardDetIso f H L).hom ⊗ₘ (normBaseChangeDualIso f H).hom) := by
  let B := (pushforwardDetFunctor f).obj L
  let D := ((pushforwardDetFunctor f).obj (trivial X)).dual
  let e := normBaseChangeDualIso f H
  have h := congrArg Iso.inv (pullback_μIso g B D)
  simp only [Functor.Monoidal.μIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv] at h
  -- Both norm objects are the explicit tensors of the indicated determinant and dual.
  change ((pullbackTensorProductIso g B D).hom ≫
      ((tensorProductCongrLeft (pullbackPushforwardDetIso f H L)).hom ≫
        (tensorProductCongrRight e).hom)) ≫ (tensorProductIsoTensor _ _).hom =
    (pullback g).map (tensorProductIsoTensor B D).hom ≫
      Functor.OplaxMonoidal.δ (pullback g) B D ≫ ((pullbackPushforwardDetIso f H L).hom ⊗ₘ e.hom)
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_map_assoc]
  exact congrArg ((pullbackTensorProductIso g B D).hom ≫ ·)
    (tensorProductCongr_hom_comp_tensorProductIsoTensor_hom (pullbackPushforwardDetIso f H L) e)

/-- The underlying base-change map is the tensor product of the determinant and dual
base-change comparisons, after the pullback tensor comparison. -/
theorem normBaseChangeIso_hom_hom {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (normBaseChangeIso f H L).hom.hom =
      ((pullback g).map (normTensorIso f L).hom ≫ Functor.OplaxMonoidal.δ (pullback g)
        ((pushforwardDetFunctor f).obj L) ((pushforwardDetFunctor f).obj (trivial X)).dual ≫
        ((pullbackPushforwardDetIso f H L).hom ⊗ₘ
          (pullbackDualIso g ((pushforwardDetFunctor f).obj (trivial X)) ≪≫ dualCongr
            (pullbackPushforwardDetIso f H (trivial X) ≪≫
              (pushforwardDetFunctor f').mapIso (pullbackTrivialIso g'))).hom) ≫
        (normTensorIso f' ((pullback g').obj L)).inv).hom := by
  have h := normBaseChangeIso_hom_comp_normTensorIso_hom_assoc f H L
    (normTensorIso f' ((pullback g').obj L)).inv
  rw [Iso.hom_inv_id, Category.comp_id] at h
  exact congrArg (fun k ↦ k.hom) h

/-- The base-change comparison for the norm is natural in the line bundle. -/
@[reassoc]
theorem normBaseChangeIso_naturality {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f']
    {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (pullback g).map ((normFunctor f).map φ) ≫ (normBaseChangeIso f H M).hom =
      (normBaseChangeIso f H L).hom ≫ (normFunctor f').map ((pullback g').map φ) := by
  have hs := pullbackPushforwardDetIso_naturality f H φ
  rw [normFunctor_map_eq_tensor, normFunctor_map_eq_tensor,
    ← cancel_mono (normTensorIso f' ((pullback g').obj M)).hom]
  simp only [Category.assoc, normBaseChangeIso_hom_comp_normTensorIso_hom,
    normBaseChangeIso_hom_comp_normTensorIso_hom_assoc, Functor.map_comp]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [Iso.inv_hom_id_map_assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc,
    whiskerRight_comp_tensorHom, hs, tensorHom_comp_whiskerRight]

/-- The norm trivialization commutes with pullback around a cartesian square. -/
theorem normTrivialIso_baseChange {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] :
    normBaseChangeIso f H (trivial X) ≪≫
        (normFunctor f').mapIso (pullbackTrivialIso g') ≪≫ normTrivialIso f' =
      (pullback g).mapIso (normTrivialIso f) ≪≫ pullbackTrivialIso g := by
  let a := pullbackPushforwardDetIso f H (trivial X)
  let b := (pushforwardDetFunctor f').mapIso (pullbackTrivialIso g')
  let D := (pushforwardDetFunctor f).obj (trivial X)
  let E := (pushforwardDetFunctor f').obj (trivial X')
  let d := pullbackDualIso g D
  apply Iso.ext
  rw [← cancel_mono (trivialIsoTensorUnit Y').hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, normFunctor_map_eq_tensor,
    ← normTensorIso_hom_comp_tensorDualUnitIso, Iso.inv_hom_id_assoc,
    normBaseChangeIso_hom_comp_normTensorIso_hom_assoc, pullbackTrivialIso_def (f := g),
    Iso.symm_hom, Functor.Monoidal.εIso_inv]
  rw [← Functor.map_comp_assoc, ← normTensorIso_hom_comp_tensorDualUnitIso, Functor.map_comp,
    Category.assoc, tensorHom_comp_whiskerRight_assoc]
  simp only [Iso.inv_hom_id, Category.comp_id]
  -- Combining both determinant isomorphisms isolates pullback of evaluation.
  change (pullback g).map (normTensorIso f (trivial X)).hom ≫
      Functor.OplaxMonoidal.δ (pullback g) D D.dual ≫
      ((a ≪≫ b).hom ⊗ₘ (d.hom ≫ (dualCongr (a ≪≫ b)).hom)) ≫ (tensorDualUnitIso E).hom = _
  rw [← whiskerLeft_comp_tensorHom_assoc, tensorDualUnitIso_naturality]
  exact congrArg ((pullback g).map (normTensorIso f (trivial X)).hom ≫ ·)
    (tensorDualUnitIso_pullback g D)

/-- The norm functor commutes with pullback around a cartesian square of schemes. -/
def normBaseChangeNatIso {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] :
    normFunctor f ⋙ pullback g ≅ pullback g' ⋙ normFunctor f' :=
  NatIso.ofComponents (normBaseChangeIso f H) (normBaseChangeIso_naturality f H)

/-- The components of the natural base-change comparison are the canonical norm comparisons. -/
@[simp] theorem normBaseChangeNatIso_app {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (normBaseChangeNatIso f H).app L = normBaseChangeIso f H L := (rfl)

/-- The forward component of the natural norm base-change comparison is the canonical map. -/
@[simp] theorem normBaseChangeNatIso_hom_app {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (normBaseChangeNatIso f H).hom.app L = (normBaseChangeIso f H L).hom := (rfl)

/-- The inverse component of the natural norm base-change comparison is the canonical inverse. -/
@[simp] theorem normBaseChangeNatIso_inv_app {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (normBaseChangeNatIso f H).inv.app L = (normBaseChangeIso f H L).inv := (rfl)

/-- The norm functor acts on underlying modules by tensoring the direct-image determinant
map with the identity of the dual determinant and conjugating by the tensor comparisons. -/
theorem normFunctor_map_hom {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    ((normFunctor f).map φ).hom =
      (normTensorIso f L).hom.hom ≫ (((pushforwardDetFunctor f).map φ).hom ▷
        ((pushforwardDetFunctor f).obj (trivial X)).dual.obj) ≫
        (normTensorIso f M).inv.hom := by
  -- The full subcategory inherits right whiskering on the underlying sheaves.
  simp only [normFunctor_map_eq_tensor, ObjectProperty.FullSubcategory.comp_hom]
  rfl

/-- The norm of a global section of `L`, viewed as a section of the norm line. Its defining
morphism is the determinant of the direct image of `𝒪_X ⟶ L`, tensored with
the dual of `det(f_* 𝒪_X)`. -/
def sectionNorm (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) : Γ(((normFunctor f).obj L).obj, ⊤) :=
  trivialHomEquivSections ((normFunctor f).obj L)
    ((normTrivialIso f).inv ≫ (normFunctor f).map ((trivialHomEquivSections L).symm s))

/-- The section norm is the morphism induced by applying the norm and the unit trivialization
to the morphism from the trivial line representing the section. -/
theorem sectionNorm_def (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    sectionNorm f L s = ((normFunctor f).obj L).obj.unitHomEquivTop
      ((trivialObjIsoUnit Y).inv ≫ (normTrivialIso f).inv.hom ≫
        ((normFunctor f).map ((trivialHomEquivSections L).symm s)).hom) := by
  rw [sectionNorm, trivialHomEquivSections_apply, ObjectProperty.FullSubcategory.comp_hom]
  -- The composite in `Y.Modules` is the same composite in `SheafOfModules Y.ringCatSheaf`.
  rfl

/-- Applying a line-bundle morphism to a section commutes with taking its norm. -/
theorem sectionNorm_naturality {L M : InvertibleSheaf X} (φ : L ⟶ M) (s : Γ(L.obj, ⊤)) :
    sectionNorm f M (φ.hom.app ⊤ s) =
      ((normFunctor f).map φ).hom.app ⊤ (sectionNorm f L s) := by
  rw [sectionNorm, sectionNorm, ← trivialHomEquivSections_comp, Category.assoc,
    ← Functor.map_comp, trivialHomEquivSections_symm_comp]

/-- The norm of a section along the identity is the original section under the norm comparison. -/
@[simp]
theorem sectionNorm_id (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    (normIdIso L).hom.hom.app ⊤ (sectionNorm (𝟙 X) L s) = s := by
  rw [sectionNorm, ← trivialHomEquivSections_comp, Category.assoc, normIdIso_naturality,
    normIdIso_trivial, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- Taking the norm of a global section commutes with pullback around a cartesian square. -/
theorem sectionNorm_baseChange {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f']
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    (eqToHom (pullback_obj_obj g ((normFunctor f).obj L)).symm ≫
      (normBaseChangeIso f H L).hom.hom).app ⊤
        (g.pullbackSectionsLE ((normFunctor f).obj L).obj ⊤ ⊤ g.preimage_top.ge
          (sectionNorm f L s)) =
      sectionNorm f' ((pullback g').obj L) ((eqToHom (pullback_obj_obj g' L).symm).app ⊤
        (g'.pullbackSectionsLE L.obj ⊤ ⊤ g'.preimage_top.ge s)) := by
  have hs := trivialHomEquivSections_pullback_comp g' ((trivialHomEquivSections L).symm s) (𝟙 _)
  simp only [Category.comp_id, Equiv.apply_symm_apply,
    ObjectProperty.FullSubcategory.id_hom] at hs
  rw [sectionNorm, ← trivialHomEquivSections_pullback_comp, ← hs, sectionNorm,
    Equiv.symm_apply_apply]
  apply congrArg (trivialHomEquivSections _)
  simp only [Functor.map_comp, Category.assoc, normBaseChangeIso_naturality]
  have e := congrArg Iso.inv (normTrivialIso_baseChange f H)
  simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc] at e
  rw [← reassoc_of% e]
  rw [Iso.inv_hom_id_assoc]

/-- The definition of the section norm agrees with the determinant map under the
tensor-dual section comparison. -/
private theorem homEquivSectionsTensorProductDual_pushforwardDetFunctor_map
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    ((pushforwardDetFunctor f).obj (trivial X)).homEquivSectionsTensorProductDual
      ((pushforwardDetFunctor f).obj L)
        ((pushforwardDetFunctor f).map ((trivialHomEquivSections L).symm s)).hom =
      sectionNorm f L s := by
  let D := (pushforwardDetFunctor f).obj (trivial X)
  let B := (pushforwardDetFunctor f).obj L
  let h := (pushforwardDetFunctor f).map ((trivialHomEquivSections L).symm s)
  let a := trivialObjIsoUnit Y
  let d := D.homEquivUnitHom D.obj (𝟙 D.obj)
  let k := h.hom ▷ D.dual.obj
  rw [homEquivSectionsTensorProductDual_apply, ← Category.id_comp h.hom,
    homEquivUnitHom_comp, sectionNorm_def, normTrivialIso_inv_hom, normFunctor_map_hom]
  simp only [normTensorIso, tensorProductIsoTensor_hom_hom, tensorProductIsoTensor_inv_hom]
  let e := tensorProductObjIso D D.dual
  let e' := tensorProductObjIso B D.dual
  have he : (d ≫ k) ≫ e'.inv = a.inv ≫ (a.hom ≫ d ≫ e.inv) ≫ e.hom ≫ k ≫ e'.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Both sides evaluate module maps into the same tensor model of the norm line.
  change (tensorProduct B D.dual).obj.unitHomEquivTop ((d ≫ k) ≫ e'.inv) =
    (tensorProduct B D.dual).obj.unitHomEquivTop
      (a.inv ≫ (a.hom ≫ d ≫ e.inv) ≫ e.hom ≫ k ≫ e'.inv)
  exact congrArg (tensorProduct B D.dual).obj.unitHomEquivTop he

/-- Sections of the norm line correspond to maps from the direct-image determinant of the
trivial line to that of the given line. This comparison needs no affineness or constant rank. -/
def normSectionsHomEquiv (L : InvertibleSheaf X) :
    Γ(((normFunctor f).obj L).obj, ⊤) ≃ (((pushforwardDetFunctor f).obj (trivial X)).obj ⟶
      ((pushforwardDetFunctor f).obj L).obj) :=
  (((pushforwardDetFunctor f).obj (trivial X)).homEquivSectionsTensorProductDual
    ((pushforwardDetFunctor f).obj L)).symm

/-- The determinant morphism corresponding to a norm section is obtained by the inverse
tensor-dual Hom comparison. -/
theorem normSectionsHomEquiv_apply (L : InvertibleSheaf X) (s : Γ(((normFunctor f).obj L).obj, ⊤)) :
    normSectionsHomEquiv f L s = (((pushforwardDetFunctor f).obj (trivial X)).homEquivUnitHom
      ((pushforwardDetFunctor f).obj L).obj).symm
        (((normFunctor f).obj L).obj.unitHomEquivTop.symm s ≫ (normTensorIso f L).hom.hom) := by
  simp only [normSectionsHomEquiv, normTensorIso, tensorProductIsoTensor_hom_hom]
  exact homEquivSectionsTensorProductDual_symm_apply _ _ s

/-- The section corresponding to a determinant morphism is obtained via the tensor-dual
Hom comparison. -/
theorem normSectionsHomEquiv_symm_apply (L : InvertibleSheaf X)
    (φ : ((pushforwardDetFunctor f).obj (trivial X)).obj ⟶
      ((pushforwardDetFunctor f).obj L).obj) :
    (normSectionsHomEquiv f L).symm φ =
      ((normFunctor f).obj L).obj.unitHomEquivTop
        (((pushforwardDetFunctor f).obj (trivial X)).homEquivUnitHom
          ((pushforwardDetFunctor f).obj L).obj φ ≫ (normTensorIso f L).inv.hom) := by
  simp only [normSectionsHomEquiv, normTensorIso, tensorProductIsoTensor_inv_hom]
  exact homEquivSectionsTensorProductDual_apply _ _ φ

/-- The general determinant comparison sends a section norm to the determinant of the
map representing that section. -/
@[simp] theorem normSectionsHomEquiv_sectionNorm (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    normSectionsHomEquiv f L (sectionNorm f L s) =
      ((pushforwardDetFunctor f).map ((trivialHomEquivSections L).symm s)).hom :=
  (((pushforwardDetFunctor f).obj (trivial X)).homEquivSectionsTensorProductDual
    ((pushforwardDetFunctor f).obj L)).symm_apply_eq.mpr
      (homEquivSectionsTensorProductDual_pushforwardDetFunctor_map f L s).symm

/-- On an affine base where `f` has constant degree `n`, sections of the norm line are linear
maps between the top exterior powers of the sections of the two direct images. -/
def normSectionsEquiv [IsAffine Y] (L : InvertibleSheaf X) {n : ℕ}
    (hn : ∀ y, f.finrank y = n) :
    Γ(((normFunctor f).obj L).obj, ⊤) ≃
      ((⋀[Γ(Y, ⊤)]^n Γ(((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).obj, ⊤)) →ₗ[Γ(Y, ⊤)]
       ⋀[Γ(Y, ⊤)]^n Γ(((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj L)).obj, ⊤)) :=
  let D := (pushforwardDetFunctor f).obj (trivial X)
  let B := (pushforwardDetFunctor f).obj L
  (normSectionsHomEquiv f L).trans <|
    (Scheme.Modules.affineSectionsHomEquiv
      D.obj B.obj).trans <|
      (LinearEquiv.arrowCongr (pushforwardDetSectionsEquiv f (trivial X) (isAffineOpen_top Y) hn)
        (pushforwardDetSectionsEquiv f L (isAffineOpen_top Y) hn)).toEquiv

/-- Evaluate the affine norm comparison by sending a section to a determinant morphism,
then taking sections and conjugating by the exterior-power comparisons. -/
theorem normSectionsEquiv_apply [IsAffine Y] (L : InvertibleSheaf X) {n : ℕ}
    (hn : ∀ y, f.finrank y = n) (s : Γ(((normFunctor f).obj L).obj, ⊤))
    (x : ⋀[Γ(Y, ⊤)]^n Γ(((FiniteLocallyFreeSheaf.pushforward f).obj
      ((toFiniteLocallyFree X).obj (trivial X))).obj, ⊤)) :
    normSectionsEquiv f L hn s x =
      pushforwardDetSectionsEquiv f L (isAffineOpen_top Y) hn
        ((normSectionsHomEquiv f L s).app ⊤
          ((pushforwardDetSectionsEquiv f (trivial X) (isAffineOpen_top Y) hn).symm x)) := by
  let D := (pushforwardDetFunctor f).obj (trivial X)
  let B := (pushforwardDetFunctor f).obj L
  let k := normSectionsHomEquiv f L s
  let a := pushforwardDetSectionsEquiv f (trivial X) (isAffineOpen_top Y) hn
  let b := pushforwardDetSectionsEquiv f L (isAffineOpen_top Y) hn
  -- The composite equivalence evaluates by the defining arrow conjugation.
  unfold normSectionsEquiv
  change LinearEquiv.arrowCongr a b (D.obj.affineSectionsHomEquiv B.obj k) x =
    b (k.app ⊤ (a.symm x))
  rw [LinearEquiv.arrowCongr_apply, Scheme.Modules.affineSectionsHomEquiv_apply]
  exact congrArg b (Scheme.Modules.sectionsFunctor_map_hom_apply ⊤ k (a.symm x))

/-- In the affine description of the norm line, a section norm is the exterior power of the
map on global sections induced by the section. -/
@[simp] theorem normSectionsEquiv_sectionNorm [IsAffine Y] (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) {n : ℕ} (hn : ∀ y, f.finrank y = n) :
    normSectionsEquiv f L hn (sectionNorm f L s) = exteriorPower.map n
      ((Scheme.Modules.sectionsFunctor ⊤).map
        (((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map
          ((trivialHomEquivSections L).symm s)).hom)).hom := by
  let φ := (trivialHomEquivSections L).symm s
  let hY := isAffineOpen_top Y
  apply LinearMap.ext
  intro x
  rw [normSectionsEquiv_apply]
  rw [normSectionsHomEquiv_sectionNorm, pushforwardDetSectionsEquiv_naturality f φ hY hn,
    LinearEquiv.apply_symm_apply]
  -- The exterior-power functor wraps the exterior-power linear map with `ModuleCat.ofHom`.
  rfl

/-- A nowhere vanishing section has a nowhere vanishing norm. -/
theorem nonvanishingLocus_sectionNorm_eq_top (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (hs : L.obj.nonvanishingLocus s = ⊤) :
    ((normFunctor f).obj L).obj.nonvanishingLocus (sectionNorm f L s) = ⊤ := by
  have hIso := Scheme.Modules.isIso_unitHomEquivTop_symm_of_nonvanishingLocus_eq_top hs
  have : IsIso ((trivialHomEquivSections L).symm s) := by
    rw [← ObjectProperty.isIso_hom_iff, trivialHomEquivSections_symm_hom]
    exact IsIso.comp_isIso' (by infer_instance) hIso
  let e : SheafOfModules.unit Y.ringCatSheaf ≅ ((normFunctor f).obj L).obj :=
    (trivialObjIsoUnit Y).symm ≪≫
    (SheafOfModules.isInvertible Y).ι.mapIso
      ((normTrivialIso f).symm ≪≫
        (normFunctor f).mapIso (asIso ((trivialHomEquivSections L).symm s)))
  let one : Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤) := (1 : Γ(Y, ⊤))
  have he : sectionNorm f L s = Scheme.Modules.Hom.app e.hom ⊤ one := by
    have he_hom : e.hom = (trivialObjIsoUnit Y).inv ≫ (normTrivialIso f).inv.hom ≫
        ((normFunctor f).map ((trivialHomEquivSections L).symm s)).hom := by
      -- The inclusion of invertible sheaves sends the composite to its underlying maps.
      rfl
    rw [he_hom, sectionNorm_def, Scheme.Modules.unitHomEquivTop_apply]
    exact (Scheme.Modules.Hom.app_apply _ ⊤ one).symm
  exact (congrArg ((normFunctor f).obj L).obj.nonvanishingLocus he).trans
    ((Scheme.Modules.nonvanishingLocus_hom_app e one).trans
      ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(Y, ⊤))).trans
        (Y.basicOpen_of_isUnit isUnit_one)))

end InvertibleSheaf

namespace LineBundleClass

/-- The norm of a line-bundle class along a finite locally free morphism. -/
def norm : LineBundleClass X → LineBundleClass Y :=
  LineBundleClass.lift (LineBundleClass.mk ∘ (InvertibleSheaf.normFunctor f).obj) fun _ _ ⟨e⟩ ↦
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible Y).ι.mapIso
        ((InvertibleSheaf.normFunctor f).mapIso (ObjectProperty.isoMk _ e))⟩

/-- The norm of a represented class is represented by its norm line. -/
@[simp] theorem norm_mk (L : InvertibleSheaf X) :
    norm f (LineBundleClass.mk L) = LineBundleClass.mk ((InvertibleSheaf.normFunctor f).obj L) :=
  LineBundleClass.lift_mk L

/-- The norm of the identity class is the identity class. -/
@[simp] theorem norm_one : norm f 1 = 1 := by
  rw [← LineBundleClass.mk_trivial (X := X), norm_mk,
    ← LineBundleClass.mk_trivial (X := Y), LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y).ι.mapIso (InvertibleSheaf.normTrivialIso f)⟩

/-- The class of the norm line is the quotient of the two determinant classes. -/
theorem norm_mk_eq_div (L : InvertibleSheaf X) :
    norm f (LineBundleClass.mk L) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((InvertibleSheaf.toFiniteLocallyFree X).obj L))) /
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)))) := by
  rw [norm_mk, InvertibleSheaf.normFunctor_obj, LineBundleClass.mk_tensorProduct, div_eq_mul_inv,
    LineBundleClass.inv_mk, InvertibleSheaf.pushforwardDetFunctor_obj,
    InvertibleSheaf.pushforwardDetFunctor_obj]

/-- The norm along the identity is the identity on line-bundle classes. -/
@[simp] theorem norm_id (c : LineBundleClass X) : norm (𝟙 X) c = c := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [norm_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.normIdIso L)⟩

/-- The norm of a line-bundle class commutes with arbitrary base change. -/
theorem norm_baseChange {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (c : LineBundleClass X) :
    LineBundleClass.pullback g (norm f c) =
      norm f' (LineBundleClass.pullback g' c) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [norm_mk, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    norm_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y').ι.mapIso (InvertibleSheaf.normBaseChangeIso f H L)⟩

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
