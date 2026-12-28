/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import Mathlib.CategoryTheory.Bicategory.Yoneda
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Category.Cat

/-!
# Relative tensoring as a bicategorical action

Relative tensoring sends an internal bimodule to a functor between the corresponding
categories of right modules. Its compositor is the associativity comparison for
successive relative tensor products, oriented from the image of a composite to the
composite of its images. The resulting action is compared with the covariant
representable at the unit algebra by the equivalence with right modules.

* `Bimod.rightModTensorPseudofunctor` is the relative tensor action, with its native
  strong left-module structure on each arrow.
* `Bimod.unitBimodPseudofunctor` is the covariant representable at the unit algebra.
* `Bimod.unitBimodToRightMod` is the comparison with equivalence components.
-/

public section

open CategoryTheory CategoryTheory.Bicategory Limits MonoidalCategory MonoidalOpposite
open scoped Bicategory

namespace Bimod

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] monBicategory

/-- The native relative tensor hom-functor, with functors and transformations bundled in Cat. -/
@[expose] noncomputable def rightModTensorCatHomFunctor (A B : Mon C) :
    (A ⟶ B) ⥤
      (Cat.of (Mod Cᴹᵒᵖ (mop A.X)) ⟶ Cat.of (Mod Cᴹᵒᵖ (mop B.X))) where
  obj V := (rightModTensor V).toCatHom
  map f := NatTrans.toCatHom₂ (rightModTensorMap f)
  map_id V := by
    apply Cat.Hom₂.ext
    exact (rightModTensorFunctor A B).map_id V
  map_comp f g := by
    apply Cat.Hom₂.ext
    exact (rightModTensorFunctor A B).map_comp f g

private theorem rightModTensorMap_associator_oplax {A B D E : Mon C}
    (V : Bimod A B) (W : Bimod B D) (U : Bimod D E) :
    rightModTensorMap (associatorBimod V W U).hom =
      (rightModTensorCompIso (V.tensorBimod W) U).inv ≫
        Functor.whiskerRight (rightModTensorCompIso V W).inv (rightModTensor U) ≫
        (Functor.associator (rightModTensor V) (rightModTensor W) (rightModTensor U)).hom ≫
        Functor.whiskerLeft (rightModTensor V) (rightModTensorCompIso W U).hom ≫
        (rightModTensorCompIso V (W.tensorBimod U)).hom := by
  apply (Iso.eq_inv_comp _).2
  apply (Iso.eq_inv_comp (Functor.isoWhiskerRight (rightModTensorCompIso V W)
    (rightModTensor U))).2
  exact rightModTensorCompIso_hom_pentagon V W U

/-- Relative tensoring by internal bimodules, as a covariant pseudofunctor to categories. -/
@[expose] noncomputable def rightModTensorPseudofunctor : Mon C ⥤ᵖ Cat.{v, max u v} where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors
    (fun A ↦ Cat.of (Mod Cᴹᵒᵖ (mop A.X))) rightModTensorCatHomFunctor
  mapId A := Cat.Hom.isoMk (rightModTensorRegularIso A)
  mapComp V W := Cat.Hom.isoMk (rightModTensorCompIso V W).symm
  map₂_whisker_left V W W' g := by
    apply Cat.Hom₂.ext
    change rightModTensorMap (Bimod.whiskerLeft V g) =
      (rightModTensorCompIso V W).inv ≫
        Functor.whiskerLeft (rightModTensor V) (rightModTensorMap g) ≫
        (rightModTensorCompIso V W').hom
    apply (Iso.eq_inv_comp _).2
    have h := rightModTensorCompIso_hom_naturality (𝟙 V) g
    have hid : Bimod.whiskerRight (𝟙 V) W = 𝟙 (V.tensorBimod W) :=
      Bicategory.id_whiskerRight V W
    simpa [rightModTensorMap, Functor.NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft, hid]
      using h.symm
  map₂_whisker_right {A B D V V'} f W := by
    apply Cat.Hom₂.ext
    change rightModTensorMap (Bimod.whiskerRight f W) =
      (rightModTensorCompIso V W).inv ≫
        Functor.whiskerRight (rightModTensorMap f) (rightModTensor W) ≫
        (rightModTensorCompIso V' W).hom
    apply (Iso.eq_inv_comp _).2
    have h := rightModTensorCompIso_hom_naturality f (𝟙 W)
    have hid : Bimod.whiskerLeft V' (𝟙 W) = 𝟙 (V'.tensorBimod W) :=
      Bicategory.whiskerLeft_id V' W
    simpa [rightModTensorMap, Functor.NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft, hid]
      using h.symm
  map₂_associator V W U := by
    apply Cat.Hom₂.ext
    exact rightModTensorMap_associator_oplax V W U
  map₂_left_unitor {A B} V := by
    apply Cat.Hom₂.ext
    change rightModTensorMap (leftUnitorBimod V).hom =
      (rightModTensorCompIso (regular A) V).inv ≫
        Functor.whiskerRight (rightModTensorRegularIso A).hom (rightModTensor V) ≫
        (Functor.leftUnitor (rightModTensor V)).hom
    exact (Iso.eq_inv_comp _).2 (rightModTensorCompIso_hom_rightModTensorMap_leftUnitorBimod_hom V)
  map₂_right_unitor {A B} V := by
    apply Cat.Hom₂.ext
    change rightModTensorMap (rightUnitorBimod V).hom =
      (rightModTensorCompIso V (regular B)).inv ≫
        Functor.whiskerLeft (rightModTensor V) (rightModTensorRegularIso B).hom ≫
        (Functor.rightUnitor (rightModTensor V)).hom
    exact (Iso.eq_inv_comp _).2 (rightModTensorCompIso_hom_rightModTensorMap_rightUnitorBimod_hom V)

section Comparison

variable {A B D : Mon C} {V V' : Bimod A B}

/-- The action on bimodules is the relative tensor functor. -/
@[simp] theorem rightModTensorPseudofunctor_map (V : Bimod A B) :
    (rightModTensorPseudofunctor.map V).toFunctor = rightModTensor V := rfl

/-- The action on bimodule morphisms is the relative tensor transformation. -/
@[simp] theorem rightModTensorPseudofunctor_map₂ (f : V ⟶ V') :
    (rightModTensorPseudofunctor.map₂ f).toNatTrans = rightModTensorMap f := rfl

/-- The identity comparison is the regular bimodule comparison. -/
@[simp] theorem rightModTensorPseudofunctor_mapId_hom (A : Mon C) :
    (rightModTensorPseudofunctor.mapId A).hom.toNatTrans = (rightModTensorRegularIso A).hom := rfl

/-- The inverse identity comparison is the inverse regular bimodule comparison. -/
@[simp] theorem rightModTensorPseudofunctor_mapId_inv (A : Mon C) :
    (rightModTensorPseudofunctor.mapId A).inv.toNatTrans = (rightModTensorRegularIso A).inv := rfl

/-- The oplax compositor is the inverse of the relative tensor associativity comparison. -/
@[simp] theorem rightModTensorPseudofunctor_mapComp_hom (V : Bimod A B) (W : Bimod B D) :
    (rightModTensorPseudofunctor.mapComp V W).hom.toNatTrans =
      (rightModTensorCompIso V W).inv := rfl

/-- The inverse compositor is the relative tensor associativity comparison. -/
@[simp] theorem rightModTensorPseudofunctor_mapComp_inv (V : Bimod A B) (W : Bimod B D) :
    (rightModTensorPseudofunctor.mapComp V W).inv.toNatTrans =
      (rightModTensorCompIso V W).hom := rfl

attribute [local instance] Mod.rightModLeftAction

/-- The category at an algebra uses the native left action on its right modules. -/
@[instance_reducible] def rightModTensorPseudofunctorObjLeftAction (A : Mon C) :
    MonoidalLeftAction C (rightModTensorPseudofunctor.obj A) :=
  Mod.rightModLeftAction

attribute [local instance] rightModTensorPseudofunctorObjLeftAction

/-- The action on bimodules uses the native strong left module structure. -/
@[instance_reducible] noncomputable def rightModTensorPseudofunctorMapLeftLinear (V : Bimod A B) :
    (rightModTensorPseudofunctor.map V).toFunctor.LeftLinear C :=
  rightModTensorLeftLinear V

/-- The lax lineator of the action on bimodules is the native relative tensor lineator. -/
@[instance_reducible] noncomputable def rightModTensorPseudofunctorMapLaxLeftLinear
    (V : Bimod A B) : (rightModTensorPseudofunctor.map V).toFunctor.LaxLeftLinear C :=
  rightModTensorLaxLeftLinear V

/-- The lax structure used by the linearity lemmas is the restriction of the strong
structure on the same functor. -/
theorem rightModTensorPseudofunctorMapLeftLinear_toLaxLeftLinear (V : Bimod A B) :
    (rightModTensorPseudofunctorMapLeftLinear V).toLaxLeftLinear =
      rightModTensorPseudofunctorMapLaxLeftLinear V := by
  exact rightModTensorLeftLinear_toLaxLeftLinear V

/-- The action on bimodule morphisms is left-linear for the native lineators. -/
theorem isLeftLinear_rightModTensorPseudofunctor_map₂ (f : V ⟶ V') :
    letI := rightModTensorPseudofunctorMapLaxLeftLinear V
    letI := rightModTensorPseudofunctorMapLaxLeftLinear V'
    NatTrans.IsLeftLinear (rightModTensorPseudofunctor.map₂ f).toNatTrans C :=
  isLeftLinear_rightModTensorMap f

/-- The identity comparison is left-linear for the native lineators. -/
theorem isLeftLinear_rightModTensorPseudofunctor_mapId (A : Mon C) :
    letI := rightModTensorPseudofunctorMapLaxLeftLinear (regular A)
    letI : (Cat.Hom.toFunctor (𝟙 (rightModTensorPseudofunctor.obj A))).LaxLeftLinear C :=
      Functor.LaxLeftLinear.id C _
    NatTrans.IsLeftLinear (rightModTensorPseudofunctor.mapId A).hom.toNatTrans C :=
  isLeftLinear_rightModTensorRegularIso_hom A

/-- The oplax compositor is left-linear for the native lineators. -/
theorem isLeftLinear_rightModTensorPseudofunctor_mapComp (V : Bimod A B) (W : Bimod B D) :
    letI := rightModTensorPseudofunctorMapLaxLeftLinear V
    letI := rightModTensorPseudofunctorMapLaxLeftLinear W
    letI := rightModTensorPseudofunctorMapLaxLeftLinear (V.tensorBimod W)
    letI : (rightModTensorPseudofunctor.map V ≫
      rightModTensorPseudofunctor.map W).toFunctor.LaxLeftLinear C :=
      Functor.LaxLeftLinear.comp (rightModTensorPseudofunctor.map V).toFunctor
        (rightModTensorPseudofunctor.map W).toFunctor
    NatTrans.IsLeftLinear (rightModTensorPseudofunctor.mapComp V W).hom.toNatTrans C := by
  let := rightModTensorLaxLeftLinear V
  let := rightModTensorLaxLeftLinear W
  let := rightModTensorLaxLeftLinear (V.tensorBimod W)
  have := isLeftLinear_rightModTensorCompIso_hom V W
  exact inferInstanceAs (NatTrans.IsLeftLinear (rightModTensorCompIso V W).inv C)

end Comparison

/-- The covariant representable at the unit algebra sends an algebra to its category of
bimodules out of that algebra. -/
@[expose] noncomputable def unitBimodPseudofunctor : Mon C ⥤ᵖ Cat.{v, max u v} where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors
    (fun A ↦ Cat.of (Mon.mk (𝟙_ C) ⟶ A))
    (Bicategory.postcomposingCat (Mon.mk (𝟙_ C)))
  mapId A := Bicategory.rightUnitorNatIsoCat (Mon.mk (𝟙_ C)) A
  mapComp V W := (Bicategory.associatorNatIsoLeftCat (Mon.mk (𝟙_ C)) V W).symm
  map₂_whisker_left V W W' g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    exact Bicategory.comp_whiskerLeft_symm M V g
  map₂_whisker_right f W := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    exact Bicategory.whisker_assoc_symm M f W
  map₂_associator V W U := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    change Bicategory.whiskerLeft M (Bicategory.associator V W U).hom =
      (Bicategory.associator M (V ≫ W) U).inv ≫
        Bicategory.whiskerRight (Bicategory.associator M V W).inv U ≫
        𝟙 _ ≫
        (Bicategory.associator (M ≫ V) W U).hom ≫
        (Bicategory.associator M V (W ≫ U)).hom
    rw [Category.id_comp]
    erw [Bicategory.pentagon_inv_inv_hom_hom_inv_assoc, Iso.inv_hom_id, Category.comp_id]
  map₂_left_unitor V := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    change Bicategory.whiskerLeft M (Bicategory.leftUnitor V).hom =
      (Bicategory.associator M (𝟙 _) V).inv ≫
        Bicategory.whiskerRight (Bicategory.rightUnitor M).hom V ≫ 𝟙 _
    rw [Category.comp_id]
    exact (Bicategory.triangle_assoc_comp_right M V).symm
  map₂_right_unitor V := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    change Bicategory.whiskerLeft M (Bicategory.rightUnitor V).hom =
      (Bicategory.associator M V (𝟙 _)).inv ≫ (Bicategory.rightUnitor (M ≫ V)).hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact Bicategory.whiskerLeft_rightUnitor M V

section RepresentableComparison

variable {A B D : Mon C}

local notation "𝟙ₘ" => Mon.mk (𝟙_ C)

/-- The comparison between postcomposition and relative tensoring is induced by the unit
of the equivalence between bimodules out of the unit algebra and right modules. -/
noncomputable def unitBimodRightModNaturality (V : Bimod A B) :
    Bicategory.postcomp (𝟙ₘ) V ⋙ (rightModEquivalence B).functor ≅
      (rightModEquivalence A).functor ⋙ rightModTensor V := by
  let F := Bicategory.postcomp (𝟙ₘ) V ⋙ (rightModEquivalence B).functor
  exact (Functor.leftUnitor F).symm ≪≫
    Functor.isoWhiskerRight (rightModEquivalence A).unitIso F

@[simp]
private theorem unitBimodRightModNaturality_hom_app (V : Bimod A B) (M : Bimod (𝟙ₘ) A) :
    (unitBimodRightModNaturality V).hom.app M =
      (rightModEquivalence B).functor.map
        (Bimod.whiskerRight ((rightModEquivalence A).unitIso.hom.app M) V) := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

private theorem unitBimodRightModNaturality_id (A : Mon C) (M : Bimod (𝟙ₘ) A) :
    (unitBimodRightModNaturality (regular A)).hom.app M ≫
      (rightModTensorRegularIso A).hom.app ((rightModEquivalence A).functor.obj M) =
    (rightModEquivalence A).functor.map (rightUnitorBimod M).hom := by
  let e := rightModEquivalence A
  let N := e.inverse.obj (e.functor.obj M)
  rw [unitBimodRightModNaturality_hom_app]
  change e.functor.map (Bimod.whiskerRight (e.unitIso.hom.app M) (regular A)) ≫
      (e.functor.map (rightUnitorBimod N).hom ≫ e.counitIso.hom.app (e.functor.obj M)) =
    e.functor.map (rightUnitorBimod M).hom
  have h : Bimod.whiskerRight (e.unitIso.hom.app M) (regular A) ≫
      (rightUnitorBimod N).hom = (rightUnitorBimod M).hom ≫ e.unitIso.hom.app M :=
    Bicategory.rightUnitor_naturality (B := Mon C) (a := 𝟙ₘ) (b := A) (e.unitIso.hom.app M)
  erw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    Equivalence.functor_unitIso_comp, Category.comp_id]

private theorem unitBimodRightModNaturality_comp (V : Bimod A B) (W : Bimod B D)
    (M : Bimod (𝟙ₘ) A) :
    (unitBimodRightModNaturality (V.tensorBimod W)).hom.app M ≫
      (rightModTensorCompIso V W).inv.app ((rightModEquivalence A).functor.obj M) =
    (rightModEquivalence D).functor.map (associatorBimod M V W).inv ≫
      (unitBimodRightModNaturality W).hom.app (M.tensorBimod V) ≫
        (rightModTensor W).map ((unitBimodRightModNaturality V).hom.app M) := by
  let eA := rightModEquivalence A
  let eB := rightModEquivalence B
  let eD := rightModEquivalence D
  let N := eA.inverse.obj (eA.functor.obj M)
  let u := eA.unitIso.hom.app M
  let v := Bimod.whiskerRight u V
  simp only [unitBimodRightModNaturality_hom_app]
  change eD.functor.map (Bimod.whiskerRight u (V.tensorBimod W)) ≫
      (eD.functor.map (associatorBimod N V W).inv ≫
        eD.functor.map (Bimod.whiskerRight (eB.unitIso.hom.app (N.tensorBimod V)) W)) =
    eD.functor.map (associatorBimod M V W).inv ≫
      eD.functor.map (Bimod.whiskerRight (eB.unitIso.hom.app (M.tensorBimod V)) W) ≫
        eD.functor.map (Bimod.whiskerRight (eB.inverse.map (eB.functor.map v)) W)
  simp only [← Functor.map_comp]
  congr 1
  have hα : Bimod.whiskerRight u (V.tensorBimod W) ≫ (associatorBimod N V W).inv =
      (associatorBimod M V W).inv ≫ Bimod.whiskerRight v W :=
    Bicategory.associator_inv_naturality_left (B := Mon C) (a := 𝟙ₘ) (b := A) (c := B)
      (d := D) u V W
  have h := eB.unitIso.hom.naturality v
  change v ≫ eB.unitIso.hom.app (N.tensorBimod V) =
    eB.unitIso.hom.app (M.tensorBimod V) ≫ eB.inverse.map (eB.functor.map v) at h
  have hW := congrArg (fun k ↦ Bimod.whiskerRight k W) h
  rw [← Category.assoc, hα, Category.assoc]
  congr 1
  calc
    _ = Bimod.whiskerRight (v ≫ eB.unitIso.hom.app (N.tensorBimod V)) W :=
      (Bicategory.comp_whiskerRight (B := Mon C) v (eB.unitIso.hom.app (N.tensorBimod V)) W).symm
    _ = _ := hW
    _ = _ := Bicategory.comp_whiskerRight (B := Mon C) (eB.unitIso.hom.app (M.tensorBimod V))
      (eB.inverse.map (eB.functor.map v)) W

/-- The covariant representable at the unit algebra compares strongly to the relative tensor
action, with the right-module equivalence at each algebra. -/
noncomputable def unitBimodToRightMod :
    Pseudofunctor.StrongTrans (unitBimodPseudofunctor (C := C)) rightModTensorPseudofunctor where
  app A := (rightModEquivalence A).functor.toCatHom
  naturality V := Cat.Hom.isoMk (unitBimodRightModNaturality V)
  naturality_naturality {A B V V'} f := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext M
    change Bimod (𝟙ₘ) A at M
    change (rightModEquivalence B).functor.map (Bicategory.whiskerLeft M f) ≫
        (unitBimodRightModNaturality V').hom.app M =
      (unitBimodRightModNaturality V).hom.app M ≫
        (rightModEquivalence B).functor.map
          (Bicategory.whiskerLeft ((rightModEquivalence A).inverse.obj
            ((rightModEquivalence A).functor.obj M)) f)
    rw [unitBimodRightModNaturality_hom_app, unitBimodRightModNaturality_hom_app]
    erw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (rightModEquivalence B).functor.map
      (Bicategory.whisker_exchange ((rightModEquivalence A).unitIso.hom.app M) f)
  naturality_id A := by
    apply Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
    exact unitBimodRightModNaturality_id A
  naturality_comp V W := by
    apply Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators
    exact unitBimodRightModNaturality_comp V W

/-- The component of the comparison at an algebra is the forward functor of the right-module
equivalence. The inverse is `(rightModEquivalence A).inverse`. -/
@[simp] theorem unitBimodToRightMod_app (A : Mon C) :
    (unitBimodToRightMod.app A).toFunctor = (rightModEquivalence A).functor := by
  unfold unitBimodToRightMod
  rfl

end RepresentableComparison

end Bimod
