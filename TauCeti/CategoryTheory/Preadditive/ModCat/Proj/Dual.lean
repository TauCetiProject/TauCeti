/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Basic
import Mathlib.Algebra.Group.Shrink
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.MorphismProperty.Retract
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.CategoryTheory.Preadditive.Opposite

/-!
# Duality of finitely generated projective modules

For a finitely generated projective left module `P` over a preadditive category `C`,
its dual is the right module with values `Hom(P, Hom(-, X))`. These groups fit in
the hom universe of `C`, since a map out of `P` is determined by its values on
finitely many generators. The regular dual exchanges left and right finitely generated
projectives, and exchanges the two Yoneda embeddings. When `C` is essentially small
in its hom universe, the tensor of the dual with a left module `M` is canonically
identified with `Hom(P, M)`. Dualizing both ends of a presentation `P₁ ⟶ P₀` gives the dual
presentation `P₀^∨ ⟶ P₁^∨`, and `ModCat.projDualArrow` is the resulting contravariant
equivalence between presentations over `C` and over `Cᵒᵖ`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161,
  §6, pp. 31–32, equation (8), the biduality discussion, and the tensor–Hom comparison.
-/

public section

open CategoryTheory CategoryTheory.Idempotents Limits Opposite

noncomputable section

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

private def homGroup (P : (proj C).FullSubcategory) (M : ModCat.{v} C) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (Shrink.{v} (P.obj ⟶ M))

private def homGroupEquiv (P : (proj C).FullSubcategory) (M : ModCat.{v} C) :
    homGroup P M ≃+ (P.obj ⟶ M) :=
  Shrink.addEquiv

@[local ext]
private theorem homGroup_hom_ext {P : (proj C).FullSubcategory} {M : ModCat.{v} C}
    {A : AddCommGrpCat.{v}} {f g : A ⟶ homGroup P M}
    (h : ∀ a, homGroupEquiv P M (f a) = homGroupEquiv P M (g a)) : f = g :=
  AddCommGrpCat.ext fun a ↦ (homGroupEquiv P M).injective (h a)

private def homGroupMap {P Q : (proj C).FullSubcategory} (f : Q ⟶ P) {M N : ModCat.{v} C}
    (g : M ⟶ N) : homGroup P M ⟶ homGroup Q N :=
  AddCommGrpCat.ofHom <|
    (homGroupEquiv Q N).symm.toAddMonoidHom.comp
      ((Preadditive.rightComp _ g).comp
        ((Preadditive.leftComp _ f.hom).comp (homGroupEquiv P M).toAddMonoidHom))

private theorem homGroupMap_apply {P Q : (proj C).FullSubcategory}
    (f : Q ⟶ P) {M N : ModCat.{v} C} (g : M ⟶ N) (a : homGroup P M) :
    homGroupEquiv Q N (homGroupMap f g a) = f.hom ≫ homGroupEquiv P M a ≫ g := by
  -- The concrete-category coercion hides the transport by the inverse additive equivalence.
  change homGroupEquiv Q N ((homGroupEquiv Q N).symm _) = _
  exact AddEquiv.apply_symm_apply _ _

private theorem homGroupMap_id (P : (proj C).FullSubcategory) (M : ModCat.{v} C) :
    homGroupMap (𝟙 P) (𝟙 M) = 𝟙 (homGroup P M) := by
  apply homGroup_hom_ext
  intro a
  simp only [homGroupMap_apply, ObjectProperty.FullSubcategory.id_hom, Category.id_comp,
    Category.comp_id, ConcreteCategory.id_apply]

private theorem homGroupMap_comp {P Q S : (proj C).FullSubcategory} (f : Q ⟶ P) (g : S ⟶ Q)
    {M N L : ModCat.{v} C} (s : M ⟶ N) (t : N ⟶ L) :
    homGroupMap (g ≫ f) (s ≫ t) = homGroupMap f s ≫ homGroupMap g t := by
  apply homGroup_hom_ext
  intro a
  simp only [ConcreteCategory.comp_apply, homGroupMap_apply,
    ObjectProperty.FullSubcategory.comp_hom, Category.assoc]

private theorem homGroupMap_add_left {P Q : (proj C).FullSubcategory} (f g : Q ⟶ P)
    {M N : ModCat.{v} C} (h : M ⟶ N) :
    homGroupMap (f + g) h = homGroupMap f h + homGroupMap g h := by
  apply homGroup_hom_ext
  intro a
  simp only [AddCommGrpCat.hom_add_apply, map_add, homGroupMap_apply]
  rw [← ObjectProperty.ι_map (f := f + g), (proj C).ι.map_add]
  simp only [ObjectProperty.ι_map, Preadditive.add_comp]

private abbrev dualValue (P : (proj C).FullSubcategory) (X : C) :=
  homGroup P ((yoneda C).obj X)

private abbrev dualValueEquiv (P : (proj C).FullSubcategory) (X : C) :=
  homGroupEquiv P ((yoneda C).obj X)

private abbrev dualValueMap {P Q : (proj C).FullSubcategory} (f : Q ⟶ P) {X Y : C}
    (g : X ⟶ Y) :=
  homGroupMap f ((yoneda C).map g)

private abbrev rightDual :
    (proj C).FullSubcategoryᵒᵖ ⥤ ModCat.{v} Cᵒᵖ :=
  let e := unopUnop C
  {
    obj P := ⟨{
      obj X := dualValue P.unop (e.obj X)
      map g := dualValueMap (𝟙 P.unop) (e.map g)
      map_id X := by
        simpa only [e.map_id, (yoneda C).map_id, dualValueMap] using
          homGroupMap_id P.unop ((yoneda C).obj (e.obj X))
      map_comp f g := by
        simpa only [e.map_comp, (yoneda C).map_comp, Category.id_comp, dualValueMap] using
          homGroupMap_comp (𝟙 P.unop) (𝟙 P.unop) ((yoneda C).map (e.map f))
            ((yoneda C).map (e.map g)) },
      (additiveFunctor_iff _).2 ⟨by
        intro X Y f g
        apply homGroup_hom_ext
        intro a
        simp only [AddCommGrpCat.hom_add_apply, homGroupMap_apply, e.map_add, (yoneda C).map_add,
          ObjectProperty.FullSubcategory.id_hom, Category.id_comp, Preadditive.comp_add, map_add]⟩⟩
    map {P Q} f := ObjectProperty.homMk {
      app X := dualValueMap f.unop (𝟙 (e.obj X))
      naturality {X Y} g := homGroup_hom_ext fun a ↦ by
        simp only [ConcreteCategory.comp_apply, homGroupMap_apply,
          ObjectProperty.FullSubcategory.id_hom, (yoneda C).map_id, Category.id_comp,
          Category.comp_id, Category.assoc] }
    map_id P := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦
      by simpa only [unop_id, (yoneda C).map_id, dualValueMap, ObjectProperty.homMk_hom,
        ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] using
        homGroupMap_id P.unop ((yoneda C).obj (e.obj X))))
    map_comp {P Q S} f g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦
      by simpa only [unop_comp, (yoneda C).map_id, dualValueMap, Category.id_comp,
        ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] using
        homGroupMap_comp f.unop g.unop (𝟙 ((yoneda C).obj (e.obj X))) (𝟙 _))) }

private instance : (rightDual (C := C)).Additive where
  map_add {P Q} f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    rw [← ObjectProperty.ι_map (f := rightDual.map f + rightDual.map g),
      (additiveFunctor (Cᵒᵖ)ᵒᵖ AddCommGrpCat.{v}).ι.map_add, NatTrans.app_add]
    simpa only [ObjectProperty.homMk_hom, ObjectProperty.ι_map, dualValueMap, unop_add] using
      homGroupMap_add_left f.unop g.unop ((yoneda C).map (𝟙 ((unopUnop C).obj X)))

private def dualYonedaValueEquiv (X : Cᵒᵖ) (Y : Cᵒᵖᵒᵖ) :
    dualValue ((projYoneda C).obj X.unop) Y.unop.unop ≃+ (Y.unop ⟶ X) :=
  (dualValueEquiv _ _).trans (yonedaHomEquiv.trans
    { toEquiv := (opEquiv Y.unop X).symm
      map_add' := fun f g ↦ op_add C f g })

private theorem dualYonedaValueEquiv_unop (X : Cᵒᵖ) (Y : Cᵒᵖᵒᵖ)
    (a : dualValue ((projYoneda C).obj X.unop) Y.unop.unop) :
    (dualYonedaValueEquiv X Y a).unop = yonedaHomEquiv (dualValueEquiv _ _ a) := rfl

-- Between representables, a value map of the dual composes on both sides under Yoneda.
private theorem yonedaHomEquiv_dualValueMap {X X' : C} (f : X' ⟶ X) {Y Z : C} (g : Y ⟶ Z)
    (a : dualValue ((projYoneda C).obj X) Y) :
    yonedaHomEquiv (dualValueEquiv _ Z (dualValueMap ((projYoneda C).map f) g a)) =
      f ≫ yonedaHomEquiv (dualValueEquiv _ Y a) ≫ g := by
  -- Write the dual element as the Yoneda image of an arrow; then both sides are that arrow
  -- composed with `f` and `g`.
  obtain ⟨b, hb⟩ := (yoneda C).map_surjective (dualValueEquiv _ Y a)
  rw [homGroupMap_apply, ← ObjectProperty.ι_map (f := (projYoneda C).map f),
    ObjectProperty.ι_obj_lift_map, ← hb, ← Functor.map_comp, ← Functor.map_comp,
    yonedaHomEquiv_yoneda_map, yonedaHomEquiv_yoneda_map]

private def dualYonedaObjIso (X : Cᵒᵖ) :
    (rightDual (C := C)).obj (op ((projYoneda C).obj X.unop)) ≅ (yoneda Cᵒᵖ).obj X := by
  apply (additiveFunctor _ _).fullyFaithfulι.preimageIso
  refine NatIso.ofComponents (fun Y ↦ (dualYonedaValueEquiv X Y).toAddCommGrpIso)
    (fun {Y Z} g ↦ ?_)
  apply AddCommGrpCat.ext
  intro a
  apply Quiver.Hom.unop_inj
  -- Expose the value maps under the concrete functor coercions before using Yoneda.
  change (dualYonedaValueEquiv X Z (dualValueMap (𝟙 _) g.unop.unop a)).unop =
    (g.unop ≫ dualYonedaValueEquiv X Y a).unop
  rw [dualYonedaValueEquiv_unop, ← (projYoneda C).map_id, yonedaHomEquiv_dualValueMap, unop_comp,
    dualYonedaValueEquiv_unop, Category.id_comp]

private def dualYonedaIso :
    (projYoneda C).op ⋙ rightDual (C := C) ≅ yoneda Cᵒᵖ := by
  refine NatIso.ofComponents dualYonedaObjIso (fun {X Y} f ↦ ?_)
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Z
  apply AddCommGrpCat.ext
  intro a
  apply Quiver.Hom.unop_inj
  -- Expose the components to compare both maps by Yoneda evaluation.
  change (dualYonedaValueEquiv Y Z
      (dualValueMap ((projYoneda C).map f.unop) (𝟙 _) a)).unop =
    (dualYonedaValueEquiv X Z a ≫ f).unop
  rw [dualYonedaValueEquiv_unop, yonedaHomEquiv_dualValueMap, unop_comp, dualYonedaValueEquiv_unop]
  exact congrArg (f.unop ≫ ·) (Category.comp_id _)

local instance : HasFiniteBiproducts (proj C).FullSubcategoryᵒᵖ :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

private theorem exists_retract_biproduct_projYoneda_op (P : (proj C).FullSubcategoryᵒᵖ) :
    ∃ (n : ℕ) (X : Fin n → Cᵒᵖ),
      Nonempty (Retract P (⨁ fun i ↦ (projYoneda C).op.obj (X i))) := by
  obtain ⟨F, hF, ⟨r⟩⟩ := proj_iff_exists_retract_finiteFree.mp P.unop.property
  obtain ⟨n, X, ⟨e⟩⟩ := isFiniteFree_iff_exists_iso_biproduct.mp hF
  let Y := (projYoneda C).obj ∘ X
  let L := ∐ Y
  let c : (proj C).ι.obj L ≅ ⨁ (yoneda C).obj ∘ X :=
    (asIso (sigmaComparison (proj C).ι Y)).symm ≪≫
      (biproduct.isoCoproduct ((yoneda C).obj ∘ X)).symm
  let s := r.trans (e ≪≫ c.symm).retract
  let t : Retract P.unop L :=
    ⟨ObjectProperty.homMk s.i, ObjectProperty.homMk s.r, ObjectProperty.hom_ext _ s.retract⟩
  exact ⟨n, op ∘ X, ⟨t.op.trans
    (opCoproductIsoProduct Y ≪≫ (biproduct.isoProduct _).symm).retract⟩⟩

private theorem proj_rightDual_obj (P : (proj C).FullSubcategoryᵒᵖ) :
    proj Cᵒᵖ (rightDual.obj P) := by
  obtain ⟨n, X, ⟨r⟩⟩ := exists_retract_biproduct_projYoneda_op P
  let e := rightDual.mapBiproduct (fun i ↦ (projYoneda C).op.obj (X i)) ≪≫
    biproduct.mapIso (fun i ↦ dualYonedaObjIso (X i))
  exact proj_iff_exists_retract_finiteFree.mpr
    ⟨_, isFiniteFree_biproduct_yoneda X, ⟨(r.map rightDual).trans e.retract⟩⟩

variable (C) in
/-- Contravariant duality on finitely generated projectives, with values
`Hom(P, Hom(-, X))` at `X`. -/
def projDualFunctor : (proj C).FullSubcategoryᵒᵖ ⥤ (proj Cᵒᵖ).FullSubcategory :=
  (proj Cᵒᵖ).lift rightDual proj_rightDual_obj

instance : (projDualFunctor C).Additive := by
  let e := (proj Cᵒᵖ).liftCompιIso rightDual proj_rightDual_obj
  let : (projDualFunctor C ⋙ (proj Cᵒᵖ).ι).Additive := Functor.additive_of_iso e.symm
  exact Functor.additive_of_comp_faithful _ (proj Cᵒᵖ).ι

/-- The dual of a representable is the opposite representable, naturally in its
representing object. -/
def projDualYonedaIso :
    (projYoneda C).op ⋙ projDualFunctor C ≅ projYoneda Cᵒᵖ := by
  refine NatIso.ofComponents (fun X ↦ (proj Cᵒᵖ).isoMk (dualYonedaObjIso X))
    (fun {X Y} f ↦ ?_)
  exact ObjectProperty.hom_ext _ (dualYonedaIso.hom.naturality f)

private def karoubiMatOpEquivProjOp (C : Type u) [Category.{v} C] [Preadditive C] :
    Karoubi (Mat_ Cᵒᵖ) ≌ (proj C).FullSubcategoryᵒᵖ := by
  let H := (projYoneda C).op
  let F := H.liftToBiproducts
  let G := (functorExtension (Mat_ Cᵒᵖ) (proj C).FullSubcategoryᵒᵖ).obj F
  let hF : F.FullyFaithful := (Functor.FullyFaithful.ofFullyFaithful H).liftToBiproducts
  let hG : G.FullyFaithful := hF.functorExtension
  letI : G.Full := hG.full
  letI : G.Faithful := hG.faithful
  letI : G.EssSurj := ⟨fun P ↦ by
    rw [hF.essImage_functorExtension]
    obtain ⟨n, X, ⟨r⟩⟩ := exists_retract_biproduct_projYoneda_op P
    let M : Mat_ Cᵒᵖ := ⟨Fin n, X⟩
    exact ⟨F.obj M, F.obj_mem_essImage M, ⟨r.trans (H.liftToBiproductsObjIso M).symm.retract⟩⟩⟩
  letI : G.IsEquivalence := {}
  exact G.asEquivalence

private def toKaroubiCompKaroubiMatOpEquivProjOpIso :
    toKaroubi (Mat_ Cᵒᵖ) ⋙ (karoubiMatOpEquivProjOp C).functor ≅
      (projYoneda C).op.liftToBiproducts :=
  ((projYoneda C).op.liftToBiproducts).toKaroubiCompFunctorExtensionIso

private def karoubiMatCompProjDualIso :
    (karoubiMatOpEquivProjOp C).functor ⋙ projDualFunctor C ≅
      (karoubiMatEquivProj Cᵒᵖ).functor := by
  let L := (projYoneda C).op.liftToBiproducts ⋙ projDualFunctor C
  let F := projYoneda Cᵒᵖ
  let e := F.liftToBiproductsUnique L
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((projYoneda C).op.embeddingLiftToBiproductsIso) _ ≪≫
      projDualYonedaIso)
  exact whiskeringLeftObjToKaroubiFullyFaithful.preimageIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight toKaroubiCompKaroubiMatOpEquivProjOpIso _ ≪≫
      e ≪≫ (karoubiMatEquivProjLiftIso Cᵒᵖ).symm)

instance : (projDualFunctor C).IsEquivalence := by
  let F := (karoubiMatOpEquivProjOp C).functor
  let : (F ⋙ projDualFunctor C).IsEquivalence :=
    Functor.isEquivalence_of_iso karoubiMatCompProjDualIso.symm
  exact Functor.isEquivalence_of_comp_left F (projDualFunctor C)

variable (C) in
/-- Finitely generated projectives over `C` and `Cᵒᵖ` are contravariantly equivalent
by the regular dual. This construction works in the hom universe of `C`. -/
def projDual : (proj C).FullSubcategoryᵒᵖ ≌ (proj Cᵒᵖ).FullSubcategory :=
  (projDualFunctor C).asEquivalence

/-- The forward functor of the equivalence is the regular dual functor. -/
@[simp]
theorem projDual_functor : (projDual C).functor = projDualFunctor C := (rfl)

variable (C) in
/-- Dualizing presentations: a presentation `P₁ ⟶ P₀` in `proj C` goes to the dual presentation
`P₀^∨ ⟶ P₁^∨` in `proj Cᵒᵖ`, contravariantly in the presentation. It reverses the arrow
(`Comma.opFunctor`) and applies the duality `projDualFunctor C` to the result. -/
@[expose]
def projDualArrow :
    (Arrow (proj C).FullSubcategory)ᵒᵖ ⥤ Arrow (proj Cᵒᵖ).FullSubcategory :=
  (Comma.opFunctor (𝟭 _) (𝟭 _)).leftOp ⋙ (projDualFunctor C).mapArrow

/-- The source of the dual presentation is the dual of the target. -/
@[simp]
theorem projDualArrow_obj_left (f : (Arrow (proj C).FullSubcategory)ᵒᵖ) :
    ((projDualArrow C).obj f).left = (projDualFunctor C).obj (op f.unop.right) :=
  rfl

/-- The target of the dual presentation is the dual of the source. -/
@[simp]
theorem projDualArrow_obj_right (f : (Arrow (proj C).FullSubcategory)ᵒᵖ) :
    ((projDualArrow C).obj f).right = (projDualFunctor C).obj (op f.unop.left) :=
  rfl

/-- The dual presentation is the dual of the presentation. -/
@[simp]
theorem projDualArrow_obj_hom (f : (Arrow (proj C).FullSubcategory)ᵒᵖ) :
    ((projDualArrow C).obj f).hom = (projDualFunctor C).map f.unop.hom.op :=
  rfl

/-- The source component of the dual of a morphism of presentations. -/
@[simp]
theorem projDualArrow_map_left {f g : (Arrow (proj C).FullSubcategory)ᵒᵖ} (a : f ⟶ g) :
    ((projDualArrow C).map a).left = (projDualFunctor C).map a.unop.right.op :=
  rfl

/-- The target component of the dual of a morphism of presentations. -/
@[simp]
theorem projDualArrow_map_right {f g : (Arrow (proj C).FullSubcategory)ᵒᵖ} (a : f ⟶ g) :
    ((projDualArrow C).map a).right = (projDualFunctor C).map a.unop.left.op :=
  rfl

instance : (projDualArrow C).Additive where
  -- After `simp` both sides are the same sum of components; the closing `rfl` identifies the
  -- addition of `Arrow` morphisms componentwise with that of the full subcategory.
  map_add {f g a b} := Arrow.hom_ext _ _ (by simp; rfl) (by simp; rfl)

/-- Dualizing presentations is an equivalence: it reverses arrows by `Comma.opEquiv`, then
applies the arrow equivalence induced by the duality `projDualFunctor C`. -/
instance : (projDualArrow C).IsEquivalence :=
  ((Comma.opEquiv (𝟭 (proj C).FullSubcategory) (𝟭 _)).leftOp.trans
    (Functor.mapArrowEquivalence (projDualFunctor C).asEquivalence)).isEquivalence_functor

/-- At `X`, the dual is the additive group of maps from `P` to the left representable at `X`. -/
def projDualValueEquiv (P : (proj C).FullSubcategory) (X : C) :
    ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X)) ≃+
      (P.obj ⟶ (yoneda C).obj X) :=
  dualValueEquiv P X

-- The values and maps of the dual are `homGroup` and `homGroupMap` by definition, so the
-- two helpers below restate `homGroupMap_apply` on the dual.
private theorem projDualValueEquiv_obj_map_apply (P : (proj C).FullSubcategory) {X Y : C}
    (g : X ⟶ Y) (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X))) :
    projDualValueEquiv P Y (((projDualFunctor C).obj (op P)).obj.obj.map g.op.op a) =
      (𝟙 P : P ⟶ P).hom ≫ projDualValueEquiv P X a ≫ (yoneda C).map g :=
  homGroupMap_apply (𝟙 P) ((yoneda C).map g) a

private theorem projDualValueEquiv_map_app_apply {P Q : (proj C).FullSubcategory} (f : P ⟶ Q)
    (X : C) (a : ((projDualFunctor C).obj (op Q)).obj.obj.obj (op (op X))) :
    projDualValueEquiv P X (((projDualFunctor C).map f.op).hom.hom.app (op (op X)) a) =
      f.hom ≫ projDualValueEquiv Q X a ≫ (yoneda C).map (𝟙 X) :=
  homGroupMap_apply f ((yoneda C).map (𝟙 X)) a

/-- The right module action on the dual postcomposes with Yoneda. -/
@[simp]
theorem projDualValueEquiv_obj_map (P : (proj C).FullSubcategory) {X Y : C} (g : X ⟶ Y)
    (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X))) :
    projDualValueEquiv P Y (((projDualFunctor C).obj (op P)).obj.obj.map g.op.op a) =
      projDualValueEquiv P X a ≫ (yoneda C).map g := by
  rw [projDualValueEquiv_obj_map_apply, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]

/-- Dualizing a morphism between projectives acts by precomposition. -/
@[simp]
theorem projDualValueEquiv_map_app {P Q : (proj C).FullSubcategory} (f : P ⟶ Q) (X : C)
    (a : ((projDualFunctor C).obj (op Q)).obj.obj.obj (op (op X))) :
    projDualValueEquiv P X (((projDualFunctor C).map f.op).hom.hom.app (op (op X)) a) =
      f.hom ≫ projDualValueEquiv Q X a := by
  rw [projDualValueEquiv_map_app_apply, (yoneda C).map_id, Category.comp_id]

/-- Postcomposition with Yoneda corresponds, on the dual, to the right module action. -/
theorem projDualValueEquiv_symm_comp_yoneda_map (P : (proj C).FullSubcategory) {X Y : C}
    (g : X ⟶ Y) (x : P.obj ⟶ (yoneda C).obj X) :
    (projDualValueEquiv P Y).symm (x ≫ (yoneda C).map g) =
      ((projDualFunctor C).obj (op P)).obj.obj.map g.op.op ((projDualValueEquiv P X).symm x) := by
  rw [AddEquiv.symm_apply_eq, projDualValueEquiv_obj_map, AddEquiv.apply_symm_apply]

/-- Precomposition with a morphism between projectives corresponds to its dual. -/
theorem projDualValueEquiv_symm_comp {P Q : (proj C).FullSubcategory} (f : P ⟶ Q) (X : C)
    (x : Q.obj ⟶ (yoneda C).obj X) :
    (projDualValueEquiv P X).symm (f.hom ≫ x) =
      ((projDualFunctor C).map f.op).hom.hom.app (op (op X)) ((projDualValueEquiv Q X).symm x) := by
  rw [AddEquiv.symm_apply_eq, projDualValueEquiv_map_app, AddEquiv.apply_symm_apply]

-- The component is `dualYonedaValueEquiv` by definition: `rfl` unfolds `projDualYonedaIso`
-- (`NatIso.ofComponents` of `ObjectProperty.isoMk`), then `dualYonedaObjIso` (a `preimageIso`
-- along the fully faithful inclusion `fullyFaithfulι`, of `NatIso.ofComponents`), and finally
-- `AddEquiv.toAddCommGrpIso`. The private `dualYonedaObjIso` has no component simp lemma,
-- so this lemma records the unfolding once for `projDualYonedaIso_hom_app_apply`.
private theorem projDualYonedaIso_hom_app_eq (X Y : C)
    (a : ((projDualFunctor C).obj (op ((projYoneda C).obj X))).obj.obj.obj (op (op Y))) :
    ConcreteCategory.hom
      (X := ((projDualFunctor C).obj (op ((projYoneda C).obj X))).obj.obj.obj (op (op Y)))
      (Y := (preadditiveYoneda.obj (op X)).obj (op (op Y)))
      ((projDualYonedaIso.hom.app (op X)).hom.hom.app (op (op Y))) a =
      dualYonedaValueEquiv (op X) (op (op Y)) a := (rfl)

/-- The comparison at a representable evaluates the dual map at the representing identity. -/
@[simp]
theorem projDualYonedaIso_hom_app_apply (X Y : C)
    (a : ((projDualFunctor C).obj (op ((projYoneda C).obj X))).obj.obj.obj (op (op Y))) :
    ConcreteCategory.hom
      (X := ((projDualFunctor C).obj (op ((projYoneda C).obj X))).obj.obj.obj (op (op Y)))
      (Y := (preadditiveYoneda.obj (op X)).obj (op (op Y)))
      ((projDualYonedaIso.hom.app (op X)).hom.hom.app (op (op Y))) a =
      (yonedaHomEquiv (projDualValueEquiv ((projYoneda C).obj X) Y a)).op := by
  rw [projDualYonedaIso_hom_app_eq X Y a]
  exact Quiver.Hom.unop_inj (dualYonedaValueEquiv_unop (op X) (op (op Y)) a)

section Tensor

private def tensorEvaluationPairing (P : (proj C).FullSubcategory) (M : ModCat.{v} C) (X : C) :
    ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X)) →ₗ[ℤ]
      M.obj.obj (op X) →ₗ[ℤ] homGroup P M :=
  let b := ((Preadditive.compHom.comp (projDualValueEquiv P X).toAddMonoidHom).compl₂
    (yonedaHomEquiv (X := X) (M := M)).symm.toAddMonoidHom).compr₂
      (homGroupEquiv P M).symm.toAddMonoidHom
  ((addMonoidHomLequivInt ℤ).toAddMonoidHom.comp b).toIntLinearMap

private theorem tensorEvaluationPairing_apply (P : (proj C).FullSubcategory) (M : ModCat.{v} C)
    (X : C) (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X)))
    (x : M.obj.obj (op X)) :
    homGroupEquiv P M (tensorEvaluationPairing P M X a x) =
      projDualValueEquiv P X a ≫ yonedaHomEquiv.symm x := by
  -- Evaluating the bilinear map hides the transport of the composite by the inverse equivalence.
  change homGroupEquiv P M ((homGroupEquiv P M).symm _) = _
  exact AddEquiv.apply_symm_apply _ _

variable [EssentiallySmall.{v} C]

private def tensorEvaluation (P : (proj C).FullSubcategory) (M : ModCat.{v} C) :
    tensorObj ((projDualFunctor C).obj (op P)).obj M ⟶ homGroup P M :=
  tensorDesc (tensorEvaluationPairing P M) (by
    intro X Y f a x
    apply (homGroupEquiv P M).injective
    simp only [tensorEvaluationPairing_apply, projDualValueEquiv_obj_map, Category.assoc,
      yonedaHomEquiv_symm_naturality_left])

@[simp]
private theorem tensorEvaluation_tmul (P : (proj C).FullSubcategory) (M : ModCat.{v} C)
    (X : C) (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X)))
    (x : M.obj.obj (op X)) :
    homGroupEquiv P M (tensorEvaluation P M (tmul X a x)) =
      projDualValueEquiv P X a ≫ yonedaHomEquiv.symm x := by
  rw [tensorEvaluation, tensorDesc_tmul, tensorEvaluationPairing_apply]

private abbrev projHomFunctor (M : ModCat.{v} C) :
    (proj C).FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj P := homGroup P.unop M
  map f := homGroupMap f.unop (𝟙 M)
  map_id P := by simpa only [unop_id] using homGroupMap_id P.unop M
  map_comp f g := by
    simpa only [unop_comp, Category.id_comp] using
      homGroupMap_comp f.unop g.unop (𝟙 M) (𝟙 M)

omit [EssentiallySmall.{v} C] in
private theorem projHomFunctor_map (M : ModCat.{v} C) {P Q : (proj C).FullSubcategoryᵒᵖ}
    (f : P ⟶ Q) : (projHomFunctor M).map f = homGroupMap f.unop (𝟙 M) := rfl

private instance (M : ModCat.{v} C) : (projHomFunctor M).Additive where
  map_add {_ _} f g := by
    simpa only [projHomFunctor_map, unop_add] using homGroupMap_add_left f.unop g.unop (𝟙 M)

private abbrev dualTensorFunctor (M : ModCat.{v} C) :
    (proj C).FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{v} :=
  projDualFunctor C ⋙ (proj Cᵒᵖ).ι ⋙ tensor.flip.obj M

private theorem dualTensorFunctor_map (M : ModCat.{v} C) {P Q : (proj C).FullSubcategoryᵒᵖ}
    (f : P ⟶ Q) :
    (dualTensorFunctor M).map f = (tensor.map ((projDualFunctor C).map f).hom).app M := rfl

private def tensorEvaluationNatTrans (M : ModCat.{v} C) :
    dualTensorFunctor M ⟶ projHomFunctor M where
  app P := tensorEvaluation P.unop M
  naturality := by
    rintro ⟨P⟩ ⟨Q⟩ f
    rw [dualTensorFunctor_map, projHomFunctor_map]
    -- Name the dual module directly, rather than its image under the inclusion `ι`.
    apply tensorObj_hom_ext (G := ((projDualFunctor C).obj (op P)).obj)
    intro X a x
    apply (homGroupEquiv Q M).injective
    simp only [ConcreteCategory.comp_apply, homGroupMap_apply, Category.comp_id]
    -- The tensor lemmas are stated on the dual itself rather than on its image under `ι`, so
    -- they are applied by `rw`, which matches up to unfolding the inclusion.
    rw [tensor_map_app_tmul, tensorEvaluation_tmul, tensorEvaluation_tmul, ← Category.assoc]
    -- `f` is the opposite of `f.unop` by definition.
    exact congrArg (· ≫ _) (projDualValueEquiv_map_app f.unop X a)

private theorem isIso_tensorEvaluation_projYoneda (X : C) (M : ModCat.{v} C) :
    IsIso (tensorEvaluation ((projYoneda C).obj X) M) := by
  let P := (projYoneda C).obj X
  let d := (proj Cᵒᵖ).ι.mapIso (projDualYonedaIso.app (op X))
  let e : M.obj.obj (op X) ≅ homGroup P M :=
    (yonedaHomEquiv.symm.trans (homGroupEquiv P M).symm).toAddCommGrpIso
  let i := (tensor.flip.obj M).mapIso d ≪≫ yonedaTensorObjIso X M ≪≫ e
  suffices tensorEvaluation P M = i.hom by rw [this]; infer_instance
  apply tensorObj_hom_ext
  intro Y a x
  apply (homGroupEquiv P M).injective
  rw [tensorEvaluation_tmul]
  let g : X ⟶ Y := yonedaHomEquiv (projDualValueEquiv P Y a)
  have hq : (yoneda C).map g = projDualValueEquiv P Y a :=
    yonedaHomEquiv.injective (yonedaHomEquiv_yoneda_map g)
  have hd : d.hom.hom.app (op (op Y)) a = g.op := by
    simp only [d, Functor.mapIso_hom, ObjectProperty.ι_map]
    exact projDualYonedaIso_hom_app_apply X Y a
  -- Evaluate the three isomorphisms on the same pure tensor.
  simp only [i, Iso.trans_hom, Functor.mapIso_hom, Functor.flip_obj_map,
    ConcreteCategory.comp_apply]
  rw [tensor_map_app_tmul, hd, yonedaTensorObjIso_hom_tmul M g.op x]
  rw [← hq, yonedaHomEquiv_symm_naturality_left]
  exact (AddEquiv.apply_symm_apply (homGroupEquiv P M) _).symm

private theorem isIso_tensorEvaluation (P : (proj C).FullSubcategory) (M : ModCat.{v} C) :
    IsIso (tensorEvaluation P M) := by
  let α := tensorEvaluationNatTrans M
  obtain ⟨n, X, ⟨r⟩⟩ := exists_retract_biproduct_projYoneda_op (op P)
  let Y := (projYoneda C).op.obj ∘ X
  let h : IsIso (α.app (⨁ Y)) := isIso_app_coconePt_of_forall_isIso_app α
    (biproduct.isColimit Y) fun j ↦ isIso_tensorEvaluation_projYoneda (X j.as).unop M
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _)
    (α.retractArrowApp r) h

/-- Tensoring with the regular dual of a finitely generated projective represents maps out
of that projective. The equivalence sends a pure tensor to the composite of its two maps. -/
def tensorObjProjDualAddEquiv (P : (proj C).FullSubcategory) (M : ModCat.{v} C) :
    tensorObj ((projDualFunctor C).obj (op P)).obj M ≃+ (P.obj ⟶ M) :=
  let : IsIso (tensorEvaluation P M) := isIso_tensorEvaluation P M
  (asIso (tensorEvaluation P M)).addCommGroupIsoToAddEquiv.trans (homGroupEquiv P M)

/-- On pure tensors, the tensor–Hom equivalence composes with the map represented by the
module element under Yoneda. -/
@[simp]
theorem tensorObjProjDualAddEquiv_tmul (P : (proj C).FullSubcategory)
    (M : ModCat.{v} C) (X : C)
    (a : ((projDualFunctor C).obj (op P)).obj.obj.obj (op (op X))) (x : M.obj.obj (op X)) :
    tensorObjProjDualAddEquiv P M (tmul X a x) =
      projDualValueEquiv P X a ≫ yonedaHomEquiv.symm x := by
  simp only [tensorObjProjDualAddEquiv, AddEquiv.trans_apply, Iso.addCommGroupIsoToAddEquiv_apply,
    asIso_hom]
  exact tensorEvaluation_tmul P M X a x

/-- The tensor–Hom equivalence intertwines dualizing a projective map with precomposition. -/
@[simp]
theorem tensorObjProjDualAddEquiv_naturality_left {P Q : (proj C).FullSubcategory}
    (f : P ⟶ Q) (M : ModCat.{v} C)
    (z : tensorObj ((projDualFunctor C).obj (op Q)).obj M) :
    tensorObjProjDualAddEquiv P M ((tensor.map ((projDualFunctor C).map f.op).hom).app M z) =
      f.hom ≫ tensorObjProjDualAddEquiv Q M z := by
  simp only [tensorObjProjDualAddEquiv, AddEquiv.trans_apply, Iso.addCommGroupIsoToAddEquiv_apply,
    asIso_hom]
  have h := ConcreteCategory.congr_hom ((tensorEvaluationNatTrans M).naturality f.op) z
  rw [dualTensorFunctor_map, projHomFunctor_map] at h
  simp only [tensorEvaluationNatTrans, ConcreteCategory.comp_apply, Quiver.Hom.unop_op] at h
  rw [h, homGroupMap_apply, Category.comp_id]

/-- The tensor–Hom equivalence intertwines maps of left modules with postcomposition. -/
@[simp]
theorem tensorObjProjDualAddEquiv_naturality_right (P : (proj C).FullSubcategory)
    {M N : ModCat.{v} C} (f : M ⟶ N) (z : tensorObj ((projDualFunctor C).obj (op P)).obj M) :
    tensorObjProjDualAddEquiv P N ((tensor.obj ((projDualFunctor C).obj (op P)).obj).map f z) =
      tensorObjProjDualAddEquiv P M z ≫ f := by
  induction z using tensorObj_induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | neg a ha => simp [ha]
  | pure X a x =>
    rw [tensor_obj_map_tmul, tensorObjProjDualAddEquiv_tmul,
      tensorObjProjDualAddEquiv_tmul, Category.assoc]
    congr 1
    apply yonedaHomEquiv.injective
    rw [yonedaHomEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Tensor

end TauCeti.ModCat
