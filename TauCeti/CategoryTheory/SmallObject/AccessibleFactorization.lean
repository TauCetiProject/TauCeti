/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.LocallyPresentable
public import TauCeti.CategoryTheory.Comma.Arrow.Basic
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import TauCeti.CategoryTheory.Presentable.AccessibleColimits
public import TauCeti.CategoryTheory.Presentable.ShrinkYoneda
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-!
# Accessibility of the small-object middle-object functor

For a small morphism class `I` in a locally presentable category, `llpRlpFactorizationData I`
has an accessible middle-object functor (`isAccessible_llpRlpFactorizationData_Z`). If both
endpoints of every generator are presentable at a regular cardinal `κ`, that functor is
`κ`-accessible (`isCardinalAccessible_llpRlpFactorizationData_Z`); at `κ = ℵ₀` it preserves
filtered colimits (`preservesFilteredColimitsOfSize_llpRlpFactorizationData_Z`). Some regular
cardinal makes all generator endpoints presentable, which supplies the general accessibility
result.

## References

* J. Rosický, *Accessible model categories*, Appl. Categ. Structures 25 (2017), 187–196,
  arXiv:1503.05010, Remark 4.2 (2).
* J. Lurie, *Higher topos theory*, Annals of Mathematics Studies 170, Princeton University Press,
  2009, Proposition A.1.2.5 and its proof.
-/

public section

universe w v u uι

namespace CategoryTheory

open Limits Opposite

namespace SmallObject

open MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Mathlib's `hasCoproductsOfShape_of_small` with a hypothesis on all colimits of size `w`, for
use as a local instance. The hypothesis of the original is a family of coproduct instances, so as
an instance it would apply to its own hypothesis again and the search would not end. -/
private lemma hasColimitsOfShape_discrete_of_small {ι : Type*} [Small.{w} ι]
    [HasColimitsOfSize.{w, w} C] : HasColimitsOfShape (Discrete ι) C :=
  hasCoproductsOfShape_of_small.{w} C ι

section OneStep

variable {ι : Type uι} [Small.{w} ι] {A B : ι → C} (f : ∀ i, A i ⟶ B i)
  [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]

/-- A small-model representable for arrows from one generator to a variable arrow. -/
private noncomputable abbrev squareRepresentable (i : ι) : Arrow C ⥤ Type w :=
  shrinkCoyoneda.{w}.obj (op (Arrow.mk (f i)))

attribute [local instance] hasColimitsOfShape_discrete_of_small

/-- The coproduct of copies of a family of objects indexed by shrunken square types. -/
private noncomputable abbrev cellCoproduct (X : ι → C) : Arrow C ⥤ C :=
  ∐ fun i : ι ↦ squareRepresentable f i ⋙
    sigmaConst.{w}.obj (X i)

/-- The pointwise coproduct instances needed by `SmallObject.functor`, packaged over every arrow. -/
lemma hasColimitsOfShape_functorObjIndex {X S : C} (πX : X ⟶ S) :
    HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C :=
  hasCoproductsOfShape_of_small.{w} C _

attribute [local instance] hasColimitsOfShape_functorObjIndex

namespace FunctorObjIndex

omit [Small.{w} ι] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] in
/-- Equality of square indices is determined by their generator and boundary maps. -/
lemma ext {π : Arrow C} {i : ι} {t₁ t₂ : A i ⟶ π.left} {b₁ b₂ : B i ⟶ π.right}
    {w₁ : t₁ ≫ π.hom = f i ≫ b₁} {w₂ : t₂ ≫ π.hom = f i ≫ b₂}
    (ht : t₁ = t₂) (hb : b₁ = b₂) :
    (FunctorObjIndex.mk i t₁ b₁ w₁ : FunctorObjIndex f π.hom) =
      FunctorObjIndex.mk i t₂ b₂ w₂ := by
  subst ht
  subst hb
  rfl

/-- Postcomposition of an arrow morphism with a commutative square. -/
abbrev map {π π' : Arrow C} (τ : π ⟶ π') (x : FunctorObjIndex f π.hom) :
    FunctorObjIndex f π'.hom :=
  FunctorObjIndex.mk x.i (x.t ≫ τ.left) (x.b ≫ τ.right) (by simp)

omit [Small.{w} ι] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] in
@[simp]
lemma map_id {π : Arrow C} (x : FunctorObjIndex f π.hom) : map f (𝟙 π) x = x := by
  apply FunctorObjIndex.ext <;> simp

omit [Small.{w} ι] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] in
lemma map_comp {π π' π'' : Arrow C} (τ : π ⟶ π') (τ' : π' ⟶ π'')
    (x : FunctorObjIndex f π.hom) :
    map f τ' (map f τ x) = map f (τ ≫ τ') x := by
  apply FunctorObjIndex.ext <;> simp [map, Category.assoc]

end FunctorObjIndex

/-- The coproduct underlying either vertex of `SmallObject.functorObj`, bundled as a functor. -/
private noncomputable abbrev squareCoproduct (X : ι → C) : Arrow C ⥤ C where
  obj π := ∐ fun x : FunctorObjIndex f π.hom ↦ X x.i
  map {π π'} (τ : π ⟶ π') := Sigma.map' (FunctorObjIndex.map f τ)
    (fun x : FunctorObjIndex f π.hom ↦ 𝟙 (X x.i))
  map_id π := by
    have h : FunctorObjIndex.map f (𝟙 π) = id := funext (FunctorObjIndex.map_id f)
    convert Sigma.map'_id_id (f := fun x : FunctorObjIndex f π.hom ↦ X x.i) using 1
    congr 1
  map_comp {π π' π''} τ τ' := by
    have h : FunctorObjIndex.map f (τ ≫ τ') =
        FunctorObjIndex.map f τ' ∘ FunctorObjIndex.map f τ := by
      funext x
      exact (FunctorObjIndex.map_comp f τ τ' x).symm
    convert (Sigma.map'_comp_map' (f := fun x : FunctorObjIndex f π''.hom ↦ X x.i)
      (g := fun x : FunctorObjIndex f π'.hom ↦ X x.i)
      (h := fun x : FunctorObjIndex f π.hom ↦ X x.i)
      (FunctorObjIndex.map f τ') (FunctorObjIndex.map f τ) (fun _ ↦ 𝟙 _)
        (fun _ ↦ 𝟙 _)).symm
    simp

/-- On morphisms, `squareCoproduct f A` is Mathlib's `functorMapSrc`. -/
private lemma squareCoproduct_map_eq_functorMapSrc {π π' : Arrow C} (τ : π ⟶ π') :
    (squareCoproduct f A).map τ = functorMapSrc f τ := rfl

/-- On morphisms, `squareCoproduct f B` is Mathlib's `functorMapTgt`. -/
private lemma squareCoproduct_map_eq_functorMapTgt {π π' : Arrow C} (τ : π ⟶ π') :
    (squareCoproduct f B).map τ = functorMapTgt f τ := rfl

/-- The type of shrunken arrows from the generators to `π` is equivalent to the square-index
 type used by the small-object construction. -/
private noncomputable abbrev squaresEquiv (π : Arrow C) :
    (Σ i : ι, (squareRepresentable f i).obj π) ≃
      FunctorObjIndex f π.hom where
  toFun z :=
    let g := shrinkCoyonedaObjObjEquiv z.2
    { i := z.1, t := g.left, b := g.right, w := g.w }
  invFun x := ⟨x.i, shrinkCoyonedaObjObjEquiv.symm (Arrow.homMk x.t x.b x.w)⟩
  left_inv z := by
    rcases z with ⟨i, h⟩
    obtain ⟨h, rfl⟩ := shrinkCoyonedaObjObjEquiv.symm.surjective h
    cases h
    dsimp
    congr 1
    apply_fun shrinkCoyonedaObjObjEquiv
    simp only [Equiv.apply_symm_apply]
    apply Arrow.hom_ext <;> simp
  right_inv x := by
    cases x
    apply FunctorObjIndex.ext <;> simp only [Equiv.apply_symm_apply,
      Arrow.homMk_left, Arrow.homMk_right]

/-- Evaluation of the accessibility-friendly coproduct is isomorphic to the coproduct used
by Mathlib's one-step construction. -/
private noncomputable def cellCoproductObjIso (X : ι → C) (π : Arrow C) :
    (cellCoproduct f X).obj π ≅ ∐ fun x : FunctorObjIndex f π.hom ↦ X x.i :=
  sigmaObjIso (fun i : ι ↦ squareRepresentable f i ⋙
      sigmaConst.{w}.obj (X i)) π ≪≫
    sigmaSigmaIso (fun i : ι ↦ (squareRepresentable f i).obj π)
      (fun i _ ↦ X i) ≪≫
    Sigma.reindex (squaresEquiv f π) (fun x : FunctorObjIndex f π.hom ↦ X x.i)

/-- The comparison isomorphism sends each coproduct injection to the injection indexed by the
corresponding generator square. -/
@[reassoc]
private lemma ι_cellCoproductObjIso_hom (X : ι → C) (π : Arrow C) (i : ι)
    (h : (squareRepresentable f i).obj π) :
    Sigma.ι (fun _ : (squareRepresentable f i).obj π ↦ X i) h ≫
      (Sigma.ι (fun i : ι ↦ squareRepresentable f i ⋙
        sigmaConst.{w}.obj (X i)) i).app π ≫
        (cellCoproductObjIso f X π).hom =
      Sigma.ι (fun x : FunctorObjIndex f π.hom ↦ X x.i)
        (squaresEquiv f π ⟨i, h⟩) := by
  simp only [Functor.flip_obj_obj, cellCoproductObjIso, Functor.comp_obj, sigmaConst_obj_obj,
    Iso.trans_hom, sigmaSigmaIso_hom, ι_comp_sigmaObjIso_hom_assoc, colimit.ι_desc_assoc,
    Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app, Equiv.coe_fn_mk]
  exact Sigma.ι_reindex_hom (squaresEquiv f π) (fun x : FunctorObjIndex f π.hom ↦ X x.i)
    ⟨i, h⟩

/-- The accessibility-friendly and original coproducts are naturally isomorphic. -/
private noncomputable def cellCoproductIso (X : ι → C) :
    cellCoproduct f X ≅ squareCoproduct f X :=
  NatIso.ofComponents (cellCoproductObjIso f X) (by
    intro π π' τ
    rw [← cancel_epi (sigmaObjIso (fun i : ι ↦ squareRepresentable f i ⋙
      sigmaConst.{w}.obj (X i)) π).inv]
    apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro h
    simp only [ι_comp_sigmaObjIso_inv_assoc, ← NatTrans.naturality_assoc]
    simp only [Functor.comp_map, sigmaConst_obj_map, Sigma.ι_comp_map'_assoc,
      Category.id_comp, ι_cellCoproductObjIso_hom, ι_cellCoproductObjIso_hom_assoc,
      Sigma.ι_comp_map']
    congr 1
    obtain ⟨g, rfl⟩ := shrinkCoyonedaObjObjEquiv.symm.surjective h
    rw [shrinkCoyoneda_obj_map_shrinkCoyonedaObjObjEquiv_symm]
    apply FunctorObjIndex.ext <;>
      simp [squaresEquiv])

/-- The family of upper maps in the one-step pushouts is natural. -/
private noncomputable def squareCoproductTop : squareCoproduct f A ⟶ Arrow.leftFunc where
  app π := functorObjTop f π.hom
  naturality _ _ τ := functorMapSrc_functorObjTop f τ

/-- The coproduct of the generating morphisms is natural in the lifting square. -/
private noncomputable def squareCoproductLeft : squareCoproduct f A ⟶ squareCoproduct f B where
  app π := functorObjLeft f π.hom
  naturality _ _ τ := (functorMap_comm f τ).symm

/-- The natural map from the source of an arrow to its one-step middle object, the right-hand
map of the pushout square. -/
private noncomputable def oneStepInl : Arrow.leftFunc ⟶ functor f ⋙ Arrow.leftFunc where
  app π := ιFunctorObj f π.hom
  naturality _ _ τ := (ιFunctorObj_naturality f τ).symm

omit [Small.{w} ι] [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C] in
/-- The target-coproduct inclusion is natural in the lifting square. -/
@[reassoc (attr := simp)]
lemma ρFunctorObj_naturality {S T X Y : C} {πX : X ⟶ S} {πY : Y ⟶ T}
    [HasColimitsOfShape (Discrete (FunctorObjIndex f πX)) C]
    [HasColimitsOfShape (Discrete (FunctorObjIndex f πY)) C]
    [HasPushout (functorObjTop f πX) (functorObjLeft f πX)]
    [HasPushout (functorObjTop f πY) (functorObjLeft f πY)]
    (τ : Arrow.mk πX ⟶ Arrow.mk πY) :
    ρFunctorObj f πX ≫ functorMap f τ = functorMapTgt f τ ≫ ρFunctorObj f πY := by
  simp [functorMap, pushout.map, ρFunctorObj]

/-- The lower map from the target square coproduct to the one-step middle object. -/
private noncomputable def oneStepInr : squareCoproduct f B ⟶ functor f ⋙ Arrow.leftFunc where
  app π := ρFunctorObj f π.hom
  naturality _ _ τ := (ρFunctorObj_naturality f τ).symm

/-- The one-step middle-object functor is the pointwise pushout of the two square coproducts. -/
private noncomputable def oneStepPushoutCocone :
    PushoutCocone (squareCoproductTop f) (squareCoproductLeft f) :=
  PushoutCocone.mk (oneStepInl f) (oneStepInr f) (by
    apply NatTrans.ext
    funext π
    exact functorObj_comm f π.hom)

/-- The one-step pushout cocone is a colimit cocone. -/
private noncomputable def isColimitOneStepPushoutCocone :
    IsColimit (oneStepPushoutCocone f) := by
  apply evaluationJointlyReflectsColimits
  intro π
  apply (PushoutCocone.isColimitMapCoconeEquiv _ _).invFun
  exact (functorObj_isPushout f π.hom).isColimit

end OneStep

private lemma isCardinalAccessible_arrowLeftFunc (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits C κ] : (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ :=
  inferInstanceAs (Functor.IsCardinalAccessible.{w} (Comma.fst (𝟭 C) (𝟭 C)) κ)

private lemma isCardinalAccessible_arrowRightFunc (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits C κ] : (Arrow.rightFunc : Arrow C ⥤ C).IsCardinalAccessible κ :=
  inferInstanceAs (Functor.IsCardinalAccessible.{w} (Comma.snd (𝟭 C) (𝟭 C)) κ)

section AccessibleOneStep

variable {ι : Type uι} [Small.{w} ι] {A B : ι → C} (f : ∀ i, A i ⟶ B i)
  [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} C]
  (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [∀ i, IsCardinalPresentable (A i) κ] [∀ i, IsCardinalPresentable (B i) κ]

attribute [local instance] hasColimitsOfShape_discrete_of_small
attribute [local instance] hasColimitsOfShape_functorObjIndex

/-- The square coproduct of copies of a fixed family is accessible when both endpoints of every
generating morphism are presentable. -/
private lemma isCardinalAccessible_cellCoproduct (X : ι → C) :
    (cellCoproduct f X).IsCardinalAccessible κ := by
  let _ (i : ι) : IsCardinalPresentable (Arrow.mk (f i)) κ :=
    Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) (f i)
  let _ (i : ι) : (squareRepresentable f i).IsCardinalAccessible κ :=
    isCardinalAccessible_shrinkCoyoneda_obj κ _
  have (k : Discrete ι) :
      ((Discrete.functor (fun i : ι ↦ squareRepresentable f i ⋙
        sigmaConst.{w}.obj (X i))).obj k).IsCardinalAccessible κ := by
    dsimp
    infer_instance
  exact Functor.isCardinalAccessible_colimit (Discrete.functor
    (fun i : ι ↦ squareRepresentable f i ⋙ sigmaConst.{w}.obj (X i))) κ

/-- The coproduct used by the small-object one-step construction is accessible. -/
private lemma isCardinalAccessible_squareCoproduct (X : ι → C) :
    (squareCoproduct f X).IsCardinalAccessible κ := by
  have := isCardinalAccessible_cellCoproduct f κ X
  exact Functor.isCardinalAccessible_of_natIso (cellCoproductIso f X) κ

/-- The one-step middle-object functor is accessible when both endpoints of all generators are
presentable at the same regular cardinal. -/
lemma isCardinalAccessible_oneStepCompLeft :
    (functor f ⋙ Arrow.leftFunc).IsCardinalAccessible κ := by
  -- Use the weaker `Comma.fst` instance: the global `Arrow` instance also assumes that `C` is
  -- `κ`-accessible, whereas filtered colimits in `C` suffice here.
  let _ : (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ :=
    isCardinalAccessible_arrowLeftFunc κ
  let F := span (squareCoproductTop f) (squareCoproductLeft f)
  have (k : WalkingSpan) : (F.obj k).IsCardinalAccessible κ := by
    rcases k with (_ | ⟨(_ | _)⟩)
    · dsimp [F]
      exact isCardinalAccessible_squareCoproduct f κ A
    · dsimp [F]
      infer_instance
    · dsimp [F]
      exact isCardinalAccessible_squareCoproduct f κ B
  exact Functor.isCardinalAccessible_of_isColimit
    (F := span (squareCoproductTop f) (squareCoproductLeft f))
    (c := oneStepPushoutCocone f) (isColimitOneStepPushoutCocone f) κ

/-- The whole one-step endofunctor on arrows is accessible. -/
lemma isCardinalAccessible_oneStep : (functor f).IsCardinalAccessible κ := by
  have h := isCardinalAccessible_oneStepCompLeft f κ
  -- As above, the underlying `Comma` projections need only filtered colimits in `C`.
  let _ : (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ :=
    isCardinalAccessible_arrowLeftFunc κ
  let _ : (Arrow.rightFunc : Arrow C ⥤ C).IsCardinalAccessible κ :=
    isCardinalAccessible_arrowRightFunc κ
  refine ⟨fun J _ _ ↦ ⟨fun {G} ↦ ?_⟩⟩
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (functor f ⋙ Arrow.leftFunc) κ J
  apply PreservesColimit.mk'
  intro _hG
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩
  · exact isColimitOfPreserves (functor f ⋙ Arrow.leftFunc) hc
  · -- The right projection of the one-step cocone is the original right cocone by definition.
    change IsColimit (Arrow.rightFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.rightFunc hc

end AccessibleOneStep

section IterationAccessibility

variable (I : MorphismProperty C) (κ κ' : Cardinal.{w}) [Fact κ.IsRegular]
  [OrderBot κ.ord.ToType] [I.IsCardinalForSmallObjectArgument κ]
  [Fact κ'.IsRegular] [HasColimitsOfSize.{w, w} C]
  [∀ f : I.toSet, IsCardinalPresentable f.val.left κ']
  [∀ f : I.toSet, IsCardinalPresentable f.val.right κ']

attribute [local instance] hasColimitsOfShape_discrete_of_small
attribute [local instance] hasColimitsOfShape_functorObjIndex

/-- Every stage of the small-object iteration is accessible. -/
lemma isCardinalAccessible_iterationFunctor_obj (j : κ.ord.ToType) :
    ((iterationFunctor I κ).obj j).IsCardinalAccessible κ' := by
  let _ : LocallySmall.{w} C := locallySmall I κ
  let _ : I.IsSmall.{w} := isSmall I κ
  let _ := hasIterationOfShape I κ
  have hone : (functor I.homFamily).IsCardinalAccessible κ' :=
    isCardinalAccessible_oneStep I.homFamily κ'
  let _ : (iterationFunctor I κ).IsWellOrderContinuous :=
    SuccStruct.instIsWellOrderContinuousIterationFunctor (succStruct I κ) κ.ord.ToType
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
      obtain rfl := hj.eq_bot
      let e : (iterationFunctor I κ).obj ⊥ ≅ 𝟭 (Arrow C) :=
        (succStruct I κ).iterationFunctorObjBotIso κ.ord.ToType
      exact Functor.isCardinalAccessible_of_natIso e.symm κ'
  | succ j hj ih =>
      let e : (iterationFunctor I κ).obj (Order.succ j) ≅
          (iterationFunctor I κ).obj j ⋙ functor I.homFamily :=
        (succStruct I κ).iterationFunctorObjSuccIso j hj
      exact Functor.isCardinalAccessible_of_natIso e.symm κ'
  | isSuccLimit j hj ih =>
      let c := (Set.principalSegIio j).cocone (iterationFunctor I κ)
      have (k : Set.Iio j) :
          (((Set.principalSegIio j).monotone.functor ⋙ iterationFunctor I κ).obj
            k).IsCardinalAccessible κ' := ih k.val k.property
      exact Functor.isCardinalAccessible_of_isColimit
        (F := (Set.principalSegIio j).monotone.functor ⋙ iterationFunctor I κ)
        (c := c) ((iterationFunctor I κ).isColimitOfIsWellOrderContinuous j hj) κ'

/-- The full small-object iteration is accessible. -/
lemma isCardinalAccessible_iteration :
    (iteration I κ).IsCardinalAccessible κ' := by
  let _ : LocallySmall.{w} C := locallySmall I κ
  let _ : I.IsSmall.{w} := isSmall I κ
  let _ := hasIterationOfShape I κ
  let c := (succStruct I κ).iterationCocone κ.ord.ToType
  have (j : κ.ord.ToType) :
      (((succStruct I κ).iterationFunctor κ.ord.ToType).obj j).IsCardinalAccessible κ' :=
    isCardinalAccessible_iterationFunctor_obj I κ κ' j
  exact Functor.isCardinalAccessible_of_isColimit
    (F := (succStruct I κ).iterationFunctor κ.ord.ToType) (c := c)
    ((succStruct I κ).isColimitIterationCocone κ.ord.ToType) κ'

/-- The left projection of the full small-object iteration is accessible. -/
lemma isCardinalAccessible_iterationCompLeft :
    (iteration I κ ⋙ Arrow.leftFunc).IsCardinalAccessible κ' := by
  have := isCardinalAccessible_iteration I κ κ'
  -- Use `Comma.fst` rather than the stronger global `Arrow.leftFunc` accessibility instance.
  let _ : (Arrow.leftFunc : Arrow C ⥤ C).IsCardinalAccessible κ' :=
    isCardinalAccessible_arrowLeftFunc κ'
  infer_instance

end IterationAccessibility

end SmallObject

namespace MorphismProperty

open SmallObject

variable {C : Type u} [Category.{v} C]

/-- For a small family `I` in a locally presentable category, if the source and target of every
generator are presentable at a regular cardinal `κ`, then the middle-object functor of the named
small-object factorization is `κ`-accessible. The transfinite iteration uses the independently
chosen cardinal `I.smallObjectκ`, which is not identified with `κ`. -/
lemma isCardinalAccessible_llpRlpFactorizationData_Z (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left κ]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right κ] :
    (llpRlpFactorizationData I).Z.IsCardinalAccessible κ := by
  let _ : HasSmallObjectArgument.{w} I := hasSmallObjectArgument_of_isLocallyPresentable I
  let _ : Fact I.smallObjectκ.IsRegular :=
    HasSmallObjectArgument.exists_cardinal.choose_spec.choose
  rw [llpRlpFactorizationData_Z]
  exact isCardinalAccessible_iterationCompLeft I I.smallObjectκ κ

/-- If both endpoints of every map in a small family `I` in a locally presentable category are
finitely (`ℵ₀`-)presentable, then the named factorization's middle-object functor preserves
filtered colimits of size `w`. -/
lemma preservesFilteredColimitsOfSize_llpRlpFactorizationData_Z
    (I : MorphismProperty C) [IsLocallyPresentable.{w} C] [I.IsSmall.{w}]
    [∀ f : I.toSet, IsCardinalPresentable f.val.left Cardinal.aleph0.{w}]
    [∀ f : I.toSet, IsCardinalPresentable f.val.right Cardinal.aleph0.{w}] :
    PreservesFilteredColimitsOfSize.{w, w} (llpRlpFactorizationData I).Z := by
  rw [← Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  exact isCardinalAccessible_llpRlpFactorizationData_Z I Cardinal.aleph0.{w}

/-- There is a regular cardinal for which the middle-object functor of the small-object
factorization is accessible. -/
lemma exists_isCardinalAccessible_llpRlpFactorizationData_Z (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      (llpRlpFactorizationData I).Z.IsCardinalAccessible κ := by
  -- Reuse Mathlib's uniform presentability theorem for the small family of generator endpoints.
  obtain ⟨κ', hκ', hP⟩ := ObjectProperty.le_isCardinalPresentable.{w}
    (ObjectProperty.ofObj
      (Sum.elim (fun f : I.toSet ↦ f.val.left) (fun f : I.toSet ↦ f.val.right)))
  let _ : Fact κ'.IsRegular := hκ'
  let _ (f : I.toSet) : IsCardinalPresentable f.val.left κ' :=
    (ObjectProperty.ofObj_le_iff _ _).1 hP (Sum.inl f)
  let _ (f : I.toSet) : IsCardinalPresentable f.val.right κ' :=
    (ObjectProperty.ofObj_le_iff _ _).1 hP (Sum.inr f)
  exact ⟨κ', hκ', isCardinalAccessible_llpRlpFactorizationData_Z I κ'⟩

/-- For a small family `I` of morphisms in a locally presentable category, the middle-object
functor of its small-object factorization is accessible. -/
lemma isAccessible_llpRlpFactorizationData_Z (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    (llpRlpFactorizationData I).Z.IsAccessible.{w} := by
  obtain ⟨κ, hκ, hZ⟩ := exists_isCardinalAccessible_llpRlpFactorizationData_Z I
  let _ : Fact κ.IsRegular := hκ
  exact Functor.isAccessible_of_isCardinalAccessible (llpRlpFactorizationData I).Z κ

end MorphismProperty

end CategoryTheory
