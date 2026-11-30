/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.RingedSpace
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Maps and open restrictions of holomorphic locally ringed spaces

Any complex charted space `(X, I)` carries a sheafed space `sheafedSpace I X` and a locally ringed
space `locallyRingedSpace I X` (`StructureSheaf.RingedSpace`). On `X`, `locallyRingedSpace I X`
commutes with restriction to open subsets (`restrictLocallyRingedSpaceIso`). Every analytic map
`f : X → Y` induces `locallyRingedSpaceHom f hf : locallyRingedSpace I X ⟶ locallyRingedSpace J Y`
functorially in `f` (`StructureSheaf.RingedSpace`). Here we record additional extensionality,
`ℂ`-linearity, evaluation-compatibility, and open-restriction lemmas for `locallyRingedSpaceHom`.

For the comparison with Mathlib's complex-smooth locally ringed space
`ChartedSpace.locallyRingedSpace`, see `StructureSheaf.RingedSpace.SmoothComparison`. For the
characterization of morphisms from analytic maps (`holomorphicMapLocalRingedEquivalence`), see
`StructureSheaf.RingedSpace.Equiv`. Constructions adapt Heather Macbeth's smooth construction in
`Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean`.

## References
* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Grundlehren 265, Springer, 1984, Ch. 1.
* O. Forster, *Lectures on Riemann Surfaces*, §§1 and 6.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Filter IsManifold Opposite TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section LocallyRingedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) (X : Type) [TopologicalSpace X] [ChartedSpace H X]

variable {I X}

private theorem map_eqToHom_apply {U V : Opens X} (h : U = V)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : V) :
    toFun I X (op V) (((holomorphicStructureSheaf I X).obj.map (eqToHom h.symm).op).hom s) x =
      toFun I X (op U) s ⟨x.val, Eq.mpr congr(x.val ∈ $h) x.property⟩ := by subst h; simp

/-- Two presheafed-space morphisms from `(locallyRingedSpace I X).toPresheafedSpace` to `W` are
equal if they agree on underlying continuous maps and pointwise on all pulled-back sections. -/
theorem toPresheafedSpace_hom_ext {W : PresheafedSpace CommRingCat}
    {α β : (locallyRingedSpace I X).toPresheafedSpace ⟶ W} (w : α.base = β.base)
    (h : ∀ (U : Opens W) (s : W.presheaf.obj (op U)) (x : ↥((Opens.map β.base).obj U)),
      toFun I X (op ((Opens.map α.base).obj U)) ((α.c.app (op U)).hom s)
        ⟨x.val, Eq.mpr congr(x.val ∈ (Opens.map $w).obj U) x.property⟩ =
      toFun I X (op ((Opens.map β.base).obj U)) ((β.c.app (op U)).hom s) x) :
    α = β :=
  PresheafedSpace.ext_of_app w fun U ↦ CommRingCat.hom_ext <| RingHom.ext fun s ↦ ext fun x ↦ by
    rw [CommRingCat.hom_comp, RingHom.comp_apply]
    exact (map_eqToHom_apply congr((Opens.map $w).obj U) _ x).trans (h U s x)

/-- Two locally ringed space morphisms from `locallyRingedSpace I X` to `W` are equal if they agree
on underlying continuous maps and pointwise on all pulled-back sections. -/
theorem locallyRingedSpace_hom_ext {W : LocallyRingedSpace}
    {α β : locallyRingedSpace I X ⟶ W} (w : α.base = β.base)
    (h : ∀ (U : Opens W) (s : W.presheaf.obj (op U)) (x : ↥((Opens.map β.base).obj U)),
      toFun I X (op ((Opens.map α.base).obj U)) ((α.c.app (op U)).hom s)
        ⟨x.val, Eq.mpr congr(x.val ∈ (Opens.map $w).obj U) x.property⟩ =
      toFun I X (op ((Opens.map β.base).obj U)) ((β.c.app (op U)).hom s) x) :
    α = β :=
  LocallyRingedSpace.Hom.ext' (toPresheafedSpace_hom_ext w h)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℂ E' H'} {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- The underlying continuous map of `locallyRingedSpaceHom f hf` is `f`. -/
theorem locallyRingedSpaceHom_base (f : X → Y) (hf : ContMDiff I J ω f) :
    (locallyRingedSpaceHom f hf).base = TopCat.ofHom ⟨f, hf.continuous⟩ := rfl

/-- The sheaf part of `locallyRingedSpaceHom f hf` is `(homOfContMDiff I X f hf).hom`. -/
theorem locallyRingedSpaceHom_c (f : X → Y) (hf : ContMDiff I J ω f) :
    (locallyRingedSpaceHom f hf).c = (homOfContMDiff I X f hf).hom := rfl

private theorem locallyRingedSpaceHom_c_app_hom_apply (f : X → Y) (hf : ContMDiff I J ω f)
    (U : (Opens Y)ᵒᵖ) (s : (holomorphicStructureSheaf J Y).obj.obj U) :
    ((locallyRingedSpaceHom f hf).c.app U).hom s = precomp I X f hf U s :=
  (congrArg (fun k ↦ k.hom s) (locallyRingedSpaceHom_c_app f hf U)).trans
    (CommRingCat.ofHom_apply _ s)

/-- `locallyRingedSpaceHom f hf` preserves complex scalar sections on every open `U : Opens Y`. -/
theorem locallyRingedSpaceHom_c_app_algebraMap (f : X → Y) (hf : ContMDiff I J ω f)
    (U : Opens Y) (c : ℂ) :
    ((locallyRingedSpaceHom f hf).c.app (op U)).hom (algebraMap ℂ _ c) =
      algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj
        (op ((Opens.map (locallyRingedSpaceHom f hf).base).obj U))) c :=
  (locallyRingedSpaceHom_c_app_hom_apply f hf (op U) _).trans (precomp_algebraMap f hf (op U) c)

/-- On stalks at `x`, `locallyRingedSpaceHom f hf` acts by `stalkPrecomp I X f hf x`. -/
@[simp]
theorem locallyRingedSpaceHom_stalkMap (f : X → Y) (hf : ContMDiff I J ω f) (x : X) :
    ((locallyRingedSpaceHom f hf).stalkMap x).hom = stalkPrecomp I X f hf x :=
  RingHom.ext (stalkMap_locallyRingedSpaceHom_apply f hf x)

/-- The stalk map of `locallyRingedSpaceHom f hf` at `x` commutes with `evalHom`. -/
@[reassoc (attr := simp)]
theorem locallyRingedSpaceHom_stalkMap_evalHom (f : X → Y) (hf : ContMDiff I J ω f) (x : X) :
    (locallyRingedSpaceHom f hf).stalkMap x ≫ evalHom I X x = evalHom J Y (f x) :=
  CommRingCat.hom_ext <| RingHom.ext fun s ↦ by
    rw [CommRingCat.hom_comp, RingHom.comp_apply, locallyRingedSpaceHom_stalkMap]
    exact (evalHom_hom_apply x _).trans
      ((eval_stalkPrecomp I X f hf x s).trans (evalHom_hom_apply (f x) s).symm)

/-- Inclusion of an open subset induces an open immersion of holomorphic locally ringed spaces. -/
instance instIsOpenImmersionLocallyRingedSpaceHomSubtypeVal (U : Opens X) :
    LocallyRingedSpace.IsOpenImmersion
      (locallyRingedSpaceHom (I := I) (J := I) (Subtype.val : U → X) contMDiff_subtypeVal) :=
  isOpenImmersion_locallyRingedSpaceHom _ _ U.isOpenEmbedding' fun x ↦ by
    classical
    refine ⟨fun y ↦ if hy : y ∈ U then ⟨y, hy⟩ else x, ?_, Eventually.of_forall fun y ↦ ?_⟩
    · filter_upwards [U.isOpen.mem_nhds x.property] with y hy
      exact (ContMDiffAt.subtypeVal_comp_iff U _ y).mp <|
        contMDiffAt_id.congr_of_eventuallyEq <| by
          filter_upwards [U.isOpen.mem_nhds hy] with z hz
          simp [show z ∈ U from hz]
    · simp [y.property]

variable (I X) in
/-- Viewing a complex charted space as a holomorphic locally ringed space commutes with
restriction to open subsets. -/
def restrictLocallyRingedSpaceIso (U : Opens X) :
    (locallyRingedSpace I X).restrict (Opens.isOpenEmbedding (X := TopCat.of X) U) ≅
      locallyRingedSpace I U :=
  (LocallyRingedSpace.IsOpenImmersion.isoRestrict
    (locallyRingedSpaceHom (I := I) (J := I) (Subtype.val : U → X) contMDiff_subtypeVal)).symm

/-- Composing `(restrictLocallyRingedSpaceIso I X U).hom` with the open-inclusion morphism gives
`(locallyRingedSpace I X).ofRestrict`. -/
@[reassoc (attr := simp)] theorem restrictLocallyRingedSpaceIso_hom_comp_locallyRingedSpaceHom
    (U : Opens X) :
    (restrictLocallyRingedSpaceIso I X U).hom ≫
      locallyRingedSpaceHom (I := I) (J := I) (Subtype.val : U → X) contMDiff_subtypeVal =
      (locallyRingedSpace I X).ofRestrict (Opens.isOpenEmbedding (X := TopCat.of X) U) :=
  LocallyRingedSpace.IsOpenImmersion.isoRestrict_inv_ofRestrict _

/-- Composing `(restrictLocallyRingedSpaceIso I X U).inv` with `ofRestrict` gives
`locallyRingedSpaceHom Subtype.val contMDiff_subtypeVal`. -/
@[reassoc (attr := simp)] theorem restrictLocallyRingedSpaceIso_inv_comp_ofRestrict
    (U : Opens X) :
    (restrictLocallyRingedSpaceIso I X U).inv ≫
      (locallyRingedSpace I X).ofRestrict (Opens.isOpenEmbedding (X := TopCat.of X) U) =
      locallyRingedSpaceHom (I := I) (J := I) (Subtype.val : U → X) contMDiff_subtypeVal :=
  LocallyRingedSpace.IsOpenImmersion.isoRestrict_hom_ofRestrict _

/-- The forward direction of `restrictLocallyRingedSpaceIso` is the identity on points. -/
@[simp] theorem restrictLocallyRingedSpaceIso_hom_base (U : Opens X) :
    (restrictLocallyRingedSpaceIso I X U).hom.base = 𝟙 (TopCat.of U) := by
  have h := congrArg (fun k : (locallyRingedSpace I X).restrict
      (Opens.isOpenEmbedding (X := TopCat.of X) U) ⟶ locallyRingedSpace I X ↦ k.base)
    (restrictLocallyRingedSpaceIso_hom_comp_locallyRingedSpaceHom (I := I) (X := X) U)
  exact TopCat.hom_ext <| ContinuousMap.ext fun x ↦
    Subtype.val_injective (ConcreteCategory.congr_hom h x)

/-- The inverse direction of `restrictLocallyRingedSpaceIso` is the identity on points. -/
@[simp] theorem restrictLocallyRingedSpaceIso_inv_base (U : Opens X) :
    (restrictLocallyRingedSpaceIso I X U).inv.base = 𝟙 (TopCat.of U) := by
  have h := congrArg (fun k : locallyRingedSpace I U ⟶ locallyRingedSpace I X ↦ k.base)
    (restrictLocallyRingedSpaceIso_inv_comp_ofRestrict (I := I) (X := X) U)
  ext x; exact Subtype.val_injective (ConcreteCategory.congr_hom h x)

/-- On matching opens, `(restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE V W` agrees with
`(locallyRingedSpaceHom Subtype.val contMDiff_subtypeVal).toHom.appLE` on the image open of `V`. -/
theorem restrictLocallyRingedSpaceIso_inv_appLE (U : Opens X) (V W : Opens U)
    (hWV : W ≤ (Opens.map (restrictLocallyRingedSpaceIso I X U).inv.base).obj V) :
    (restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE V W hWV =
      (locallyRingedSpaceHom (I := I) (J := I)
        (Subtype.val : U → X) contMDiff_subtypeVal).toHom.appLE
        ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor.obj V) W
        (fun y hy ↦
          ⟨y, by rw [restrictLocallyRingedSpaceIso_inv_base] at hWV; exact hWV hy, rfl⟩) := by
  let e := Opens.isOpenEmbedding (X := TopCat.of X) U
  let F := LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace
  have hfac : F.map (restrictLocallyRingedSpaceIso I X U).inv ≫
      F.map ((locallyRingedSpace I X).ofRestrict e) =
      F.map (locallyRingedSpaceHom (I := I) (J := I)
        (Subtype.val : U → X) contMDiff_subtypeVal) :=
    (Functor.map_comp F _ _).symm.trans
      (congrArg F.map (restrictLocallyRingedSpaceIso_inv_comp_ofRestrict (I := I) U))
  have he₁ : V ≤ (Opens.map ((locallyRingedSpace I X).ofRestrict e).base).obj
      (e.isOpenMap.functor.obj V) := fun y hy ↦ ⟨y, hy, rfl⟩
  have hcomp := PresheafedSpace.Hom.appLE_comp_appLE (restrictLocallyRingedSpaceIso I X U).inv.toHom
    ((locallyRingedSpace I X).ofRestrict e).toHom (e.isOpenMap.functor.obj V) V W he₁ hWV
  have hof : ((locallyRingedSpace I X).ofRestrict e).toHom.appLE
      (e.isOpenMap.functor.obj V) V he₁ =
      𝟙 (((locallyRingedSpace I X).restrict e).presheaf.obj (op V)) :=
    (PresheafedSpace.Hom.appLE_def ((locallyRingedSpace I X).ofRestrict e).toHom
      (e.isOpenMap.functor.obj V) V he₁).trans <|
      (congrArg (· ≫ ((locallyRingedSpace I X).restrict e).presheaf.map (homOfLE he₁).op)
        (PresheafedSpace.ofRestrict_c_app (locallyRingedSpace I X).toPresheafedSpace e
          (op (e.isOpenMap.functor.obj V)))).trans <|
        ((holomorphicStructureSheaf I X).presheaf.map_comp _ _).symm.trans <|
          TopCat.Presheaf.map_eq_id (holomorphicStructureSheaf I X).presheaf _
  exact (Category.id_comp
      ((restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE V W hWV)).symm.trans <|
    (congrArg (· ≫ (restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE V W hWV) hof.symm).trans
      (hcomp.trans (PresheafedSpace.Hom.congr_appLE hfac _ _))

/-- On matching opens, `(restrictLocallyRingedSpaceIso I X U).inv` restricts sections on
`Subtype.val '' V` to `W ⊆ V ⊆ U` pointwise. -/
theorem restrictLocallyRingedSpaceIso_inv_appLE_apply (U : Opens X) (V W : Opens U)
    (hWV : W ≤ (Opens.map (restrictLocallyRingedSpaceIso I X U).inv.base).obj V)
    (s : (holomorphicStructureSheaf I X).obj.obj
      (op ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor.obj V)))
    (y : W) :
    toFun I U (op W) (((restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE V W hWV).hom s) y =
      toFun I X (op ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor.obj V)) s
        ⟨y.val.val, Set.mem_image_of_mem _
          (by rw [restrictLocallyRingedSpaceIso_inv_base] at hWV; exact hWV y.property)⟩ := by
  have hle : W ≤ (Opens.map (locallyRingedSpaceHom (I := I) (J := I)
      (Subtype.val : U → X) contMDiff_subtypeVal).base).obj
      ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor.obj V) :=
    fun z hz ↦ ⟨z, by rw [restrictLocallyRingedSpaceIso_inv_base] at hWV; exact hWV hz, rfl⟩
  have happ := congrArg (fun k ↦ toFun I U (op W) (k.hom s) y)
    (PresheafedSpace.Hom.appLE_def
      (locallyRingedSpaceHom (I := I) (J := I) (Subtype.val : U → X) contMDiff_subtypeVal).toHom
      ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor.obj V) W hle)
  rw [restrictLocallyRingedSpaceIso_inv_appLE U V W hWV]
  refine happ.trans ?_
  change toFun I U (op W) (((holomorphicStructureSheaf I U).presheaf.map (homOfLE hle).op).hom
    (((locallyRingedSpaceHom (I := I) (J := I)
      (Subtype.val : U → X) contMDiff_subtypeVal).c.app _).hom s)) y = _
  rw [map_apply]
  exact locallyRingedSpaceHom_c_app_apply Subtype.val contMDiff_subtypeVal _ s
    ⟨y.val, hle y.property⟩

/-- On matching opens, `(restrictLocallyRingedSpaceIso I X U).hom` sends a section on `V ⊆ U` to
the section on `Subtype.val '' W` (for `W ≤ V`) with the same pointwise values. -/
theorem restrictLocallyRingedSpaceIso_hom_appLE_apply (U : Opens X) (V W : Opens U)
    (hWV : W ≤ (Opens.map (restrictLocallyRingedSpaceIso I X U).hom.base).obj V)
    (s : (holomorphicStructureSheaf I U).obj.obj (op V)) (y : W) :
    toFun I X (op ((Opens.isOpenEmbedding (X := TopCat.of X) U).isOpenMap.functor.obj W))
        (((restrictLocallyRingedSpaceIso I X U).hom.toHom.appLE V W hWV).hom s)
        ⟨y.val.val, Set.mem_image_of_mem _ y.property⟩ =
      toFun I U (op V) s
        ⟨y.val, by rw [restrictLocallyRingedSpaceIso_hom_base] at hWV; exact hWV y.property⟩ := by
  have hWWi : W ≤ (Opens.map (restrictLocallyRingedSpaceIso I X U).inv.base).obj W := by
    rw [restrictLocallyRingedSpaceIso_inv_base]; exact le_rfl
  have hWV' : W ≤ V := by rw [restrictLocallyRingedSpaceIso_hom_base] at hWV; exact hWV
  have hWWh : W ≤ (Opens.map (restrictLocallyRingedSpaceIso I X U).hom.base).obj W := by
    rw [restrictLocallyRingedSpaceIso_hom_base]; exact le_rfl
  have hinv := restrictLocallyRingedSpaceIso_inv_appLE_apply U W W hWWi
    (((restrictLocallyRingedSpaceIso I X U).hom.toHom.appLE V W hWV).hom s) y
  have hfac := PresheafedSpace.Hom.map_appLE (restrictLocallyRingedSpaceIso I X U).hom.toHom
    hWWh (homOfLE hWV').op
  have hid : (restrictLocallyRingedSpaceIso I X U).hom.toHom.appLE W W hWWh ≫
      (restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE W W hWWi =
      𝟙 ((holomorphicStructureSheaf I U).presheaf.obj (op W)) :=
    PresheafedSpace.Hom.iso_hom_appLE_comp_inv_appLE
      ((LocallyRingedSpace.forgetToSheafedSpace ⋙
        SheafedSpace.forgetToPresheafedSpace).mapIso (restrictLocallyRingedSpaceIso I X U))
      W W hWWh hWWi
  have hcomp : ((restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE W W hWWi).hom
      (((restrictLocallyRingedSpaceIso I X U).hom.toHom.appLE V W hWV).hom s) =
      ((holomorphicStructureSheaf I U).presheaf.map (homOfLE hWV').op).hom s := by
    change (((restrictLocallyRingedSpaceIso I X U).hom.toHom.appLE V W hWV ≫
      (restrictLocallyRingedSpaceIso I X U).inv.toHom.appLE W W hWWi).hom s) = _
    rw [← hfac, Category.assoc, hid, Category.comp_id]
  rw [← hinv, hcomp, map_apply]

/-- On stalks at `x : U`, `(restrictLocallyRingedSpaceIso I X U).inv.stalkMap x` factors through
`LocallyRingedSpace.restrictStalkIso` and the open-inclusion stalk map. -/
theorem restrictLocallyRingedSpaceIso_inv_stalkMap (U : Opens X) (x : U) :
    (restrictLocallyRingedSpaceIso I X U).inv.stalkMap x =
      ((locallyRingedSpace I X).restrictStalkIso (Opens.isOpenEmbedding (X := TopCat.of X) U)
          ((restrictLocallyRingedSpaceIso I X U).inv.base x)).hom ≫
        eqToHom (congrArg (locallyRingedSpace I X).presheaf.stalk
          (by rw [restrictLocallyRingedSpaceIso_inv_base]; rfl)) ≫
        (locallyRingedSpaceHom (I := I) (J := I)
          (Subtype.val : U → X) contMDiff_subtypeVal).stalkMap x := by
  let e := Opens.isOpenEmbedding (X := TopCat.of X) U
  let r := (locallyRingedSpace I X).restrictStalkIso e
    ((restrictLocallyRingedSpaceIso I X U).inv.base x)
  refine (Iso.inv_comp_eq r).1 ?_
  have h1 : r.inv = ((locallyRingedSpace I X).ofRestrict e).stalkMap _ :=
    LocallyRingedSpace.restrictStalkIso_inv_eq_ofRestrict _ e _
  have h2 := LocallyRingedSpace.stalkMap_comp (restrictLocallyRingedSpaceIso I X U).inv
    ((locallyRingedSpace I X).ofRestrict e) x
  have h3 := PresheafedSpace.stalkMap.congr_hom _ _ (congrArg LocallyRingedSpace.Hom.toHom
    (restrictLocallyRingedSpaceIso_inv_comp_ofRestrict (I := I) U)) x
  exact (congrArg (· ≫ (restrictLocallyRingedSpaceIso I X U).inv.stalkMap x) h1).trans
    (h2.symm.trans h3)

/-- On stalks at `x : U`, `(restrictLocallyRingedSpaceIso I X U).hom.stalkMap x` factors through
the inverse open-inclusion stalk map and `LocallyRingedSpace.restrictStalkIso`. -/
theorem restrictLocallyRingedSpaceIso_hom_stalkMap (U : Opens X) (x : U) :
    (restrictLocallyRingedSpaceIso I X U).hom.stalkMap x =
      inv ((locallyRingedSpaceHom (I := I) (J := I)
          (Subtype.val : U → X) contMDiff_subtypeVal).stalkMap
          ((restrictLocallyRingedSpaceIso I X U).hom.base x)) ≫
        eqToHom (congrArg (locallyRingedSpace I X).presheaf.stalk
          (by rw [restrictLocallyRingedSpaceIso_hom_base]; rfl)) ≫
        ((locallyRingedSpace I X).restrictStalkIso
          (Opens.isOpenEmbedding (X := TopCat.of X) U) x).inv := by
  let e := Opens.isOpenEmbedding (X := TopCat.of X) U
  let ι := locallyRingedSpaceHom (I := I) (J := I) (Subtype.val : U → X) contMDiff_subtypeVal
  refine (IsIso.eq_inv_comp (ι.stalkMap ((restrictLocallyRingedSpaceIso I X U).hom.base x))).2 ?_
  have h1 := LocallyRingedSpace.stalkMap_comp (restrictLocallyRingedSpaceIso I X U).hom ι
    (x : (locallyRingedSpace I X).restrict e)
  have h2 := PresheafedSpace.stalkMap.congr_hom _ _ (congrArg LocallyRingedSpace.Hom.toHom
    (restrictLocallyRingedSpaceIso_hom_comp_locallyRingedSpaceHom (I := I) U))
    (x : (locallyRingedSpace I X).restrict e)
  have h3 : ((locallyRingedSpace I X).ofRestrict e).toHom.stalkMap
      (x : (locallyRingedSpace I X).restrict e) =
      ((locallyRingedSpace I X).restrictStalkIso e x).inv :=
    (LocallyRingedSpace.restrictStalkIso_inv_eq_ofRestrict (locallyRingedSpace I X) e x).symm
  refine h1.symm.trans (h2.trans ?_)
  rw [h3]
  rfl

end LocallyRingedSpace

end TauCeti.holomorphicStructureSheaf
