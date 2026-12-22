/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Const.Hom
public import TauCeti.CategoryTheory.Pro.Map

/-!
# Pro-objects of an under category

For an object `c` of a category `C`, a pro-object of the under category `Under c` is the same as
a pro-object of `C` under the constant pro-object on `c`:
`TauCeti.Pro.underEquivalence c : Pro (Under c) ≌ Under (Pro.const.obj c)`.

The functor `TauCeti.Pro.toUnder c` forgets the structure maps levelwise, by the prolongation
`(Under.forget c).mapPro`, and remembers them as a single point of the whole pro-object: the image
of the unique morphism from the constant pro-object on the initial object `Under.mk (𝟙 c)`. On the
pro-object presented by a cofiltered diagram `F : I ⥤ Under c` this point is
`TauCeti.Pro.pointOfUnder F : Pro.const.obj c ⟶ Pro.mk (F ⋙ Under.forget c)`, the compatible
family of structure maps `(F.obj i).hom` (`TauCeti.Pro.toUnderObjMkIso`).

The functor is an equivalence. It is faithful because `Under.forget c` is. Every point of
`Pro.mk F` is a compatible family of maps `c ⟶ F.obj i` (`TauCeti.Pro.constHomEquiv`), so it lifts
`F` to a diagram in `Under c`, which gives essential surjectivity. For fullness, a morphism of
pro-objects respecting the points has, at each stage, a representative `F.obj i ⟶ G.obj j`
that respects the structure maps; these are morphisms of `Under c`, and they are compatible
because the faithful functor `Under.forget c` detects equality of stage representatives
(`TauCeti.Pro.π_comp_const_map_map_eq_iff`).

For simplicial sets and `c = Δ[0]` this identifies pointed pro-simplicial sets, pointed by a
morphism from the point into the whole pro-object, with pro-objects of pointed simplicial sets.
Functors on pointed objects, such as homotopy groups, then prolong to pointed pro-objects by
`CategoryTheory.Functor.mapPro`, functorially in pointed morphisms
(`CategoryTheory.Functor.mapProUnder`).
The constant pro-object on a pointed object is pointed by the constant pointing, and the
prolongation takes the constant value there.

## Main definitions

* `TauCeti.Pro.toUnder c`: the functor `Pro (Under c) ⥤ Under (Pro.const.obj c)`.
* `TauCeti.Pro.pointOfUnder F`: the point of `Pro.mk (F ⋙ Under.forget c)` given by the structure
  maps of `F : I ⥤ Under c`.
* `TauCeti.Pro.toUnderObjMkIso F`: the image of `Pro.mk F` is `Pro.mk (F ⋙ Under.forget c)` with
  the point `pointOfUnder F`.
* `TauCeti.Pro.underEquivalence c`: the equivalence `Pro (Under c) ≌ Under (Pro.const.obj c)`.
* `TauCeti.Pro.constCompToUnderIso c`: on constant pro-objects, `toUnder c` is the functor
  `Under.post Pro.const` induced by `Pro.const` on under categories.
* `CategoryTheory.Functor.mapProUnder G`: the prolongation of a functor `G : Under c ⥤ D` to
  pro-objects under `Pro.const.obj c`, with `CategoryTheory.Functor.toUnderCompMapProUnderIso` and
  `CategoryTheory.Functor.postConstCompMapProUnderIso` computing it on images of pro-objects of
  `Under c` and on constant pro-objects.

## References

* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*, Trans. Amer. Math.
  Soc. 353 (2001), §§4–6 (pointed pro-spaces).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.Pro

universe v u

variable {C : Type u} [Category.{v} C] (c : C)
  {I J : Type v} [SmallCategory I] [IsCofiltered I] [SmallCategory J] [IsCofiltered J]

/-- The point of the image in `Pro C` of a pro-object of `Under c`: the image under
`(Under.forget c).mapPro` of the unique morphism from the constant pro-object on the initial
object `Under.mk (𝟙 c)`. It is natural because that constant pro-object is initial. -/
def underPoint :
    (Functor.const (Pro (Under c))).obj (const.obj c) ⟶ (Under.forget c).mapPro where
  app X := ((Under.forget c).constCompMapProIso.inv.app (Under.mk (𝟙 c)) :
      const.obj c ⟶ _) ≫ (Under.forget c).mapPro.map (Under.mkIdInitial.proConst.to X)
  naturality X Y f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
      ← Functor.map_comp]
    congr 2
    exact Under.mkIdInitial.proConst.hom_ext _ _

/-- The components of `underPoint` are images of the morphisms out of the initial constant
pro-object. -/
theorem underPoint_app (X : Pro (Under c)) :
    (underPoint c).app X = ((Under.forget c).constCompMapProIso.inv.app (Under.mk (𝟙 c)) :
      const.obj c ⟶ _) ≫ (Under.forget c).mapPro.map (Under.mkIdInitial.proConst.to X) :=
  (rfl)

/-- On a presented pro-object, the point `underPoint` reads, at each stage, as the structure map
of that stage. -/
@[reassoc (attr := simp)]
theorem underPoint_app_mk_π (F : I ⥤ Under c) (i : I) :
    (underPoint c).app (mk F) ≫ (Under.forget c).mapPro.map (π F i) ≫
        (Under.forget c).constCompMapProIso.hom.app (F.obj i) =
      const.map (F.obj i).hom := by
  have h : Under.mkIdInitial.proConst.to (mk F) ≫ π F i =
      const.map (Under.mkIdInitial.to (F.obj i)) := Under.mkIdInitial.proConst.hom_ext _ _
  have hn := (Under.forget c).constCompMapProIso.hom.naturality (Under.mkIdInitial.to (F.obj i))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [underPoint_app, Category.assoc, ← Functor.map_comp_assoc, h, hn,
    Iso.inv_hom_id_app_assoc]
  simp

/-- The functor from pro-objects of `Under c` to pro-objects of `C` under the constant pro-object
on `c`. It forgets the structure maps levelwise and remembers them as the point `underPoint c`. -/
-- Expose the underlying pro-objects and morphisms so pointed maps can be typed without equality
-- transports.
@[expose]
def toUnder : Pro (Under c) ⥤ Under (const.obj c) :=
  Under.lift (Under.forget c).mapPro (underPoint c)

/-- The underlying pro-object of the image under `toUnder` is the levelwise image under
`Under.forget c`. -/
@[simp]
theorem toUnder_obj_right (X : Pro (Under c)) :
    ((toUnder c).obj X).right = (Under.forget c).mapPro.obj X := (rfl)

/-- The point of the image under `toUnder` is `underPoint`. -/
@[simp]
theorem toUnder_obj_hom (X : Pro (Under c)) :
    ((toUnder c).obj X).hom = (underPoint c).app X := (rfl)

/-- The underlying morphism of the image under `toUnder` is the levelwise image under
`Under.forget c`. -/
@[simp]
theorem toUnder_map_right {X Y : Pro (Under c)} (f : X ⟶ Y) :
    ((toUnder c).map f).right = (Under.forget c).mapPro.map f := (rfl)

/-- Forgetting the point of `toUnder` gives the prolongation of `Under.forget c`. -/
theorem toUnder_comp_forget : toUnder c ⋙ Under.forget _ = (Under.forget c).mapPro := (rfl)

variable {c}

/-- The point of the pro-object presented by `F ⋙ Under.forget c` given by the compatible
family of structure maps `(F.obj i).hom : c ⟶ (F.obj i).right`. -/
def pointOfUnder (F : I ⥤ Under c) : const.obj c ⟶ mk (F ⋙ Under.forget c) :=
  (constHomEquiv c (F ⋙ Under.forget c)).symm ⟨fun i ↦ (F.obj i).hom, fun f ↦ Under.w (F.map f)⟩

/-- At each stage, the point `pointOfUnder F` is the structure map of that stage. -/
@[reassoc (attr := simp)]
theorem pointOfUnder_π (F : I ⥤ Under c) (i : I) :
    pointOfUnder F ≫ π (F ⋙ Under.forget c) i = const.map (F.obj i).hom :=
  constHomEquiv_symm_π _ _ _ i

/-- Read through the levelwise comparison `limCompMapProIso`, the point `underPoint` of a
presented pro-object is `pointOfUnder`. -/
@[reassoc]
theorem underPoint_app_mk_comp_limCompMapProIso_hom_app (F : I ⥤ Under c) :
    (underPoint c).app (mk F) ≫
        ((Under.forget c).limCompMapProIso.hom.app F : _ ⟶ mk (F ⋙ Under.forget c)) =
      pointOfUnder F :=
  hom_ext fun i ↦ by simp

/-- **`toUnder` on presented pro-objects.** The image of the pro-object presented by
`F : I ⥤ Under c` is the pro-object presented by `F ⋙ Under.forget c`, pointed by the structure
maps of `F`. -/
def toUnderObjMkIso (F : I ⥤ Under c) : (toUnder c).obj (mk F) ≅ Under.mk (pointOfUnder F) :=
  Under.isoMk ((Under.forget c).limCompMapProIso.app F)
    (underPoint_app_mk_comp_limCompMapProIso_hom_app F)

/-- The underlying isomorphism of `toUnderObjMkIso` is the levelwise comparison. -/
@[simp]
theorem toUnderObjMkIso_hom_right (F : I ⥤ Under c) :
    (toUnderObjMkIso F).hom.right = (Under.forget c).limCompMapProIso.hom.app F := (rfl)

/-- The underlying inverse of `toUnderObjMkIso` is the inverse levelwise comparison. -/
@[simp]
theorem toUnderObjMkIso_inv_right (F : I ⥤ Under c) :
    (toUnderObjMkIso F).inv.right = (Under.forget c).limCompMapProIso.inv.app F := (rfl)

/-- A pointed morphism between presented pro-objects has, at each stage `j` of the target, a
representative `F.obj i ⟶ G.obj j` that respects the structure maps. -/
private theorem exists_stage {F : I ⥤ Under c} {G : J ⥤ Under c}
    {g : mk (F ⋙ Under.forget c) ⟶ mk (G ⋙ Under.forget c)}
    (hg : pointOfUnder F ≫ g = pointOfUnder G) (j : J) : ∃ (i : I) (h : F.obj i ⟶ G.obj j),
      g ≫ π (G ⋙ Under.forget c) j = π (F ⋙ Under.forget c) i ≫ const.map h.right := by
  obtain ⟨i, h, hh⟩ := exists_π_comp_const_map_eq (F ⋙ Under.forget c) (g ≫ π _ j)
  refine ⟨i, Under.homMk h (const.map_injective ?_), hh.symm⟩
  have hw := congr($hg ≫ π (G ⋙ Under.forget c) j)
  rw [Category.assoc, ← hh, pointOfUnder_π_assoc, pointOfUnder_π, ← const.map_comp] at hw
  exact hw

/-- Every pointed morphism between presented pro-objects comes from a morphism of pro-objects
of `Under c`. -/
private theorem exists_lift {F : I ⥤ Under c} {G : J ⥤ Under c}
    {g : mk (F ⋙ Under.forget c) ⟶ mk (G ⋙ Under.forget c)}
    (hg : pointOfUnder F ≫ g = pointOfUnder G) :
    ∃ f : mk F ⟶ mk G, (Under.forget c).mapPro.map f ≫
      ((Under.forget c).limCompMapProIso.hom.app G : _ ⟶ mk (G ⋙ Under.forget c)) =
      ((Under.forget c).limCompMapProIso.hom.app F : _ ⟶ mk (F ⋙ Under.forget c)) ≫ g := by
  choose i h hh using exists_stage hg
  -- The chosen representatives form a cone because `Under.forget c` detects equality of
  -- stage representatives and their images are compatible representatives of `g`.
  let s : Cone (G ⋙ const) :=
    { pt := mk F
      π :=
        { app j := π F (i j) ≫ const.map (h j)
          naturality j j' b := by
            dsimp
            rw [Category.id_comp, Category.assoc, ← const.map_comp]
            refine (π_comp_const_map_map_eq_iff F (Under.forget c) _ _).1 ?_
            calc π (F ⋙ Under.forget c) (i j') ≫ const.map (h j').right
                _ = g ≫ π (G ⋙ Under.forget c) j' := (hh j').symm
                _ = g ≫ π (G ⋙ Under.forget c) j ≫ const.map (G.map b).right :=
                  congrArg (g ≫ ·) (π_naturality (G ⋙ Under.forget c) b).symm
                _ = π (F ⋙ Under.forget c) (i j) ≫ const.map (h j ≫ G.map b).right := by
                  rw [Under.comp_right, const.map_comp, reassoc_of% (hh j)] } }
  refine ⟨lift s, hom_ext fun j ↦ ?_⟩
  have := Functor.mapPro_map_limCompMapProIso_hom_app_π (Under.forget c) (lift_π s j)
  simp only [Category.assoc]
  exact this.trans (congrArg _ (hh j).symm)

instance : (toUnder c).Faithful where
  map_injective h := (Under.forget c).mapPro.map_injective (congrArg CommaMorphism.right h)

instance : (toUnder c).Full where
  map_surjective {X Y} φ := by
    -- Transport `φ` to the presentations by the chosen diagrams, and lift it there.
    let ψ : Under.mk (pointOfUnder X.diagram) ⟶ Under.mk (pointOfUnder Y.diagram) :=
      (toUnderObjMkIso X.diagram).inv ≫ (toUnder c).map X.mkDiagramIso.hom ≫ φ ≫
        (toUnder c).map Y.mkDiagramIso.inv ≫ (toUnderObjMkIso Y.diagram).hom
    obtain ⟨f, hf⟩ := exists_lift (Under.w ψ)
    have hf' : (toUnder c).map f ≫ (toUnderObjMkIso Y.diagram).hom =
        (toUnderObjMkIso X.diagram).hom ≫ ψ := Under.UnderMorphism.ext hf
    refine ⟨X.mkDiagramIso.inv ≫ f ≫ Y.mkDiagramIso.hom, ?_⟩
    simp only [ψ, ← Category.assoc, cancel_mono] at hf'
    rw [Functor.map_comp, Functor.map_comp, hf']
    simp [← Functor.map_comp]

instance : (toUnder c).EssSurj where
  mem_essImage P := by
    -- The point of `P` is a compatible family of maps from `c` to the stages of the chosen
    -- diagram, which lifts that diagram to `Under c`.
    let x := constHomEquiv c P.right.diagram (P.hom ≫ P.right.mkDiagramIso.inv)
    -- `F ⋙ Under.forget c` is `P.right.diagram` by unfolding `Under.lift`, which is used both
    -- for the naturality of the structure maps and for the ascription of `P.right.mkDiagramIso`.
    let F : P.right.Index ⥤ Under c :=
      Under.lift P.right.diagram
        { app i := x.val i
          naturality _ _ f := by simpa using (x.property f).symm }
    exact ⟨mk F, ⟨toUnderObjMkIso F ≪≫ Under.isoMk
      (P.right.mkDiagramIso : mk (F ⋙ Under.forget c) ≅ P.right)
      ((Iso.eq_comp_inv _).1 ((constHomEquiv c P.right.diagram).symm_apply_apply _))⟩⟩

instance : (toUnder c).IsEquivalence where

variable (c) in
/-- **Pro-objects of an under category.** Pro-objects of `Under c` are equivalent to pro-objects
of `C` under the constant pro-object on `c`, by `toUnder c`. -/
-- Expose the functor, so that the counit can be compared with isomorphisms out of objects of the
-- form `(toUnder c).obj _`.
@[expose]
def underEquivalence : Pro (Under c) ≌ Under (const.obj c) := (toUnder c).asEquivalence

@[simp]
theorem underEquivalence_functor : (underEquivalence c).functor = toUnder c := (rfl)

/-- The pro-object of `Under c` corresponding to the pro-object presented by `F ⋙ Under.forget c`
with the point given by the structure maps of `F` is `Pro.mk F`. -/
def underEquivalenceInverseObjMkIso (F : I ⥤ Under c) :
    (underEquivalence c).inverse.obj (Under.mk (pointOfUnder F)) ≅ mk F :=
  (toUnder c).preimageIso
    ((underEquivalence c).counitIso.app (Under.mk (pointOfUnder F)) ≪≫ (toUnderObjMkIso F).symm)

/-- Under `toUnder`, the comparison `underEquivalenceInverseObjMkIso F` is the counit of
`underEquivalence c` followed by the inverse of `toUnderObjMkIso F`. -/
@[simp]
theorem toUnder_map_underEquivalenceInverseObjMkIso_hom (F : I ⥤ Under c) :
    (toUnder c).map (underEquivalenceInverseObjMkIso F).hom =
      ((underEquivalence c).counit.app (Under.mk (pointOfUnder F)) :
        (toUnder c).obj ((underEquivalence c).inverse.obj _) ⟶ _) ≫ (toUnderObjMkIso F).inv :=
  (toUnder c).map_preimage _

/-- Under `toUnder`, the inverse comparison `underEquivalenceInverseObjMkIso F` is
`toUnderObjMkIso F` followed by the inverse counit of `underEquivalence c`. -/
@[simp]
theorem toUnder_map_underEquivalenceInverseObjMkIso_inv (F : I ⥤ Under c) :
    (toUnder c).map (underEquivalenceInverseObjMkIso F).inv =
      (toUnderObjMkIso F).hom ≫ ((underEquivalence c).counitInv.app (Under.mk (pointOfUnder F)) :
        _ ⟶ (toUnder c).obj ((underEquivalence c).inverse.obj _)) :=
  (toUnder c).map_preimage _

/-- On a constant pro-object, the point `underPoint` is, through the comparison
`constCompMapProIso` of `Under.forget c`, the constant structure map. -/
@[reassoc (attr := simp)]
theorem underPoint_app_const_comp_constCompMapProIso_hom_app (X : Under c) :
    (underPoint c).app (const.obj X) ≫ (Under.forget c).constCompMapProIso.hom.app X =
      const.map X.hom := by
  -- As in `underPoint_app_mk_π`: the point is the image of the morphism out of the initial
  -- constant pro-object, which is constant.
  have h : Under.mkIdInitial.proConst.to (const.obj X) = const.map (Under.mkIdInitial.to X) :=
    Under.mkIdInitial.proConst.hom_ext _ _
  have hn := (Under.forget c).constCompMapProIso.hom.naturality (Under.mkIdInitial.to X)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [underPoint_app, h, Category.assoc, hn, Iso.inv_hom_id_app_assoc, Under.forget_map,
    Under.mkIdInitial_to_right]

variable (c) in
/-- On constant pro-objects, `toUnder c` is the functor that `const` induces on under categories:
the constant pro-object on an object `X` under `c` lies under the constant pro-object on `c` by the
constant structure map `const.map X.hom`. -/
def constCompToUnderIso : const ⋙ toUnder c ≅ Under.post const :=
  NatIso.ofComponents
    (fun X ↦ Under.isoMk ((Under.forget c).constCompMapProIso.app X)
      (underPoint_app_const_comp_constCompMapProIso_hom_app X))
    fun f ↦ Under.UnderMorphism.ext ((Under.forget c).constCompMapProIso.hom.naturality f)

/-- The comparison `constCompToUnderIso c` is the comparison `constCompMapProIso` of
`Under.forget c` on underlying pro-objects. -/
@[simp]
theorem constCompToUnderIso_hom_app_right (X : Under c) :
    ((constCompToUnderIso c).hom.app X).right =
      (Under.forget c).constCompMapProIso.hom.app X := (rfl)

/-- The inverse comparison `constCompToUnderIso c` is the inverse comparison
`constCompMapProIso` of `Under.forget c` on underlying pro-objects. -/
@[simp]
theorem constCompToUnderIso_inv_app_right (X : Under c) :
    ((constCompToUnderIso c).inv.app X).right =
      (Under.forget c).constCompMapProIso.inv.app X := (rfl)

end TauCeti.Pro

namespace CategoryTheory.Functor

open TauCeti TauCeti.Pro

universe v u

variable {C : Type u} [Category.{v} C] {c : C} {I : Type v} [SmallCategory I] [IsCofiltered I]
  {D : Type*} [Category.{v} D] (G : Under c ⥤ D)

/-- The prolongation of a functor `G : Under c ⥤ D` to pro-objects under the constant pro-object
on `c`: such a pro-object is read as a pro-object of `Under c` by `TauCeti.Pro.underEquivalence c`,
and `G` is applied levelwise by `CategoryTheory.Functor.mapPro`
(`CategoryTheory.Functor.mapProUnderIso`). -/
def mapProUnder : Under (Pro.const.obj c) ⥤ Pro D :=
  (Pro.underEquivalence c).inverse ⋙ G.mapPro

/-- The prolongation `G.mapProUnder` is the inverse of `TauCeti.Pro.underEquivalence c` followed by
the levelwise prolongation `G.mapPro`. -/
def mapProUnderIso : G.mapProUnder ≅ (Pro.underEquivalence c).inverse ⋙ G.mapPro :=
  Iso.refl _

/-- On the image of a pro-object of `Under c`, the prolongation `G.mapProUnder` is the
prolongation `G.mapPro`. -/
def toUnderCompMapProUnderIso : Pro.toUnder c ⋙ G.mapProUnder ≅ G.mapPro :=
  isoWhiskerLeft _ G.mapProUnderIso ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight (Pro.underEquivalence c).unitIso.symm G.mapPro ≪≫ G.mapPro.leftUnitor

/-- On constant pro-objects, `G.mapProUnder` is the constant pro-object on the value of `G`. -/
def postConstCompMapProUnderIso : Under.post Pro.const ⋙ G.mapProUnder ≅ G ⋙ Pro.const :=
  isoWhiskerRight (Pro.constCompToUnderIso c).symm _ ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft Pro.const G.toUnderCompMapProUnderIso ≪≫ G.constCompMapProIso

/-- The prolongation `G.mapProUnder` inverts the image of a levelwise map of cofiltered diagrams
in `Under c` whose components `G` sends to isomorphisms. -/
theorem isIso_mapProUnder_map_toUnder_map_lim_map {F F' : I ⥤ Under c} (a : F ⟶ F')
    [∀ i, IsIso (G.map (a.app i))] :
    IsIso (G.mapProUnder.map ((Pro.toUnder c).map (Pro.lim.map a))) :=
  have := G.isIso_mapPro_map_lim_map a
  (NatIso.isIso_map_iff G.toUnderCompMapProUnderIso (Pro.lim.map a)).2 this

end CategoryTheory.Functor
