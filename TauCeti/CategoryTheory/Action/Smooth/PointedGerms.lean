/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import TauCeti.CategoryTheory.Action.Smooth.Site
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Pointed germs on smooth sets

For a group with a topology, assume the coset actions of open subgroups are smooth.
The functor `Action.SmoothSet.openCosets` indexes these actions by inclusion.
The point `Action.SmoothSet.openCosetsPoint` belongs to the jointly surjective site.
The base elements are compatible with projections (`Action.SmoothSet.map_openCosetsPointBase`).
Their images give all elements of the fibre (`Action.SmoothSet.exists_map_openCosetsPointBase`),
with equality detected by restriction (`Action.SmoothSet.map_openCosetsPointBase_eq_iff`).
For presheaves with values in a category admitting small colimits in the group universe,
`Action.SmoothSet.pointedGermCocone` presents the presheaf fibre as a colimit
(`Action.SmoothSet.isColimitPointedGermCocone`). Its legs are the maps
`Action.SmoothSet.pointedGerm` from coset sections.
If the category is concrete and its forgetful functor preserves the colimit of the
coset diagram for the given presheaf, every germ has a representative
(`Action.SmoothSet.exists_pointedGerm`). Two representatives agree precisely when they
agree after restriction to a common open subgroup (`Action.SmoothSet.pointedGerm_eq_iff`).

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §V.1,
  for the comparison with smooth representations.
* `GrothendieckTopology.Point.ofIsCofiltered`,
  `GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone`,
  `Limits.Concrete.isColimit_exists_rep` and `Limits.Concrete.isColimit_rep_eq_iff_exists`
  for the filtered colimit presentation.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]
  (h : ∀ H : OpenSubgroup G, isSmooth G (ofMulAction G (G ⧸ (H : Subgroup G))))

open GrothendieckTopology.Point

-- The coset index is small in the universe of the group.
local instance : InitiallySmall.{u} (OpenSubgroup G) :=
  initiallySmall_of_essentiallySmall (OpenSubgroup G)

/-- A map from an open coset action lifts through a covering sieve after restriction to
a smaller open subgroup. -/
private theorem openCosets_lift ⦃X : SmoothSet G⦄ (S : Sieve X)
    (hS : S ∈ (jointlySurjectivePretopology G).toGrothendieck X)
    ⦃U : OpenSubgroup G⦄ (f : (openCosets h).obj U ⟶ X) :
    ∃ (Y : SmoothSet G) (g : Y ⟶ X) (_ : S g) (V : OpenSubgroup G) (q : V ⟶ U)
      (a : (openCosets h).obj V ⟶ Y), a ≫ g = (openCosets h).map q ≫ f := by
  obtain ⟨Y, g, hg, y₀, hy⟩ := (mem_toGrothendieck_jointlySurjectivePretopology_iff.mp hS)
    ((forgetToType G).map f (QuotientGroup.mk 1))
  let y : Y.obj.V := y₀
  let K : OpenSubgroup G := ⟨MulAction.stabilizer G y, (isSmooth_iff _).mp Y.property y⟩
  let V := U ⊓ K
  have fixed : y ∈ MulAction.fixedPoints (V : Subgroup G) Y.obj.V :=
    MulAction.mem_fixedPoints_iff_le_stabilizer.mpr
      (OpenSubgroup.toSubgroup_le.mpr (inf_le_right : V ≤ K))
  refine ⟨Y, g, hg, V, homOfLE inf_le_left, cosetLift (h V) (Y := Y) y fixed, ?_⟩
  apply cosetHom_ext (h V)
  -- Match the carriers of the forgetful functor with the underlying action types.
  erw [forgetToType_map_apply g, forgetToType_map_apply f, Action.Hom.toMulActionHom_apply g.hom,
    Action.Hom.toMulActionHom_apply f.hom] at hy
  simp only [ObjectProperty.FullSubcategory.comp_hom, Action.comp_hom]
  -- The carriers of the open coset actions reduce to the corresponding quotients.
  erw [types_comp_apply _ g.hom.hom, types_comp_apply _ f.hom.hom, cosetLift_apply_mk, one_smul,
    openCosets_map_apply_mk h (homOfLE inf_le_left : V ⟶ U) 1]
  exact hy

/-- The point of the jointly surjective smooth site given by the open coset diagram. -/
noncomputable def openCosetsPoint :
    GrothendieckTopology.Point.{u} (jointlySurjectivePretopology G).toGrothendieck :=
  ofIsCofiltered.{u} (openCosets h) (openCosets_lift h)

/-- The fibre of the open coset point is the fibre of its cofiltered diagram. -/
@[simp]
theorem openCosetsPoint_fiber :
    (openCosetsPoint h).fiber = ofIsCofiltered.fiber.{u} (openCosets h) := (rfl)

/-- The identity on the coset action represents its base element in the point's fibre. -/
noncomputable def openCosetsPointBase (H : OpenSubgroup G) :
    (openCosetsPoint h).fiber.obj ((openCosets h).obj H) :=
  ofIsCofiltered.fiberMk.{u} (p := openCosets h) (U := H) (𝟙 _)

/-- The image of the base element is represented by the given morphism. -/
private theorem map_openCosetsPointBase_eq_fiberMk {H : OpenSubgroup G} {X : SmoothSet G}
    (f : (openCosets h).obj H ⟶ X) :
    (openCosetsPoint h).fiber.map f (openCosetsPointBase h H) =
      ofIsCofiltered.fiberMk.{u} (p := openCosets h) (U := H) f := by
  have e := ofIsCofiltered.fiber_map_fiberMk.{u} (p := openCosets h) (U := H)
    (𝟙 ((openCosets h).obj H)) f
  rw [Category.id_comp] at e
  exact e

/-- A coset projection sends the base element to the base element. -/
@[simp↓]
theorem map_openCosetsPointBase {H K : OpenSubgroup G} (f : H ⟶ K) :
    (openCosetsPoint h).fiber.map ((openCosets h).map f) (openCosetsPointBase h H) =
      openCosetsPointBase h K :=
  (map_openCosetsPointBase_eq_fiberMk h ((openCosets h).map f)).trans
    (ofIsCofiltered.fiberMk_map.{u} (openCosets h) f)

/-- Every element of the fibre is the image of a base element. -/
theorem exists_map_openCosetsPointBase {X : SmoothSet G} (x : (openCosetsPoint h).fiber.obj X) :
    ∃ (H : OpenSubgroup G) (f : (openCosets h).obj H ⟶ X),
      (openCosetsPoint h).fiber.map f (openCosetsPointBase h H) = x := by
  obtain ⟨H, f, hf⟩ := ofIsCofiltered.fiberMk_jointly_surjective.{u}
    (p := openCosets h) (X := X) x
  exact ⟨H, f, (map_openCosetsPointBase_eq_fiberMk h f).trans hf⟩

/-- Two maps agree on the base element precisely when they agree after restriction
to a smaller open subgroup. -/
theorem map_openCosetsPointBase_eq_iff {H : OpenSubgroup G} {X : SmoothSet G}
    (f g : (openCosets h).obj H ⟶ X) :
    (openCosetsPoint h).fiber.map f (openCosetsPointBase h H) =
      (openCosetsPoint h).fiber.map g (openCosetsPointBase h H) ↔
    ∃ (V : OpenSubgroup G) (q : V ⟶ H), (openCosets h).map q ≫ f = (openCosets h).map q ≫ g := by
  rw [map_openCosetsPointBase_eq_fiberMk, map_openCosetsPointBase_eq_fiberMk]
  refine ⟨fun e => ofIsCofiltered.exists_of_fiberMk_eq_fiberMk.{u} e, ?_⟩
  rintro ⟨V, q, e⟩
  rw [← ofIsCofiltered.fiberMk_map_comp.{u} (openCosets h) q f, e,
    ofIsCofiltered.fiberMk_map_comp.{u}]


variable {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]

/-- A section on a smooth open coset action defines a germ at the open coset point. -/
noncomputable def pointedGerm (F : (SmoothSet G)ᵒᵖ ⥤ A)
    (H : OpenSubgroup G) :
    F.obj (op ((openCosets h).obj H)) ⟶ (openCosetsPoint h).presheafFiber.obj F :=
  toPresheafFiberOfIsCofiltered.{u} (openCosets h) (openCosets_lift h) H F

/-- The pointed germ is the canonical fibre map at the base element. -/
theorem pointedGerm_def (F : (SmoothSet G)ᵒᵖ ⥤ A) (H : OpenSubgroup G) :
    pointedGerm h F H =
      (openCosetsPoint h).toPresheafFiber _ (openCosetsPointBase h H) F := (rfl)

/-- Restricting along a coset projection preserves the germ. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem pointedGerm_restrict (F : (SmoothSet G)ᵒᵖ ⥤ A)
    {H K : OpenSubgroup G} (f : H ⟶ K) :
    F.map ((openCosets h).map f).op ≫ pointedGerm h F H = pointedGerm h F K :=
  toPresheafFiberOfIsCofiltered_w.{u} (openCosets h) (openCosets_lift h) f F

/-- The germ maps are natural in the presheaf. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem pointedGerm_naturality {F P : (SmoothSet G)ᵒᵖ ⥤ A}
    (α : F ⟶ P) (H : OpenSubgroup G) :
    pointedGerm h F H ≫ (openCosetsPoint h).presheafFiber.map α =
      α.app _ ≫ pointedGerm h P H :=
  toPresheafFiberOfIsCofiltered_naturality.{u} (openCosets h) (openCosets_lift h) α H

/-- The cocone of germs of sections on the smooth open coset actions. -/
-- Expose the vertex so that `IsColimit.desc` has the presheaf fibre as its source
-- and `IsColimit.fac` applies directly to the germ maps in importing modules.
@[expose] noncomputable def pointedGermCocone (F : (SmoothSet G)ᵒᵖ ⥤ A) :
    Cocone ((openCosets h).op ⋙ F) where
  pt := (openCosetsPoint h).presheafFiber.obj F
  ι.app H := pointedGerm h F H.unop
  ι.naturality _ _ f :=
    (pointedGerm_restrict h F f.unop).trans (Category.comp_id _).symm

/-- The vertex of the germ cocone is the presheaf fibre at the open coset point. -/
@[simp]
theorem pointedGermCocone_pt (F : (SmoothSet G)ᵒᵖ ⥤ A) :
    (pointedGermCocone h F).pt = (openCosetsPoint h).presheafFiber.obj F := (rfl)

/-- The legs of the germ cocone are the canonical germ maps. -/
@[simp]
theorem pointedGermCocone_ι_app (F : (SmoothSet G)ᵒᵖ ⥤ A) (H : (OpenSubgroup G)ᵒᵖ) :
    (pointedGermCocone h F).ι.app H = pointedGerm h F H.unop := (rfl)

/-- The pointed germ maps exhibit the presheaf fibre as a colimit of coset sections. -/
noncomputable def isColimitPointedGermCocone (F : (SmoothSet G)ᵒᵖ ⥤ A) :
    IsColimit (pointedGermCocone h F) :=
  isColimitPresheafFiberOfIsCofilteredCocone.{u} (openCosets h) (openCosets_lift h) F

variable {FA : A → A → Type*} {CA : A → Type*}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]

/-- If the forgetful functor preserves the coset colimit, every germ has a representative
on a smooth open coset action. -/
theorem exists_pointedGerm (F : (SmoothSet G)ᵒᵖ ⥤ A)
    [PreservesColimit ((openCosets h).op ⋙ F) (CategoryTheory.forget A)]
    (x : ToType ((openCosetsPoint h).presheafFiber.obj F)) :
    ∃ (H : OpenSubgroup G) (s : ToType (F.obj (op ((openCosets h).obj H)))),
      pointedGerm h F H s = x := by
  obtain ⟨H, s, hs⟩ := Concrete.isColimit_exists_rep _ (isColimitPointedGermCocone h F) x
  exact ⟨H.unop, s, hs⟩

/-- If the forgetful functor preserves the coset colimit, sections on two smooth open coset
actions have equal germs exactly when they agree after restriction to a common open subgroup. -/
theorem pointedGerm_eq_iff (F : (SmoothSet G)ᵒᵖ ⥤ A)
    [PreservesColimit ((openCosets h).op ⋙ F) (CategoryTheory.forget A)]
    {H K : OpenSubgroup G} (s : ToType (F.obj (op ((openCosets h).obj H))))
    (t : ToType (F.obj (op ((openCosets h).obj K)))) :
    pointedGerm h F H s = pointedGerm h F K t ↔
      ∃ (L : OpenSubgroup G) (a : L ≤ H) (b : L ≤ K),
        F.map ((openCosets h).map (homOfLE a)).op s =
          F.map ((openCosets h).map (homOfLE b)).op t := by
  refine (Concrete.isColimit_rep_eq_iff_exists ((openCosets h).op ⋙ F) (i := op H) (j := op K)
    (isColimitPointedGermCocone h F) s t).trans ?_
  constructor
  · rintro ⟨L, a, b, e⟩
    exact ⟨L.unop, leOfHom a.unop, leOfHom b.unop, e⟩
  · rintro ⟨L, a, b, e⟩
    exact ⟨op L, (homOfLE a).op, (homOfLE b).op, e⟩

end Action.SmoothSet
