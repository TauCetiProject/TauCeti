/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import TauCeti.CategoryTheory.Action.Smooth.Site
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Pointed germs on smooth sets

For a group with a topology, assume the coset actions of open subgroups are smooth.
The functor `Action.SmoothSet.openCosets` indexes these actions by inclusion.
The point `Action.SmoothSet.openCosetsPoint` belongs to the jointly surjective site.
For presheaves with values in a category admitting small colimits in the group universe,
`Action.SmoothSet.pointedGermCocone` presents the presheaf fibre as a colimit
(`Action.SmoothSet.isColimitPointedGermCocone`). Its legs are the maps
`Action.SmoothSet.pointedGerm` from coset sections.
If the category is concrete and its forgetful functor preserves colimits indexed by
the opposite of the open subgroups, every germ has a representative
(`Action.SmoothSet.exists_pointedGerm`). Two representatives agree precisely when they
agree after restriction to a common open subgroup (`Action.SmoothSet.pointedGerm_eq_iff`).

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §V.1,
  for the comparison with smooth representations.
* `GrothendieckTopology.Point.ofIsCofiltered`,
  `GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone`,
  `Limits.Types.jointly_surjective_of_isColimit` and `Limits.IsColimit.eq_iff`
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
    MulAction.mem_fixedPoints.mpr fun k ↦ by
      have hk : (k : G) ∈ MulAction.stabilizer G y := (inf_le_right : V ≤ K) k.property
      exact MulAction.mem_stabilizer_iff.mp hk
  let a : (openCosets h).obj V ⟶ Y := ⟨Action.Hom.ofMulActionHom
    (X := ofMulAction G (G ⧸ (V : Subgroup G))) ((V : Subgroup G).quotientLift y fixed)⟩
  refine ⟨Y, g, hg, V, homOfLE inf_le_left, a, ?_⟩
  apply ObjectProperty.hom_ext
  apply Action.homEquivMulActionHom.injective
  apply Subgroup.quotientHom_ext
  simp only [Action.homEquivMulActionHom_apply, ObjectProperty.FullSubcategory.comp_hom]
  have ha : a.hom.hom (QuotientGroup.mk 1) = y :=
    (Action.Hom.ofMulActionHom_hom_apply _ _).trans
      ((Subgroup.quotientLift_mk 1).trans (one_smul G y))
  refine (congrArg (fun z ↦ g.hom.hom z) ha).trans (hy.trans ?_)
  exact (congrArg (fun z ↦ f.hom.hom z) (openCosets_map_apply_mk h _ 1)).symm

/-- The point of the jointly surjective smooth site given by the open coset diagram. -/
noncomputable def openCosetsPoint :
    GrothendieckTopology.Point.{u} (jointlySurjectivePretopology G).toGrothendieck :=
  ofIsCofiltered.{u} (openCosets h) (openCosets_lift h)

/-- The fibre of the open coset point is the fibre of its cofiltered diagram. -/
@[simp]
theorem openCosetsPoint_fiber :
    (openCosetsPoint h).fiber = ofIsCofiltered.fiber.{u} (openCosets h) := (rfl)

variable {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]

/-- A section on a smooth open coset action defines a germ at the open coset point. -/
noncomputable def pointedGerm (F : (SmoothSet G)ᵒᵖ ⥤ A)
    (H : OpenSubgroup G) :
    F.obj (op ((openCosets h).obj H)) ⟶ (openCosetsPoint h).presheafFiber.obj F :=
  toPresheafFiberOfIsCofiltered.{u} (openCosets h) (openCosets_lift h) H F

/-- Restricting along a coset projection preserves the germ. -/
@[reassoc (attr := simp)]
theorem pointedGerm_restrict (F : (SmoothSet G)ᵒᵖ ⥤ A)
    {H K : OpenSubgroup G} (f : H ⟶ K) :
    F.map ((openCosets h).map f).op ≫ pointedGerm h F H = pointedGerm h F K :=
  toPresheafFiberOfIsCofiltered_w.{u} (openCosets h) (openCosets_lift h) f F

/-- The germ maps are natural in the presheaf. -/
@[reassoc (attr := simp)]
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

/-- A section and its restriction have the same pointed germ. -/
@[simp]
theorem pointedGerm_restrict_apply (F : (SmoothSet G)ᵒᵖ ⥤ A)
    {H K : OpenSubgroup G} (f : H ⟶ K) (x : ToType (F.obj (op ((openCosets h).obj K)))) :
    pointedGerm h F H (F.map ((openCosets h).map f).op x) = pointedGerm h F K x := by
  simpa only [CategoryTheory.comp_apply] using
    ConcreteCategory.congr_hom (pointedGerm_restrict h F f) x

/-- A morphism of presheaves sends the germ of a section to the germ of its image. -/
@[simp]
theorem pointedGerm_naturality_apply {F P : (SmoothSet G)ᵒᵖ ⥤ A}
    (α : F ⟶ P) (H : OpenSubgroup G) (x : ToType (F.obj (op ((openCosets h).obj H)))) :
    (openCosetsPoint h).presheafFiber.map α (pointedGerm h F H x) =
      pointedGerm h P H (α.app _ x) := by
  simpa only [CategoryTheory.comp_apply] using
    ConcreteCategory.congr_hom (pointedGerm_naturality h α H) x

variable [PreservesColimitsOfShape (OpenSubgroup G)ᵒᵖ (CategoryTheory.forget A)]

/-- If the forgetful functor preserves the coset colimit, every germ has a representative
on a smooth open coset action. -/
theorem exists_pointedGerm (F : (SmoothSet G)ᵒᵖ ⥤ A)
    (x : ToType ((openCosetsPoint h).presheafFiber.obj F)) :
    ∃ (H : OpenSubgroup G) (s : ToType (F.obj (op ((openCosets h).obj H)))),
      pointedGerm h F H s = x := by
  have hc := isColimitOfPreserves (CategoryTheory.forget A) (isColimitPointedGermCocone h F)
  obtain ⟨H, s, hs⟩ := Types.jointly_surjective_of_isColimit hc x
  exact ⟨H.unop, s, hs⟩

/-- If the forgetful functor preserves the coset colimit, sections on two smooth open coset
actions have equal germs exactly when they agree after restriction to a common open subgroup. -/
theorem pointedGerm_eq_iff (F : (SmoothSet G)ᵒᵖ ⥤ A)
    {H K : OpenSubgroup G} (s : ToType (F.obj (op ((openCosets h).obj H))))
    (t : ToType (F.obj (op ((openCosets h).obj K)))) :
    pointedGerm h F H s = pointedGerm h F K t ↔
      ∃ (L : OpenSubgroup G) (a : L ≤ H) (b : L ≤ K),
        F.map ((openCosets h).map (homOfLE a)).op s =
          F.map ((openCosets h).map (homOfLE b)).op t := by
  have hc := isColimitPointedGermCocone h F
  refine (hc.eq_iff ((openCosets h).op ⋙ F) (i := op H) (j := op K)
    (xi := s) (xj := t)).trans ?_
  constructor
  · rintro ⟨L, a, b, e⟩
    exact ⟨L.unop, leOfHom a.unop, leOfHom b.unop, e⟩
  · rintro ⟨L, a, b, e⟩
    exact ⟨op L, (homOfLE a).op, (homOfLE b).op, e⟩

end Action.SmoothSet
