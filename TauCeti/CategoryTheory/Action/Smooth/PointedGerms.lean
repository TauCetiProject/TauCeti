/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Smooth.Basic
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Pointed germs on smooth sets

For a group with a topology, assume the coset actions of open subgroups are smooth.
The functor `Action.SmoothSet.openCosets` indexes these actions by inclusion.
For presheaves of modules over a ring, `Action.SmoothSet.pointedGermFunctor` takes the
filtered colimit of the sections on these cosets. Every element has a representative
(`Action.SmoothSet.exists_pointedGerm`). Two representatives agree precisely when they
agree after restriction to a common open subgroup (`Action.SmoothSet.pointedGerm_eq_iff`).

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §V.1,
  for the comparison with smooth representations.
* `CategoryTheory.Limits.colimit_eq_iff` and `TauCeti.ModuleCat.colimit_exists_rep`
  for the filtered colimit presentation.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]
  (h : ∀ H : OpenSubgroup G, isSmooth G (ofMulAction G (G ⧸ (H : Subgroup G))))

variable {R : Type v} [Ring R]

/-- For smooth open coset actions, take the colimit of sections of a module presheaf
under restriction along the coset projections. -/
-- The germ map has the colimit itself as its codomain.
@[expose] noncomputable def pointedGermFunctor :
    ((SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  (Functor.whiskeringLeft _ _ _).obj (openCosets h).op ⋙ colim

/-- The module of pointed germs is the colimit over the opposite order on open subgroups. -/
theorem pointedGermFunctor_obj (F : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    (pointedGermFunctor h).obj F = colimit ((openCosets h).op ⋙ F) := (rfl)

/-- The class of a section on a smooth open coset action in the pointed germ module. -/
noncomputable def pointedGerm (F : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (H : OpenSubgroup G) :
    F.obj (op ((openCosets h).obj H)) ⟶ (pointedGermFunctor h).obj F :=
  colimit.ι ((openCosets h).op ⋙ F) (op H)

/-- A pointed germ is the canonical colimit image at the given open subgroup. -/
theorem pointedGerm_eq_ι (F : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (H : OpenSubgroup G) :
    pointedGerm h F H = colimit.ι ((openCosets h).op ⋙ F) (op H) := (rfl)

/-- Restricting along a coset projection preserves the germ. -/
@[reassoc (attr := simp)]
theorem pointedGerm_restrict (F : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R)
    {H K : OpenSubgroup G} (f : H ⟶ K) :
    F.map ((openCosets h).map f).op ≫ pointedGerm h F H = pointedGerm h F K :=
  colimit.w ((openCosets h).op ⋙ F) f.op

/-- A section and its restriction have the same pointed germ. -/
@[simp]
theorem pointedGerm_restrict_apply (F : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R)
    {H K : OpenSubgroup G} (f : H ⟶ K) (x : F.obj (op ((openCosets h).obj K))) :
    pointedGerm h F H (F.map ((openCosets h).map f).op x) = pointedGerm h F K x :=
  ConcreteCategory.congr_hom (pointedGerm_restrict h F f) x

/-- A morphism of presheaves sends the germ of a section to the germ of its image. -/
@[simp]
theorem pointedGermFunctor_map {F P : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R}
    (α : F ⟶ P) (H : OpenSubgroup G) (x : F.obj (op ((openCosets h).obj H))) :
    (pointedGermFunctor h).map α (pointedGerm h F H x) =
      pointedGerm h P H (α.app _ x) :=
  ConcreteCategory.congr_hom
    (colimit.ι_map (Functor.whiskerLeft (openCosets h).op α) (op H)) x

/-- Each pointed germ of a module presheaf on smooth sets has a representative on a
smooth open coset action. -/
theorem exists_pointedGerm (F : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (x : (pointedGermFunctor h).obj F) :
    ∃ (H : OpenSubgroup G) (s : F.obj (op ((openCosets h).obj H))),
      pointedGerm h F H s = x := by
  obtain ⟨H, s, hs⟩ := TauCeti.ModuleCat.colimit_exists_rep (F := (openCosets h).op ⋙ F) x
  exact ⟨H.unop, s, hs⟩

/-- Sections on two smooth open coset actions have equal pointed germs exactly when their
pullbacks to the cosets of some common open subgroup agree. -/
theorem pointedGerm_eq_iff (F : (SmoothSet G)ᵒᵖ ⥤ ModuleCat.{u} R)
    {H K : OpenSubgroup G} (s : F.obj (op ((openCosets h).obj H)))
    (t : F.obj (op ((openCosets h).obj K))) :
    pointedGerm h F H s = pointedGerm h F K t ↔
      ∃ (L : OpenSubgroup G) (a : L ≤ H) (b : L ≤ K),
        F.map ((openCosets h).map (homOfLE a)).op s =
          F.map ((openCosets h).map (homOfLE b)).op t := by
  have : PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{u} R)) :=
    ModuleCat.forget_preservesFilteredColimits R
  have : PreservesColimitsOfShape (OpenSubgroup G)ᵒᵖ
      (CategoryTheory.forget (ModuleCat.{u} R)) := inferInstance
  rw [pointedGerm_eq_ι, pointedGerm_eq_ι]
  refine (colimit_eq_iff ((openCosets h).op ⋙ F) (i := op H) (j := op K)
    (xi := s) (xj := t)).trans ?_
  constructor
  · rintro ⟨L, a, b, e⟩
    exact ⟨L.unop, leOfHom a.unop, leOfHom b.unop, e⟩
  · rintro ⟨L, a, b, e⟩
    exact ⟨op L, (homOfLE a).op, (homOfLE b).op, e⟩

end Action.SmoothSet
