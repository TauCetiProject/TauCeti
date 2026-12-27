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

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]
  (h : ∀ H : OpenSubgroup G, isSmooth G (ofMulAction G (G ⧸ (H : Subgroup G))))

/-- The coset actions of open subgroups, assumed smooth, with projections along inclusions. -/
-- Expose the coset type for the value formulas.
@[expose] def openCosets : OpenSubgroup G ⥤ SmoothSet G where
  obj H := ⟨_, h H⟩
  map {H K} f := by
    let φ : (G ⧸ (H : Subgroup G)) →[G] (G ⧸ (K : Subgroup G)) :=
      ⟨Subgroup.quotientMapOfLE (leOfHom f), fun g x ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        exact Subgroup.quotientMapOfLE_apply_mk (leOfHom f) (g * a)⟩
    exact ⟨Action.Hom.ofMulActionHom (X := ofMulAction G (G ⧸ (H : Subgroup G)))
      (Y := ofMulAction G (G ⧸ (K : Subgroup G))) φ⟩
  map_id H := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact (Action.Hom.ofMulActionHom_hom_apply _ _).trans
      (Subgroup.quotientMapOfLE_apply_mk (leOfHom (𝟙 H)) a)
  map_comp f g := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    apply (Action.Hom.ofMulActionHom_hom_apply _ _).trans
    apply (Subgroup.quotientMapOfLE_apply_mk (leOfHom (f ≫ g)) a).trans
    symm
    apply (Action.Hom.ofMulActionHom_hom_apply _ _).trans
    apply Eq.trans (congrArg _ (Action.Hom.ofMulActionHom_hom_apply _ _))
    exact (congrArg (Subgroup.quotientMapOfLE (leOfHom g))
      (Subgroup.quotientMapOfLE_apply_mk (leOfHom f) a)).trans
      (Subgroup.quotientMapOfLE_apply_mk (leOfHom g) a)

/-- At each open subgroup the coset diagram has the corresponding smooth coset action. -/
theorem openCosets_obj (H : OpenSubgroup G) :
    (openCosets h).obj H = ⟨_, h H⟩ := (rfl)

/-- The map of smooth coset actions for an inclusion sends a coset to the coset of the
same representative. -/
theorem openCosets_map {H K : OpenSubgroup G} (f : H ⟶ K) (a : G) :
    ((openCosets h).map f).hom.hom (a : G ⧸ (H : Subgroup G)) =
      (a : G ⧸ (K : Subgroup G)) :=
  (Action.Hom.ofMulActionHom_hom_apply _ _).trans
    (Subgroup.quotientMapOfLE_apply_mk (leOfHom f) a)

variable {R : Type u} [Ring R]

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

/-- A morphism of presheaves sends the germ of a section to the germ of its image. -/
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
