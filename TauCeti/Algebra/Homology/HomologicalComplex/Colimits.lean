/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import TauCeti.Algebra.Homology.HomologicalComplex.QuotSMulTop
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Colimits of homological complexes

Mathlib's `Mathlib.Algebra.Homology.HomologicalComplexLimits` computes colimits of homological
complexes degreewise, one shape at a time: a category with colimits of shape `J` gives homological
complexes with colimits of shape `J`. This file packages these into the size-bounded class: a
category with colimits of size `(w, w')` gives homological complexes with colimits of size
`(w, w')` (`HomologicalComplex.hasColimitsOfSize`). Constructions stated for a category with all
small colimits, such as the K-presheaf of germs of a presheaf, then apply to presheaves of
complexes.

It also records that, in an abelian category whose colimits of shape `J` are exact, the homology
functors of homological complexes preserve colimits of shape `J`
(`HomologicalComplex.preservesColimitsOfShape_homologyFunctor`). Consequently, if all transition
maps out of some index `i₀` of a filtered diagram are quasi-isomorphisms, then so is the leg at `i₀`
of a colimit cocone (`HomologicalComplex.quasiIso_ι_of_isColimit`); for a sequence it suffices
that the successive transition maps are quasi-isomorphisms
(`HomologicalComplex.quasiIso_ι_zero_of_isColimit`).

For complexes in a concrete category whose forgetful functor preserves filtered colimits, the
elements of a filtered colimit are described as usual: each comes from some term of the diagram
(`HomologicalComplex.isColimit_exists_rep`), and two elements of a term agree in the colimit iff
they agree in a later term (`HomologicalComplex.isColimit_ι_eq_iff`). A filtered colimit of
complexes of abelian groups that are `p`-torsion-free in some degree is therefore `p`-torsion-free
in that degree (`HomologicalComplex.isSMulRegular_of_isColimit`), and reduction modulo a natural
number commutes with filtered colimits of complexes of abelian groups
(`HomologicalComplex.isColimitMapCoconeQuotSMulTopFunctor`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

universe w w' v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} (c : ComplexShape ι)

/-- Homological complexes in a category with colimits of size `(w, w')` have colimits of that
size, computed degreewise. -/
instance hasColimitsOfSize [HasColimitsOfSize.{w, w'} C] :
    HasColimitsOfSize.{w, w'} (HomologicalComplex C c) :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- In an abelian category whose colimits of shape `J` exist and are exact, the homology functor of
homological complexes in degree `i` preserves colimits of shape `J`: it is isomorphic to the
homology of the short complex at `i` (`HomologicalComplex.homologyFunctorIso`), and both forming
that short complex and taking its homology preserve these colimits. -/
instance preservesColimitsOfShape_homologyFunctor {A : Type*} [Category* A] [Abelian A]
    {J : Type*} [Category* J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] (i : ι) :
    PreservesColimitsOfShape J (homologyFunctor A c i) :=
  preservesColimitsOfShape_of_natIso (homologyFunctorIso A c i).symm

section QuasiIso

variable {A : Type*} [Category* A] [Abelian A] {c}

/-- In an abelian category whose colimits of shape `J` exist and are exact, for `J` filtered, the
leg at `i₀` of a colimit cocone on a diagram of homological complexes is a quasi-isomorphism if all
the transition maps out of `i₀` are quasi-isomorphisms. -/
lemma quasiIso_ι_of_isColimit {J : Type*} [Category* J] [IsFiltered J]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] {G : J ⥤ HomologicalComplex A c}
    {s : Cocone G} (hs : IsColimit s) {i₀ : J} (hG : ∀ ⦃j : J⦄ (f : i₀ ⟶ j), QuasiIso (G.map f)) :
    QuasiIso (s.ι.app i₀) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h : (G ⋙ homologyFunctor A c i).IsEventuallyConstantFrom i₀ := fun j f ↦ by
    have := hG f
    exact (quasiIsoAt_iff_isIso_homologyMap (G.map f) i).1 inferInstance
  exact h.isIso_ι_of_isColimit (isColimitOfPreserves (homologyFunctor A c i) hs)

/-- In an abelian category whose sequential colimits exist and are exact, the leg at `0` of a
colimit cocone on a sequence of homological complexes is a quasi-isomorphism if every transition
map `G k ⟶ G (k + 1)` is a quasi-isomorphism. -/
lemma quasiIso_ι_zero_of_isColimit [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    {G : ℕ ⥤ HomologicalComplex A c} {s : Cocone G} (hs : IsColimit s)
    (hG : ∀ k, QuasiIso (G.map (homOfLE (Nat.le_succ k)))) :
    QuasiIso (s.ι.app 0) := by
  refine quasiIso_ι_of_isColimit hs fun j f ↦ (quasiIso_iff _).2 fun i ↦ ?_
  rw [quasiIsoAt_iff_isIso_homologyMap]
  -- In each degree the homology of the sequence is eventually constant from `0`.
  exact Functor.isEventuallyConstantFrom_of_isIso_map_succ (F := G ⋙ homologyFunctor A c i)
    (fun k _ ↦ (quasiIsoAt_iff_isIso_homologyMap _ i).1 ((quasiIso_iff _).1 (hG k) i)) f

end QuasiIso

section Elements

variable {c} {J : Type*} [Category* J]

section Concrete

variable {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [HasColimitsOfShape J C]
  [PreservesColimitsOfShape J (CategoryTheory.forget C)]
  {G : J ⥤ HomologicalComplex C c} {s : Cocone G} (hs : IsColimit s)

include hs

/-- If the forgetful functor of a concrete category preserves colimits of shape `J`, for instance
the one from abelian groups for small filtered `J`, then every element of a colimit of complexes of
shape `J` comes from a term of the diagram. -/
lemma isColimit_exists_rep {i : ι} (x : ToType (s.pt.X i)) :
    ∃ (j : J) (y : ToType ((G.obj j).X i)), (s.ι.app j).f i y = x :=
  Concrete.isColimit_exists_rep _ (isColimitOfPreserves (eval C c i) hs) x

/-- Two elements of a term of a filtered diagram of complexes agree in the colimit iff they agree
in a later term. -/
lemma isColimit_ι_eq_iff [IsFiltered J] {j : J} {i : ι} (x y : ToType ((G.obj j).X i)) :
    (s.ι.app j).f i x = (s.ι.app j).f i y ↔
      ∃ (k : J) (f : j ⟶ k), (G.map f).f i x = (G.map f).f i y :=
  (isColimitOfPreserves (eval C c i) hs).eq_iff' x y

end Concrete

/-- A filtered colimit of complexes of abelian groups that are `p`-torsion-free in degree `i` is
`p`-torsion-free in degree `i`. -/
lemma isSMulRegular_of_isColimit [IsFiltered J] [HasColimitsOfShape J AddCommGrpCat.{w}]
    [PreservesColimitsOfShape J (CategoryTheory.forget AddCommGrpCat.{w})]
    {G : J ⥤ HomologicalComplex AddCommGrpCat.{w} c} {s : Cocone G} (hs : IsColimit s) {p : ℕ}
    {i : ι} (hG : ∀ j, IsSMulRegular ((G.obj j).X i) p) : IsSMulRegular (s.pt.X i) p := by
  refine .of_right_eq_zero_of_smul fun x hx ↦ ?_
  obtain ⟨j, x, rfl⟩ := isColimit_exists_rep hs x
  rw [← map_nsmul, ← map_zero ((s.ι.app j).f i).hom, isColimit_ι_eq_iff hs] at hx
  obtain ⟨k, f, hf⟩ := hx
  rw [← map_zero ((s.ι.app j).f i).hom, isColimit_ι_eq_iff hs]
  exact ⟨k, f, hG k (by simpa using hf)⟩

section QuotSMulTop

/-- An element of a term of a diagram of complexes has the same image in the apex of a cocone as
its image in a later term. -/
private lemma ι_app_f_map_f_apply {G : J ⥤ HomologicalComplex AddCommGrpCat.{w} c} (s : Cocone G)
    {j k : J} (f : j ⟶ k) {i : ι} (x : (G.obj j).X i) :
    ((s.ι.app k).f i).hom (((G.map f).f i).hom x) = ((s.ι.app j).f i).hom x :=
  ConcreteCategory.congr_hom (congr_hom (s.w f) i) x

variable [IsFiltered J] [HasColimitsOfShape J AddCommGrpCat.{w}]
  [PreservesColimitsOfShape J (CategoryTheory.forget AddCommGrpCat.{w})] (a : ℕ)

section Cocone

variable {G : J ⥤ HomologicalComplex AddCommGrpCat.{w} c} {s : Cocone G} (hs : IsColimit s)

include hs

/-- Two elements of terms of a filtered diagram of complexes whose images in a colimit are
congruent modulo `a` become congruent modulo `a` in a later term. -/
private lemma exists_toQuotSMulTop_map_eq {j k : J} {i : ι} (x : (G.obj j).X i)
    (y : (G.obj k).X i)
    (h : ((s.pt.toQuotSMulTop a).f i).hom (((s.ι.app j).f i).hom x) =
      ((s.pt.toQuotSMulTop a).f i).hom (((s.ι.app k).f i).hom y)) :
    ∃ (l : J) (f : j ⟶ l) (g : k ⟶ l),
      (((G.obj l).toQuotSMulTop a).f i).hom (((G.map f).f i).hom x) =
        (((G.obj l).toQuotSMulTop a).f i).hom (((G.map g).f i).hom y) := by
  obtain ⟨z, hz⟩ := toQuotSMulTop_f_apply_eq_iff.1 h
  obtain ⟨m, z, rfl⟩ := isColimit_exists_rep hs z
  -- Move `x`, `y` and `z` to a common term, where `x - y - a • z` vanishes in the colimit.
  let fj := IsFiltered.firstToMax₃ j k m
  let fk := IsFiltered.secondToMax₃ j k m
  let fm := IsFiltered.thirdToMax₃ j k m
  have key : ((s.ι.app _).f i).hom (((G.map fj).f i).hom x - ((G.map fk).f i).hom y -
      a • ((G.map fm).f i).hom z) = ((s.ι.app _).f i).hom 0 := by
    rw [map_zero, map_sub, map_sub, map_nsmul, ι_app_f_map_f_apply, ι_app_f_map_f_apply,
      ι_app_f_map_f_apply, hz, sub_self]
  obtain ⟨l, g, hg⟩ := (isColimit_ι_eq_iff hs _ _).1 key
  refine ⟨l, fj ≫ g, fk ≫ g, toQuotSMulTop_f_apply_eq_iff.2 ⟨((G.map (fm ≫ g)).f i).hom z, ?_⟩⟩
  rw [map_zero, map_sub, map_sub, map_nsmul, sub_eq_zero] at hg
  simp only [G.map_comp, comp_f, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  exact hg.symm

/-- Reduction modulo `a` commutes with filtered colimits of complexes of abelian groups: it sends a
colimit cocone to a colimit cocone. -/
noncomputable def isColimitMapCoconeQuotSMulTopFunctor :
    IsColimit ((quotSMulTopFunctor c a).mapCocone s) :=
  isColimitOfEval _ _ fun i ↦ TauCeti.AddCommGrpCat.isColimitOfJointlySurjective _
    (fun x ↦ by
      obtain ⟨y, rfl⟩ := s.pt.toQuotSMulTop_f_surjective a i x
      obtain ⟨j, z, rfl⟩ := isColimit_exists_rep hs y
      exact ⟨j, ((G.obj j).toQuotSMulTop a).f i z, quotSMulTopMap_f_apply _ _⟩)
    (fun j k x y h ↦ by
      obtain ⟨x, rfl⟩ := (G.obj j).toQuotSMulTop_f_surjective a i x
      obtain ⟨y, rfl⟩ := (G.obj k).toQuotSMulTop_f_surjective a i y
      obtain ⟨l, f, g, h⟩ := exists_toQuotSMulTop_map_eq a hs x y
        ((quotSMulTopMap_f_apply _ _).symm.trans (h.trans (quotSMulTopMap_f_apply _ _)))
      -- The legs of the reduced diagram are the reductions of the maps of `G`.
      exact ⟨l, f, g, (quotSMulTopMap_f_apply (G.map f) x).trans
        (h.trans (quotSMulTopMap_f_apply (G.map g) y).symm)⟩)

end Cocone

/-- Reduction modulo `a` preserves filtered colimits of complexes of abelian groups. -/
instance preservesColimitsOfShape_quotSMulTopFunctor :
    PreservesColimitsOfShape J
      (quotSMulTopFunctor c a : HomologicalComplex AddCommGrpCat.{w} c ⥤ _) where
  preservesColimit := preservesColimit_of_preserves_colimit_cocone (colimit.isColimit _)
    (isColimitMapCoconeQuotSMulTopFunctor a (colimit.isColimit _))

end QuotSMulTop

end Elements

end HomologicalComplex
