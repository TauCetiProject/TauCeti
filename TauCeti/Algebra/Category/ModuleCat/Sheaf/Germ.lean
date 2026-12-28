/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
import TauCeti.Topology.Sheaves.Stalks.Support

/-!
# Sections, germs and restriction maps of sheaves of modules

Let `R` be a sheaf of commutative rings on a topological space `X`. Sheaves of modules over `R` are
sheaves of modules over the sheaf of rings `TauCeti.SheafOfModules.ringCatSheaf R` that forgets
commutativity. This file records the sections over an open `U` and the stalk at a point `x` as
functors to modules over the commutative rings `R(U)` and `R_x`, with the germ and restriction maps
between them. Statements about sections and stalks can then be made without referring to the
underlying presheaf of abelian groups.

## Main definitions

* `SheafOfModules.openSectionsFunctor R U`: the sections over `U`, as a functor to `R(U)`-modules.
* `SheafOfModules.stalkFunctor R x`: the stalk at `x`, as a functor to `R_x`-modules.
* `SheafOfModules.germ`, `SheafOfModules.res`: the germ and restriction maps, semilinear along those
  of `R`.

## Main results

* `SheafOfModules.exists_germ_eq`: every element of a stalk is a germ, on arbitrarily small
  neighbourhoods (`SheafOfModules.exists_le_germ_eq`).
* `SheafOfModules.preservesHomology_stalkFunctor`: taking stalks is exact. It also preserves all
  colimits (`SheafOfModules.preservesColimitsOfSize_stalkFunctor`).
* `SheafOfModules.stalkFunctor_map_germ`, `SheafOfModules.openSectionsFunctor_map_res`: they are
  natural in the module.
* `SheafOfModules.section_ext`: sections with the same germs are equal. In particular a section all
  of whose germs are zero is zero (`SheafOfModules.eq_zero_of_forall_germ_eq_zero`).
* `SheafOfModules.exists_res_eq_zero_of_germ_eq_zero`: a section with zero germ at a point vanishes
  near the point.
* `SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj`: a sheaf of modules is zero exactly
  when all its stalks are.
-/

public section

universe v w u

open CategoryTheory Limits TopologicalSpace Opposite

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})

/-- The sections over an open `U`, as a functor from `R`-modules to modules over the commutative
ring `R(U)`. -/
@[expose] noncomputable def openSectionsFunctor (U : Opens X) :
    SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R) ⥤
      ModuleCat.{u} (R.obj.obj (op U)) :=
  SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf R) (op U)

/-- The stalk at a point `x`, as a functor from `R`-modules to modules over the commutative ring
`R_x`. -/
@[expose] noncomputable def stalkFunctor (x : X) :
    SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R) ⥤
      ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x) where
  obj M := ModuleCat.of (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)
    ↑(TopCat.Presheaf.stalk M.val.presheaf x)
  map φ := ModuleCat.ofHom (PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val)
  map_id _ := ModuleCat.hom_ext (PresheafOfModules.stalkMapCommRing_id (S := R.obj) x)
  map_comp φ ψ :=
    ModuleCat.hom_ext (PresheafOfModules.stalkMapCommRing_comp (S := R.obj) x φ.val ψ.val)

/-- Taking sections over an open is additive. -/
instance additive_openSectionsFunctor (U : Opens X) : (openSectionsFunctor R U).Additive where

/-- Taking sections over an open is left exact. -/
instance preservesFiniteLimits_openSectionsFunctor (U : Opens X) :
    PreservesFiniteLimits (openSectionsFunctor R U) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _

variable {R}
variable (F G : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
  {U V : Opens X} {x : X}

/-- On sections over `U`, `SheafOfModules.openSectionsFunctor` is given by the components of a
morphism of sheaves of modules. -/
theorem openSectionsFunctor_map_apply
    {F G : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (φ : F ⟶ G)
    (s : (openSectionsFunctor R U).obj F) :
    (openSectionsFunctor R U).map φ s = φ.val.app (op U) s := (rfl)

/-- On stalks at `x`, `SheafOfModules.stalkFunctor` is given by the `R_x`-linear stalk map
`PresheafOfModules.stalkMapCommRing` of a morphism of sheaves of modules. -/
theorem stalkFunctor_map_apply
    {F G : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (φ : F ⟶ G)
    (t : (stalkFunctor R x).obj F) :
    (stalkFunctor R x).map φ t = PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val t := (rfl)

/-- The germ at `x` of a section of an `R`-module over an open neighbourhood `U` of `x`, as a map
into `SheafOfModules.stalkFunctor R x` that is semilinear along `R(U) → R_x`. -/
noncomputable def germ (hx : x ∈ U) :
    (openSectionsFunctor R U).obj F
      →ₛₗ[(TopCat.Presheaf.germ (C := CommRingCat.{u}) R.obj U x hx).hom]
        (stalkFunctor R x).obj F :=
  PresheafOfModules.germSemilinear (S := R.obj) (N := F.val) x U hx

/-- The restriction of the sections of an `R`-module from an open `V` to a smaller open `U`, as a
map that is semilinear along `R(V) → R(U)`. -/
noncomputable def res (h : U ≤ V) :
    (openSectionsFunctor R V).obj F →ₛₗ[(R.obj.map (homOfLE h).op).hom]
      (openSectionsFunctor R U).obj F :=
  F.val.restrictₛₗ (homOfLE h).op

/-- The germ of a section is its germ in the underlying presheaf of abelian groups. -/
theorem germ_apply (hx : x ∈ U) (s : (openSectionsFunctor R U).obj F) :
    F.germ hx s = TopCat.Presheaf.germ F.val.presheaf U x hx s :=
  PresheafOfModules.germSemilinear_apply (S := R.obj) (N := F.val) x U hx s

/-- The restriction of a section is its restriction in the underlying presheaf of abelian
groups. -/
theorem res_apply (h : U ≤ V) (s : (openSectionsFunctor R V).obj F) :
    F.res h s = F.val.presheaf.map (homOfLE h).op s := (rfl)

variable {F} in
/-- Every element of the stalk at `x` is the germ of a section over a neighbourhood of `x`. -/
theorem exists_germ_eq (t : (stalkFunctor R x).obj F) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : (openSectionsFunctor R U).obj F), F.germ hx s = t := by
  simp only [germ_apply]
  exact TopCat.Presheaf.exists_germ_eq F.val.presheaf t

variable {F} in
/-- Every element of the stalk at `x` is the germ of a section over a neighbourhood of `x` contained
in a given one. -/
protected theorem exists_le_germ_eq (t : (stalkFunctor R x).obj F) (hV : x ∈ V) :
    ∃ U ≤ V, ∃ (hx : x ∈ U) (s : (openSectionsFunctor R U).obj F), F.germ hx s = t := by
  simp only [germ_apply]
  exact TopCat.Presheaf.exists_le_germ_eq F.val.presheaf t hV

/-- Morphisms of `R`-modules commute with taking germs. -/
@[simp]
theorem stalkFunctor_map_germ {F G : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
    (φ : F ⟶ G) (hx : x ∈ U) (s : (openSectionsFunctor R U).obj F) :
    (stalkFunctor R x).map φ (F.germ hx s) = G.germ hx ((openSectionsFunctor R U).map φ s) := by
  rw [germ_apply, germ_apply]
  exact (stalkFunctor_map_apply φ _).trans
    (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x φ.val U hx s)

variable (R) in
/-- Taking stalks at a point is additive. -/
instance additive_stalkFunctor (x : X) : (stalkFunctor R x).Additive where
  map_add {F G φ ψ} := ConcreteCategory.hom_ext _ _ fun t ↦ by
    have hadd {A : Type u} [CommRing A] {M N : ModuleCat.{u} A} (f g : M ⟶ N) (m : M) :
        (f + g) m = f m + g m := LinearMap.congr_fun (ModuleCat.hom_add f g) m
    obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq t
    simp only [hadd, stalkFunctor_map_germ, Functor.map_add, map_add]

variable (R) in
/-- Taking stalks at a point is exact. -/
instance preservesHomology_stalkFunctor (x : X) : (stalkFunctor R x).PreservesHomology :=
  CategoryTheory.Functor.preservesHomology_of_map_exact _ fun _ hS ↦
    (ShortComplex.moduleCat_exact_iff _).mpr fun t ht ↦
      have ⟨s, hs⟩ := (exact_stalkMapCommRing_of_exact hS x t).mp
        ((stalkFunctor_map_apply _ t).symm.trans ht)
      ⟨s, (stalkFunctor_map_apply _ s).trans hs⟩

variable (R) in
/-- Taking stalks at a point is left exact. -/
instance preservesFiniteLimits_stalkFunctor (x : X) : PreservesFiniteLimits (stalkFunctor R x) :=
  CategoryTheory.Functor.preservesFiniteLimits_of_preservesHomology _

variable (R) in
/-- Taking stalks at a point preserves all colimits: morphisms `M_x ⟶ T` correspond to morphisms
from `M` to the skyscraper sheaf at `x` with value `T`. -/
instance preservesColimitsOfSize_stalkFunctor (x : X) :
    PreservesColimitsOfSize.{v, w} (stalkFunctor R x) :=
  (Adjunction.adjunctionOfEquivRight (F := stalkFunctor R x)
    (G_obj := fun T ↦ TauCeti.SheafOfModules.skyscraper R x T)
    (fun M T ↦ ModuleCat.homEquiv.trans (TauCeti.SheafOfModules.skyscraperHomEquiv x T M))
    -- by definition, the linear map of `(stalkFunctor R x).map f ≫ g` is that of `g` after the
    -- stalk map of `f`
    fun _ _ T f g ↦ TauCeti.SheafOfModules.skyscraperHomEquiv_naturality_left x T _ f
      g.hom).leftAdjoint_preservesColimits

/-! By definition, `SheafOfModules.res` is Mathlib's restriction map `PresheafOfModules.restrictₛₗ`
and `SheafOfModules.openSectionsFunctor` is given by the components of a morphism. So the next
lemmas are Mathlib's functoriality and naturality of the restriction maps of a presheaf of
modules. -/

/-- Restricting to the same open is the identity. -/
@[simp]
theorem res_self (h : U ≤ U) (s : (openSectionsFunctor R U).obj F) : F.res h s = s :=
  F.val.map_id_apply (op U) s

/-- Restricting twice is restricting once. -/
@[simp]
theorem res_res {W : Opens X} (h : U ≤ V) (h' : V ≤ W) (s : (openSectionsFunctor R W).obj F) :
    F.res h (F.res h' s) = F.res (h.trans h') s :=
  (F.val.map_comp_apply (homOfLE h').op (homOfLE h).op s).symm

/-- Restriction between two equal opens is bijective. -/
theorem res_bijective (h : U ≤ V) (h' : V ≤ U) : Function.Bijective (F.res h) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨F.res h', fun s ↦ by rw [res_res, res_self], fun s ↦ by rw [res_res, res_self]⟩

/-- Morphisms of `R`-modules commute with restriction. -/
@[simp]
theorem openSectionsFunctor_map_res
    {F G : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (φ : F ⟶ G) (h : U ≤ V)
    (s : (openSectionsFunctor R V).obj F) :
    (openSectionsFunctor R U).map φ (F.res h s) = G.res h ((openSectionsFunctor R V).map φ s) :=
  PresheafOfModules.naturality_apply φ.val (homOfLE h).op s

/-- The germ of the restriction of a section is the germ of the section. -/
@[simp]
theorem germ_res (h : U ≤ V) (hx : x ∈ U) (s : (openSectionsFunctor R V).obj F) :
    F.germ hx (F.res h s) = F.germ (h hx) s := by
  rw [germ_apply, germ_apply]
  exact TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE h) x hx s

variable {F G} in
/-- An element of `F_x` and one of `G_x` are germs of sections over a common neighbourhood
of `x`. -/
theorem exists_germ_eq_and_germ_eq (t : (stalkFunctor R x).obj F) (t' : (stalkFunctor R x).obj G) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : (openSectionsFunctor R U).obj F)
      (s' : (openSectionsFunctor R U).obj G), F.germ hx s = t ∧ G.germ hx s' = t' := by
  obtain ⟨V, hV, s, rfl⟩ := exists_germ_eq t
  obtain ⟨U, hUV, hx, s', rfl⟩ := SheafOfModules.exists_le_germ_eq t' hV
  exact ⟨U, hx, F.res hUV s, s', F.germ_res hUV hx s, rfl⟩

variable {F} in
/-- An element of `R_x` and one of `F_x` are germs of sections over a common neighbourhood
of `x`. -/
theorem exists_ring_germ_eq_and_germ_eq
    (r : TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x) (t : (stalkFunctor R x).obj F) :
    ∃ (U : Opens X) (hx : x ∈ U) (a : R.obj.obj (op U)) (s : (openSectionsFunctor R U).obj F),
      TopCat.Presheaf.germ (C := CommRingCat.{u}) R.obj U x hx a = r ∧ F.germ hx s = t := by
  obtain ⟨V, hV, s, rfl⟩ := exists_germ_eq t
  obtain ⟨U, hUV, hx, a, rfl⟩ :=
    TopCat.Presheaf.exists_le_germ_eq (C := CommRingCat.{u}) R.obj r hV
  exact ⟨U, hx, a, F.res hUV s, rfl, F.germ_res hUV hx s⟩

variable {F} in
/-- A section of an `R`-module whose germ at `x` is zero vanishes on a neighbourhood of `x`. -/
theorem exists_res_eq_zero_of_germ_eq_zero {hx : x ∈ U} {s : (openSectionsFunctor R U).obj F}
    (hs : F.germ hx s = 0) : ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧ F.res h s = 0 := by
  obtain ⟨W, i, hW, h⟩ :=
    (TopCat.Presheaf.germ_eq_zero_iff (F := F.val.presheaf) s hx).mp
      ((F.germ_apply hx s).symm.trans hs)
  exact ⟨W, i.le, hW, (F.res_apply i.le s).trans h⟩

variable {F} in
/-- Two sections of an `R`-module over `U` are equal if they have the same germ at every point of
`U`. -/
theorem section_ext {s t : (openSectionsFunctor R U).obj F}
    (h : ∀ x, ∀ hx : x ∈ U, F.germ hx s = F.germ hx t) : s = t :=
  TopCat.Presheaf.section_ext (F := (SheafOfModules.toSheaf _).obj F) U s t fun x hx ↦
    (F.germ_apply hx s).symm.trans ((h x hx).trans (F.germ_apply hx t))

variable {F} in
/-- A section of an `R`-module is zero if all its germs are zero. -/
theorem eq_zero_of_forall_germ_eq_zero (s : (openSectionsFunctor R U).obj F)
    (hs : ∀ x, ∀ hx : x ∈ U, F.germ hx s = 0) : s = 0 :=
  section_ext fun x hx ↦ (hs x hx).trans (map_zero _).symm

/-- **A sheaf of modules is zero if and only if all its stalks are zero.** -/
theorem isZero_iff_forall_isZero_stalkFunctor_obj :
    IsZero F ↔ ∀ x, IsZero ((stalkFunctor R x).obj F) := by
  refine ⟨fun h x ↦ (stalkFunctor R x).map_isZero h, fun h ↦ (IsZero.iff_id_eq_zero _).mpr ?_⟩
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  -- on sections, `𝟙 F` and `0 : F ⟶ F` are by definition the identity and the zero map
  exact F.eq_zero_of_forall_germ_eq_zero (U := U.unop) s fun x _ ↦
    have := ModuleCat.subsingleton_of_isZero (h x)
    Subsingleton.elim _ _

end SheafOfModules
