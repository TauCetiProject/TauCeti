/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Solid.Discrete

import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import TauCeti.Condensed.Presentable

/-!
# Solidification

For a ring `R`, Mathlib's predicate `CondensedMod.IsSolid R` singles out the condensed `R`-modules
that are local with respect to the solidification maps `R[S] ⟶ R[S]^solid`, for `S` ranging over
profinite sets (`CondensedMod.isSolid_eq_isLocal`). The docstring of `CondensedMod.IsSolid` in
Mathlib warns that this is not the correct definition of solid `R`-modules for a general ring `R`:
the correct one is obtained from the predicate over finite type `ℤ`-algebras (in particular
over `ℤ[X]`) by requiring, for every ring homomorphism `ℤ[X] → R`, that the underlying
`ℤ[X]`-module be solid. So the results below are about the predicate `CondensedMod.IsSolid R`
for every ring `R`; they are statements about solid modules in the sense of Clausen and Scholze
only for the rings `R` for which that predicate is the solidity condition (Mathlib uses it for
finite type `ℤ`-algebras, such as `ℤ`); for a general ring `R` they do not concern solid
`R`-modules.
Condensed modules form a locally presentable category
(`CondensedMod.isLocallyPresentable`), so every `R[S]` and every `R[S]^solid` is
`κ`-presentable for a single regular cardinal `κ`, and Mathlib's orthogonal reflection
(`CategoryTheory.MorphismProperty.isRightAdjoint_ι_isLocal`) shows that the inclusion of the
full subcategory cut out by `CondensedMod.IsSolid R` has a left adjoint. This file records that
left adjoint and its basic properties:

* `CondensedMod.isRightAdjoint_ι_isSolid`: for every ring `R`, the inclusion into condensed
  `R`-modules of the full subcategory on the objects satisfying `CondensedMod.IsSolid R` is a
  right adjoint. For `R = ℤ` this is the statement that `TauCeti.SolidAb` is a reflective
  subcategory of `CondensedAb`.
* `CondensedMod.solidification`: the left adjoint `L`, with `CondensedMod.solidificationAdjunction`,
  making the inclusion `Reflective`;
* `CondensedMod.solidification.desc`: the extension of a morphism `A ⟶ B` into a solid module
  along the unit `A ⟶ L A`, and `CondensedMod.solidification.hom_ext`: maps out of `L A` into
  solid modules are determined by their restriction along the unit;
* `CondensedMod.isIso_solidificationAdjunction_unit_app_iff`: the unit at `A` is an isomorphism
  exactly when `A` is solid;
* `CondensedMod.profiniteFreeSolidificationIso`: for a profinite set `S`, the solidification of
  the free module `R[S]` is the free solid module `R[S]^solid`, naturally in `S`, compatibly with
  the solidification map `R[S] ⟶ R[S]^solid`
  (`CondensedMod.solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIso_hom_app`);
  in particular the unit at `R[S]` is an isomorphism for finite `S`.

The construction adapts the light-condensed one in `TauCeti.Condensed.Light.Solid.Reflection`
(`TauCeti.isLightSolid_isRightAdjoint`) to condensed modules over an arbitrary ring.

## References

* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture V, Theorem 5.8.
-/

public section

universe u

open CategoryTheory Limits Condensed

namespace CondensedMod

variable (R : Type (u + 1)) [Ring R]

/-- For every ring `R`, the inclusion into condensed `R`-modules of the full subcategory on the
objects satisfying Mathlib's predicate `CondensedMod.IsSolid R` (the objects local with respect
to the solidification maps `R[S] ⟶ R[S]^solid`) has a left adjoint, solidification.

Mathlib's docstring of `CondensedMod.IsSolid` warns that this predicate is not the correct
definition of solid `R`-modules for a general ring `R`. So for a general ring this is a statement
about the predicate, not about solid `R`-modules; for `R = ℤ` (or `ULift ℤ`) it says that solid
abelian groups form a reflective subcategory of condensed abelian groups. -/
instance isRightAdjoint_ι_isSolid :
    (ObjectProperty.ι (C := CondensedMod.{u} R) (IsSolid R)).IsRightAdjoint := by
  let P := ObjectProperty.ofObj (Sum.elim (profiniteFree R).obj (profiniteSolid R).obj :
    Profinite.{u} ⊕ Profinite.{u} → CondensedMod.{u} R)
  have : ObjectProperty.Small.{u + 1} P := by
    have : Small.{u + 1} (Profinite.{u} ⊕ Profinite.{u}) := small_self _
    infer_instance
  obtain ⟨κ, _, hκ⟩ := P.le_isCardinalPresentable
  have : MorphismProperty.IsSmall.{u + 1}
      (MorphismProperty.ofHoms (profiniteSolidification.{u} R).app) :=
    have : Small.{u + 1} Profinite.{u} := small_self _
    MorphismProperty.isSmall_ofHoms _
  rw [isSolid_eq_isLocal]
  refine MorphismProperty.isRightAdjoint_ι_isLocal _ κ ?_
  rintro _ _ _ ⟨S⟩
  exact ⟨hκ _ (.mk (Sum.inl S)), hκ _ (.mk (Sum.inr S))⟩

/-- Solidification: the left adjoint of the inclusion into all condensed modules of the full
subcategory on the objects satisfying `CondensedMod.IsSolid R`. -/
noncomputable def solidification :
    CondensedMod.{u} R ⥤ ObjectProperty.FullSubcategory (IsSolid R) :=
  (ObjectProperty.ι (IsSolid R)).leftAdjoint

/-- Solidification is left adjoint to the inclusion of the objects satisfying
`CondensedMod.IsSolid R`. -/
noncomputable def solidificationAdjunction :
    solidification R ⊣ ObjectProperty.ι (C := CondensedMod.{u} R) (IsSolid R) :=
  Adjunction.ofIsRightAdjoint _

/-- The objects satisfying `CondensedMod.IsSolid R` form a reflective subcategory of condensed
modules, with reflector `CondensedMod.solidification`. -/
noncomputable instance reflectiveιIsSolid :
    Reflective (ObjectProperty.ι (C := CondensedMod.{u} R) (IsSolid R)) where
  L := solidification R
  adj := solidificationAdjunction R

variable {R}

/-- The extension of a morphism `g : A ⟶ B` into a solid condensed module along the unit
`A ⟶ L A` of solidification. -/
noncomputable def solidification.desc {A B : CondensedMod.{u} R} [B.IsSolid] (g : A ⟶ B) :
    ((solidification R).obj A).obj ⟶ B :=
  (((solidificationAdjunction R).homEquiv A ⟨B, ‹_›⟩).symm g).hom

/-- Composing the unit of solidification with `CondensedMod.solidification.desc g` recovers `g`:
the unit `A ⟶ L A` is universal among morphisms from `A` to solid condensed modules. -/
@[reassoc (attr := simp)]
theorem solidification.unit_app_comp_desc {A B : CondensedMod.{u} R} [B.IsSolid] (g : A ⟶ B) :
    dsimp% (solidificationAdjunction R).unit.app A ≫ solidification.desc g = g := by
  have h := ((solidificationAdjunction R).homEquiv A ⟨B, ‹_›⟩).apply_symm_apply g
  rwa [Adjunction.homEquiv_unit, ObjectProperty.ι_map] at h

namespace solidification

/-- Two morphisms from the solidification of `A` to a solid condensed module agree as soon as they
agree after precomposition with the unit `A ⟶ L A`. -/
@[ext]
theorem hom_ext {A B : CondensedMod.{u} R} [B.IsSolid]
    {f g : ((solidification R).obj A).obj ⟶ B}
    (h : dsimp% (solidificationAdjunction R).unit.app A ≫ f =
      (solidificationAdjunction R).unit.app A ≫ g) : f = g := by
  refine congrArg InducedCategory.Hom.hom <|
    ((solidificationAdjunction R).homEquiv A ⟨B, ‹_›⟩).injective
      (a₁ := ObjectProperty.homMk f) (a₂ := ObjectProperty.homMk g) ?_
  rwa [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ObjectProperty.ι_map,
    ObjectProperty.ι_map, ObjectProperty.homMk_hom, ObjectProperty.homMk_hom]

/-- Every morphism out of the solidification of `A` into a solid condensed module is the
extension of its restriction along the unit `A ⟶ L A`. -/
@[simp]
theorem desc_unit_app_comp {A B : CondensedMod.{u} R} [B.IsSolid]
    (f : ((solidification R).obj A).obj ⟶ B) :
    desc (dsimp% (solidificationAdjunction R).unit.app A ≫ f) = f :=
  hom_ext (by simp)

/-- Extension along the unit of solidification is compatible with postcomposition by a morphism
of solid condensed modules. -/
@[reassoc (attr := simp)]
theorem desc_comp {A B C : CondensedMod.{u} R} [B.IsSolid] [C.IsSolid] (g : A ⟶ B)
    (h : B ⟶ C) : desc g ≫ h = desc (g ≫ h) :=
  hom_ext (by simp)

end solidification

/-- The unit `A ⟶ L A` of solidification is an isomorphism exactly when `A` is solid. -/
theorem isIso_solidificationAdjunction_unit_app_iff (A : CondensedMod.{u} R) :
    IsIso ((solidificationAdjunction R).unit.app A) ↔ A.IsSolid := by
  rw [(solidificationAdjunction R).isIso_unit_app_iff_mem_essImage, ObjectProperty.essImage_ι,
    ObjectProperty.isoClosure_eq_self]

/-- The components of `CondensedMod.profiniteFreeSolidificationIso`. -/
private noncomputable def profiniteFreeSolidificationIsoApp (S : Profinite.{u}) :
    ((solidification R).obj ((profiniteFree R).obj S)).obj ≅ (profiniteSolid R).obj S where
  hom := solidification.desc ((profiniteSolidification R).app S)
  inv := IsSolid.desc ((solidificationAdjunction R).unit.app ((profiniteFree R).obj S))
  hom_inv_id := solidification.hom_ext (by simp)
  inv_hom_id := IsSolid.hom_ext (by simp)

private theorem solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIsoApp_hom
    (S : Profinite.{u}) :
    dsimp% (solidificationAdjunction R).unit.app ((profiniteFree R).obj S) ≫
      (profiniteFreeSolidificationIsoApp S).hom = (profiniteSolidification R).app S :=
  solidification.unit_app_comp_desc _

variable (R)

/-- For a profinite set `S`, the solidification of the free condensed module `R[S]` is the free
solid module `R[S]^solid`. Its forward map composed with the unit of solidification is the
solidification map `R[S] ⟶ R[S]^solid`
(`CondensedMod.solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIso_hom_app`). -/
noncomputable def profiniteFreeSolidificationIso :
    profiniteFree R ⋙ solidification R ⋙ ObjectProperty.ι (IsSolid R) ≅ profiniteSolid R :=
  NatIso.ofComponents profiniteFreeSolidificationIsoApp fun f ↦ solidification.hom_ext (by
    dsimp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.ι_obj]
    rw [(solidificationAdjunction R).unit_naturality_assoc,
      solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIsoApp_hom,
      reassoc_of% solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIsoApp_hom]
    exact (profiniteSolidification R).naturality f)

variable {R}

/-- The unit of solidification at `R[S]`, followed by the comparison
`CondensedMod.profiniteFreeSolidificationIso`, is the solidification map `R[S] ⟶ R[S]^solid`. -/
@[reassoc (attr := simp)]
theorem solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIso_hom_app
    (S : Profinite.{u}) :
    dsimp% (solidificationAdjunction R).unit.app ((profiniteFree R).obj S) ≫
      (profiniteFreeSolidificationIso R).hom.app S = (profiniteSolidification R).app S :=
  solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIsoApp_hom S

/-- The solidification map `R[S] ⟶ R[S]^solid`, followed by the inverse of the comparison
`CondensedMod.profiniteFreeSolidificationIso`, is the unit of solidification at `R[S]`. -/
@[reassoc (attr := simp)]
theorem profiniteSolidification_app_comp_profiniteFreeSolidificationIso_inv_app
    (S : Profinite.{u}) :
    dsimp% (profiniteSolidification R).app S ≫ (profiniteFreeSolidificationIso R).inv.app S =
      (solidificationAdjunction R).unit.app ((profiniteFree R).obj S) := by
  rw [← solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIso_hom_app,
    Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- For a finite profinite set `S`, the unit `R[S] ⟶ L R[S]` of solidification is an
isomorphism. -/
instance isIso_solidificationAdjunction_unit_app_profiniteFree (S : Profinite.{u}) [Finite S] :
    IsIso ((solidificationAdjunction R).unit.app ((profiniteFree R).obj S)) :=
  IsIso.of_isIso_fac_right
    (solidificationAdjunction_unit_app_comp_profiniteFreeSolidificationIso_hom_app S)

end CondensedMod
