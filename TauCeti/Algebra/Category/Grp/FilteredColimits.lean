/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Recognising colimits of commutative groups

A cocone on a diagram of commutative groups is colimiting as soon as its legs
are jointly surjective and any two elements with the same image in the apex already have a common
image somewhere deeper in the diagram. The forgetful functor from abelian groups to types preserves
filtered colimits, whatever the universes of the groups and of the index category, so over a
filtered diagram this criterion is also necessary.

## Main declarations

* `TauCeti.AddCommGrpCat.isColimitOfJointlySurjective`: the criterion for additive groups.
* `TauCeti.AddCommGrpCat.isColimitOfJointlySurjectiveOfMapEqZero`: over a filtered diagram it is
  enough that every element vanishing in the apex vanishes deeper in the diagram.
* `TauCeti.AddCommGrpCat.nonempty_isColimit_iff`: over a filtered diagram, the cocone is colimiting
  if and only if its legs are jointly surjective and every element vanishing in the apex vanishes
  deeper in the diagram.
* `TauCeti.CommGrpCat.isColimitOfJointlySurjective`: the multiplicative criterion, transported
  through `commGroupAddCommGroupEquivalence`.
* `TauCeti.AddCommGrpCat.preservesFilteredColimitsOfSize_forget`: the forgetful functor from
  abelian groups to types preserves filtered colimits, for index categories in any universe.

## Implementation notes

We use `CategoryTheory.Limits.Types.FilteredColimit.isColimitOf` to construct the underlying
universal map, then prove it is additive. The equality condition applied to zero elements supplies
a common target for any two stages, so no filteredness assumption is needed. There are no universe
bounds on the index category relative to the groups. In particular, this criterion applies to
filtered diagrams without requiring a chosen colimit in the category of groups.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AddCommGrpCat

/-- The forgetful functor from abelian groups to types preserves filtered colimits, whatever the
universes of the groups and of the index category: this is known for groups in a universe containing
the index category, and lifting abelian groups to a larger universe preserves all colimits. -/
instance preservesFilteredColimitsOfSize_forget :
    PreservesFilteredColimitsOfSize.{w, u} (forget _root_.AddCommGrpCat.{v}) where
  preserves_filtered_colimits J _ _ := by
    have : PreservesFilteredColimitsOfSize.{w, u} (forget _root_.AddCommGrpCat.{max u v w}) :=
      preservesFilteredColimitsOfSize_shrink.{u, max u v w, w, max u v w} _
    have : PreservesColimitsOfShape J
        (forget _root_.AddCommGrpCat.{v} ⋙ CategoryTheory.uliftFunctor.{max u w}) :=
      -- by definition, both composites send a group `A` to the set `ULift A`
      preservesColimitsOfShape_of_natIso
        (F := _root_.AddCommGrpCat.uliftFunctor.{max u w, v} ⋙ forget _) (Iso.refl _)
    exact preservesColimitsOfShape_of_reflects_of_preserves _ CategoryTheory.uliftFunctor.{max u w}

variable {J : Type u} [Category.{w} J]
  {F : J ⥤ _root_.AddCommGrpCat.{v}}

/-- A cocone on a diagram of additive commutative groups is colimiting as soon as its
legs are jointly surjective and any two elements with the same image in the apex have a common
image somewhere deeper in the diagram. -/
noncomputable def isColimitOfJointlySurjective (t : Cocone F)
    (hsurj : ∀ x : t.pt, ∃ (j : J) (y : F.obj j), (t.ι.app j).hom y = x)
    (hinj : ∀ (i j : J) (xi : F.obj i) (xj : F.obj j),
      (t.ι.app i).hom xi = (t.ι.app j).hom xj →
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), (F.map f).hom xi = (F.map g).hom xj) :
    IsColimit t := by
  let Φ := forget _root_.AddCommGrpCat.{v}
  let hc : IsColimit (Φ.mapCocone t) := Types.FilteredColimit.isColimitOf _ _
    (fun x => by obtain ⟨j, y, hy⟩ := hsurj x; exact ⟨j, y, hy.symm⟩) hinj
  have hfac (s : Cocone F) (j : J) (y : F.obj j) :
      hc.desc (Φ.mapCocone s) ((t.ι.app j).hom y) = (s.ι.app j).hom y :=
    ConcreteCategory.congr_hom (hc.fac (Φ.mapCocone s) j) y
  exact
    { desc s := _root_.AddCommGrpCat.ofHom
        { toFun := hc.desc (Φ.mapCocone s)
          map_zero' := by
            obtain ⟨j, _, _⟩ := hsurj 0
            simpa using hfac s j 0
          map_add' x y := by
            obtain ⟨i, xi, rfl⟩ := hsurj x
            obtain ⟨j, xj, rfl⟩ := hsurj y
            -- Applying the equality condition to zero gives a common stage, without filteredness.
            obtain ⟨k, f, g, _⟩ := hinj i j 0 0 (by simp)
            have hf := ConcreteCategory.congr_hom (t.w f) xi
            have hg := ConcreteCategory.congr_hom (t.w g) xj
            simp only [_root_.AddCommGrpCat.comp_apply] at hf hg
            rw [← hf, ← hg, ← map_add, hfac, map_add, hfac, hfac] }
      fac s j := by
        ext y
        exact hfac s j y
      uniq s m hm := by
        ext x
        obtain ⟨j, y, rfl⟩ := hsurj x
        exact (ConcreteCategory.congr_hom (hm j) y).trans (hfac s j y).symm }

/-- A cocone on a filtered diagram of additive commutative groups is colimiting as soon as its legs
are jointly surjective and every element that vanishes in the apex already vanishes somewhere deeper
in the diagram. -/
noncomputable def isColimitOfJointlySurjectiveOfMapEqZero [IsFilteredOrEmpty J] (t : Cocone F)
    (hsurj : ∀ x : t.pt, ∃ (j : J) (y : F.obj j), (t.ι.app j).hom y = x)
    (hzero : ∀ (j : J) (x : F.obj j), (t.ι.app j).hom x = 0 →
      ∃ (k : J) (f : j ⟶ k), (F.map f).hom x = 0) :
    IsColimit t :=
  isColimitOfJointlySurjective t hsurj fun i j x y h ↦ by
    have hw {i j : J} (f : i ⟶ j) (x : F.obj i) :
        (t.ι.app j).hom ((F.map f).hom x) = (t.ι.app i).hom x := by
      rw [← ConcreteCategory.comp_apply, t.w]
    -- pass to a common stage, and there apply the hypothesis to the difference
    obtain ⟨k, f, h'⟩ := hzero (IsFiltered.max i j) ((F.map (IsFiltered.leftToMax i j)).hom x -
      (F.map (IsFiltered.rightToMax i j)).hom y) (by rw [map_sub, hw, hw, h, sub_self])
    refine ⟨k, IsFiltered.leftToMax i j ≫ f, IsFiltered.rightToMax i j ≫ f, ?_⟩
    simpa [sub_eq_zero] using h'

/-- A cocone on a filtered diagram of additive commutative groups is colimiting if and only if its
legs are jointly surjective and every element that vanishes in the apex already vanishes somewhere
deeper in the diagram. -/
theorem nonempty_isColimit_iff [IsFiltered J] (t : Cocone F) :
    Nonempty (IsColimit t) ↔
      (∀ x : t.pt, ∃ (j : J) (y : F.obj j), (t.ι.app j).hom y = x) ∧
      ∀ (j : J) (x : F.obj j), (t.ι.app j).hom x = 0 →
        ∃ (k : J) (f : j ⟶ k), (F.map f).hom x = 0 := by
  refine ⟨fun ⟨ht⟩ ↦ ?_, fun h ↦ ⟨isColimitOfJointlySurjectiveOfMapEqZero t h.1 h.2⟩⟩
  -- the legs and transition maps of the image in types are the same maps, by definition of `forget`
  have h := isColimitOfPreserves (forget _root_.AddCommGrpCat.{v}) ht
  refine ⟨Types.jointly_surjective_of_isColimit h, fun j x hx ↦ ?_⟩
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' h x (0 : F.obj j)).1
    (hx.trans (map_zero (t.ι.app j).hom).symm)
  exact ⟨k, f, hf.trans (map_zero (F.map f).hom)⟩

end AddCommGrpCat

namespace CommGrpCat

/-- Jointly surjective cocone legs with eventual equality exhibit a colimit of commutative
groups. -/
noncomputable def isColimitOfJointlySurjective {J : Type u} [Category.{w} J]
    {F : J ⥤ _root_.CommGrpCat.{v}} (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ (j : J) (y : F.obj j), c.ι.app j y = x)
    (hinj : ∀ (i j : J) (xi : F.obj i) (xj : F.obj j),
      c.ι.app i xi = c.ι.app j xj →
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), F.map f xi = F.map g xj) :
    IsColimit c := by
  have eval {A B : _root_.CommGrpCat.{v}} (k : A ⟶ B) (a : Additive A) :
      (commGroupAddCommGroupEquivalence.functor.map k).hom a = Additive.ofMul (k.hom a.toMul) := by
    -- The equivalence uses `Additive` on carriers and `toAdditive` on maps.
    -- State this at the concrete carrier before rewriting the bundled homomorphism.
    change (AddCommGrpCat.ofHom k.hom.toAdditive).hom a = _
    rw [AddCommGrpCat.hom_ofHom]
    exact congrFun (MonoidHom.coe_toAdditive k.hom) a
  apply isColimitOfReflects commGroupAddCommGroupEquivalence.functor
  apply AddCommGrpCat.isColimitOfJointlySurjective
  · intro x
    obtain ⟨j, y, hy⟩ := hsurj (Additive.toMul x)
    refine ⟨j, Additive.ofMul y, ?_⟩
    rw [Functor.mapCocone_ι_app]
    exact (eval (c.ι.app j) (Additive.ofMul y)).trans <|
      (congrArg Additive.ofMul hy).trans (ofMul_toMul x)
  · intro i j xi xj hx
    rw [Functor.mapCocone_ι_app, Functor.mapCocone_ι_app] at hx
    have hx' := (eval (c.ι.app i) xi).symm.trans (hx.trans (eval (c.ι.app j) xj))
    obtain ⟨k, f, g, h⟩ := hinj i j (Additive.toMul xi) (Additive.toMul xj)
      (by simpa only [toMul_ofMul] using congrArg Additive.toMul hx')
    refine ⟨k, f, g, ?_⟩
    rw [Functor.comp_map, Functor.comp_map]
    exact (eval (F.map f) xi).trans ((congrArg Additive.ofMul h).trans (eval (F.map g) xj).symm)

end CommGrpCat

end TauCeti
