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

/-!
# Recognising colimits of commutative groups

A cocone on a diagram of commutative groups is colimiting as soon as its legs
are jointly surjective and any two elements with the same image in the apex already have a common
image somewhere deeper in the diagram. The forgetful functor from abelian groups in any universe to
types preserves filtered colimits indexed by categories in `Type`, for instance sequential colimits.

## Main declarations

* `TauCeti.AddCommGrpCat.isColimitOfJointlySurjective`: the criterion for additive groups.
* `TauCeti.AddCommGrpCat.isColimitOfJointlySurjectiveOfMapEqZero`: over a filtered diagram it is
  enough that every element vanishing in the apex vanishes deeper in the diagram.
* `TauCeti.CommGrpCat.isColimitOfJointlySurjective`: the multiplicative criterion, transported
  through `commGroupAddCommGroupEquivalence`.
* `TauCeti.AddCommGrpCat.preservesFilteredColimitsOfSize_zero_forget`: the forgetful functor from
  abelian groups to types preserves filtered colimits indexed by categories in `Type`.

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

/-- The forgetful functor from abelian groups in any universe to types preserves filtered colimits
whose index category lives in `Type`, such as colimits of sequences. -/
instance preservesFilteredColimitsOfSize_zero_forget :
    PreservesFilteredColimitsOfSize.{0, 0} (forget _root_.AddCommGrpCat.{u}) :=
  preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} _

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
        (t.ι.app j).hom ((F.map f).hom x) = (t.ι.app i).hom x :=
      ConcreteCategory.congr_hom (t.w f) x
    -- pass to a common stage, and there apply the hypothesis to the difference
    obtain ⟨k, f, h'⟩ := hzero (IsFiltered.max i j) ((F.map (IsFiltered.leftToMax i j)).hom x -
      (F.map (IsFiltered.rightToMax i j)).hom y) (by rw [map_sub, hw, hw, h, sub_self])
    refine ⟨k, IsFiltered.leftToMax i j ≫ f, IsFiltered.rightToMax i j ≫ f, ?_⟩
    simpa [sub_eq_zero] using h'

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
