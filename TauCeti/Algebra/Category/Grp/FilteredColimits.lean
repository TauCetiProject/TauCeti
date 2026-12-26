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
# Recognising colimits of groups

A cocone on a diagram of commutative groups is colimiting as soon as its legs
are jointly surjective and any two elements with the same image in the apex already have a common
image somewhere deeper in the diagram. For filtered diagrams of possibly noncommutative groups it
is enough to compare two elements of the same stage.

The forgetful functor from abelian groups in any universe to types preserves filtered colimits
indexed by categories in `Type`, for instance sequential colimits.

## Main declarations

* `TauCeti.AddCommGrpCat.isColimitOfJointlySurjective`: the criterion for additive groups.
* `TauCeti.CommGrpCat.isColimitOfJointlySurjective`: the multiplicative criterion, transported
  through `commGroupAddCommGroupEquivalence`.
* `CategoryTheory.Limits.Cocone.isColimitGrpCatOfJointlySurjective`: the criterion for filtered
  diagrams of groups.
* `CategoryTheory.Limits.Cocone.isColimitMapCoconeGrpCatOfJointlySurjective`: the same criterion
  for the image of a cocone under a functor to groups whose values are identified with concrete
  groups.
* `TauCeti.AddCommGrpCat.preservesFilteredColimitsOfSize_zero_forget`: the forgetful functor from
  abelian groups to types preserves filtered colimits indexed by categories in `Type`.

## Implementation notes

For additive groups we use `CategoryTheory.Limits.Types.FilteredColimit.isColimitOf` to construct
the underlying universal map, then prove it is additive. The equality condition applied to zero
elements supplies a common target for any two stages, so no filteredness assumption is needed.
There are no universe bounds on the index category relative to the groups. In particular, this
criterion applies to filtered diagrams without requiring a chosen colimit in the category of groups.
For noncommutative groups we assume that the diagram is filtered, construct the underlying
universal map with `CategoryTheory.Limits.Types.FilteredColimit.isColimitOf'`, and prove it is
multiplicative at a common later stage. There are again no universe bounds.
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

namespace CategoryTheory.Limits.Cocone

universe u v w

/-- A cocone on a filtered diagram of groups is colimiting as soon as its legs are jointly
surjective and any two elements of a stage with the same image in the apex already have the same
image at a later stage. -/
noncomputable def isColimitGrpCatOfJointlySurjective {J : Type v} [Category.{w} J]
    [IsFilteredOrEmpty J] {F : J ⥤ GrpCat.{u}} (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ (j : J) (y : F.obj j), c.ι.app j y = x)
    (hinj : ∀ (i : J) (x y : F.obj i), c.ι.app i x = c.ι.app i y →
      ∃ (j : J) (f : i ⟶ j), F.map f x = F.map f y) :
    IsColimit c := by
  let Φ := CategoryTheory.forget GrpCat.{u}
  let hc : IsColimit (Φ.mapCocone c) := Types.FilteredColimit.isColimitOf' _ _
    (fun x ↦ by obtain ⟨j, y, hy⟩ := hsurj x; exact ⟨j, y, hy.symm⟩) hinj
  have hfac (s : Cocone F) (j : J) (y : F.obj j) :
      hc.desc (Φ.mapCocone s) (c.ι.app j y) = s.ι.app j y :=
    ConcreteCategory.congr_hom (hc.fac (Φ.mapCocone s) j) y
  refine IsColimit.ofFaithful Φ hc
    (fun s ↦ GrpCat.ofHom (MonoidHom.mk' (hc.desc (Φ.mapCocone s)) fun x y ↦ ?_))
    fun s ↦ rfl
  obtain ⟨i, xi, rfl⟩ := hsurj x
  obtain ⟨j, yj, rfl⟩ := hsurj y
  rw [← c.w (IsFiltered.leftToMax i j), ← c.w (IsFiltered.rightToMax i j)]
  simp only [GrpCat.comp_apply]
  rw [← map_mul, hfac, map_mul, hfac, hfac]

/-- The image of a cocone under a functor `G` to groups is colimiting when the values of `G` are
identified with groups `H X` and its maps with functions `φ f`, and the legs `φ (c.ι.app j)` are
jointly surjective and detect equality at a later stage of the filtered diagram. -/
noncomputable def isColimitMapCoconeGrpCatOfJointlySurjective {J : Type v} [Category.{w} J]
    [IsFilteredOrEmpty J] {C : Type*} [Category* C] {F : J ⥤ C} (c : Cocone F)
    (G : C ⥤ GrpCat.{u}) {H : C → Type u} [∀ X, Group (H X)]
    (e : ∀ X, G.obj X ≅ GrpCat.of (H X)) (φ : ∀ {X Y : C}, (X ⟶ Y) → H X → H Y)
    (he : ∀ {X Y : C} (f : X ⟶ Y) (x : G.obj X), (e Y).hom (G.map f x) = φ f ((e X).hom x))
    (hsurj : ∀ x : H c.pt, ∃ (j : J) (y : H (F.obj j)), φ (c.ι.app j) y = x)
    (hinj : ∀ (i : J) (x y : H (F.obj i)), φ (c.ι.app i) x = φ (c.ι.app i) y →
      ∃ (j : J) (f : i ⟶ j), φ (F.map f) x = φ (F.map f) y) :
    IsColimit (G.mapCocone c) := by
  refine (G.mapCocone c).isColimitGrpCatOfJointlySurjective (fun x ↦ ?_) fun i x y h ↦ ?_
  · obtain ⟨i, y, hy⟩ := hsurj ((e c.pt).hom x)
    refine ⟨i, (e (F.obj i)).inv y, (e c.pt).groupIsoToMulEquiv.injective ?_⟩
    exact (he _ _).trans ((congrArg _ (Iso.inv_hom_id_apply _ _)).trans hy)
  · obtain ⟨j, f, hf⟩ := hinj i ((e (F.obj i)).hom x) ((e (F.obj i)).hom y)
      ((he _ _).symm.trans ((congrArg (e c.pt).hom h).trans (he _ _)))
    refine ⟨j, f, (e (F.obj j)).groupIsoToMulEquiv.injective ?_⟩
    exact (he _ _).trans (hf.trans (he _ _).symm)

end CategoryTheory.Limits.Cocone
