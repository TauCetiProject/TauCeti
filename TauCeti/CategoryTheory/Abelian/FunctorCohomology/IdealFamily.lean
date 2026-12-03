/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.CategoryTheory.Subfunctor.Basic

/-!
# Families of ideals and closed-locus quotients for functors to rings

For a functor `ι : C ⥤ CommRingCat`, a *family of ideals* (`CategoryTheory.IdealFamily ι`) assigns
an ideal `I.ideal c` of `ι.obj c` to each `c : C` with `(I.ideal a).map (ι.map f).hom = I.ideal b`
for every `f : a ⟶ b`.

## Main definitions and results

* `CategoryTheory.killingMaps ι I`: subfunctor of `coyoneda.obj (Opposite.op c)` of morphisms
  sending `I` to `⊥`, with `mem_killingMaps_iff`, `killingMaps_antitone`, and
  `IdealFamily.mem_killingMaps_iff_ideal_eq_bot`.
* `CategoryTheory.IdealFamily.whiskerLeft` (`whiskerLeft_ideal`), `botLocus` (`mem_botLocus_iff`,
  `botLocus_whiskerLeft`), and `topLocus` (`mem_topLocus_iff`, `topLocus_whiskerLeft`): pull-back
  and closed/open locus subfunctors of `(Functor.const C).obj PUnit`.
* `CategoryTheory.IdealFamily.exists_notMem_eq_top`: if `¬I.ideal c ≤ m`, some `a ∉ m` forces
  `I.ideal d = ⊤` along every morphism `f : c ⟶ d` inverting `a`.
* `CategoryTheory.IdealFamily.zerosKer` (`mem_zerosKer_iff`), `zerosCoeff`, `toZerosCoeff`
  (`toZerosCoeff_app_eq_zero_iff`, `toZerosCoeff_app_surjective`), `bijective_toZerosCoeff`, and
  `subsingleton_zerosCoeff_of_eq_top`: the quotient `I.zerosCoeff G` of `G : C ⥤ AddCommGrpCat`
  by sections killed on the locus `I = ⊥`, bijective where `I.ideal d = ⊥` and subsingleton where
  `I.ideal c = ⊤` when `G` vanishes on zero rings.

## References

* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter VI.
* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC, file
  `src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.IdealFamily`, `New.Variety.killingMaps`,
  `New.Variety.IdealFamily.whisker`, `botLocus`, `topLocus`, `exists_notMem_eq_top`, `zerosCoeff`,
  `toZerosCoeff`, `bijective_toZerosCoeff`).
-/

public section

open CategoryTheory

universe w w' v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A *family of ideals* for `ι : C ⥤ CommRingCat`: an ideal `ideal c` of `ι.obj c` at each
object `c : C` such that `(ideal a).map (ι.map f).hom = ideal b` for every `f : a ⟶ b`. -/
structure IdealFamily (ι : C ⥤ CommRingCat.{w'}) where
  /-- The ideal `ideal c` of the ring `ι.obj c`. -/
  ideal (c : C) : Ideal (ι.obj c)
  /-- For every morphism `f : a ⟶ b`, the image of `ideal a` generates `ideal b`. -/
  map_eq {a b : C} (f : a ⟶ b) : (ideal a).map (ι.map f).hom = ideal b

/-- For an ideal `I` of `ι.obj c`, the subfunctor of `coyoneda.obj (Opposite.op c)` of morphisms
`f : c ⟶ d` whose ring map sends `I` to `⊥`. -/
def killingMaps (ι : C ⥤ CommRingCat.{w'}) {c : C} (I : Ideal (ι.obj c)) :
    Subfunctor (coyoneda.obj (Opposite.op c)) where
  obj d := {f : c ⟶ d | I.map (ι.map f).hom = ⊥}
  map {d d'} g := fun f hf ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hf ⊢
    have hcomp : ((coyoneda.obj (Opposite.op c)).map g) f = f ≫ g := rfl
    rw [hcomp, Functor.map_comp, CommRingCat.hom_comp, ← Ideal.map_map, hf, Ideal.map_bot]

/-- A morphism `f : c ⟶ d` lies in `killingMaps ι I` iff `ι.map f` sends `I` to `⊥`. -/
@[simp]
lemma mem_killingMaps_iff {ι : C ⥤ CommRingCat.{w'}} {c d : C} (I : Ideal (ι.obj c))
    (f : c ⟶ d) : f ∈ (killingMaps ι I).obj d ↔ I.map (ι.map f).hom = ⊥ := by rfl

/-- Larger ideals have smaller subfunctors of killing maps. -/
lemma killingMaps_antitone {ι : C ⥤ CommRingCat.{w'}} {c : C} :
    Antitone (killingMaps ι (c := c)) := fun _ _ h _ _ hf ↦
  le_bot_iff.mp ((Ideal.map_mono h).trans (le_of_eq hf))

namespace IdealFamily

variable {ι : C ⥤ CommRingCat.{w'}} (I : IdealFamily ι)

/-- For a family of ideals `I`, a morphism `f : c ⟶ d` kills `I.ideal c` iff `I.ideal d = ⊥`. -/
lemma mem_killingMaps_iff_ideal_eq_bot {c d : C} (f : c ⟶ d) :
    f ∈ (killingMaps ι (I.ideal c)).obj d ↔ I.ideal d = ⊥ := by
  rw [mem_killingMaps_iff, I.map_eq f]

/-- Pull-back of a family of ideals along a functor `φ : C' ⥤ C`. -/
def whiskerLeft {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) : IdealFamily (φ ⋙ ι) where
  ideal c := I.ideal (φ.obj c)
  map_eq f := I.map_eq (φ.map f)

/-- The ideal of `I.whiskerLeft φ` at `c` is `I.ideal (φ.obj c)`. -/
@[simp]
lemma whiskerLeft_ideal {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) (c : C') :
    (I.whiskerLeft φ).ideal c = I.ideal (φ.obj c) := by rfl

/-- Subfunctor of `(Functor.const C).obj PUnit` non-empty exactly where `I.ideal c = ⊥`. -/
def botLocus : Subfunctor ((Functor.const C).obj PUnit.{w + 1}) where
  obj c := {_x : PUnit.{w + 1} | I.ideal c = ⊥}
  map {a b} f := fun _ hx ↦ by
    simp only [Functor.const_obj_obj, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [← I.map_eq f, hx, Ideal.map_bot]

/-- The unique point lies in `I.botLocus` at `c` iff `I.ideal c = ⊥`. -/
@[simp]
lemma mem_botLocus_iff {c : C} (x : PUnit.{w + 1}) :
    x ∈ (I.botLocus.{w}).obj c ↔ I.ideal c = ⊥ := by rfl

/-- Subfunctor of `(Functor.const C).obj PUnit` non-empty exactly where `I.ideal c = ⊤`. -/
def topLocus : Subfunctor ((Functor.const C).obj PUnit.{w + 1}) where
  obj c := {_x : PUnit.{w + 1} | I.ideal c = ⊤}
  map {a b} f := fun _ hx ↦ by
    simp only [Functor.const_obj_obj, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [← I.map_eq f, hx, Ideal.map_top]

/-- The unique point lies in `I.topLocus` at `c` iff `I.ideal c = ⊤`. -/
@[simp]
lemma mem_topLocus_iff {c : C} (x : PUnit.{w + 1}) :
    x ∈ (I.topLocus.{w}).obj c ↔ I.ideal c = ⊤ := by rfl

/-- `botLocus` commutes with whiskering along a functor `φ : C' ⥤ C`. -/
lemma botLocus_whiskerLeft {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) :
    (I.whiskerLeft φ).botLocus.{w} = (I.botLocus.{w}).whiskerLeft φ := by
  ext c x; rw [Subfunctor.whiskerLeft_obj]
  exact (mem_botLocus_iff (I.whiskerLeft φ) x).trans (I.mem_botLocus_iff x).symm

/-- `topLocus` commutes with whiskering along a functor `φ : C' ⥤ C`. -/
lemma topLocus_whiskerLeft {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) :
    (I.whiskerLeft φ).topLocus.{w} = (I.topLocus.{w}).whiskerLeft φ := by
  ext c x; rw [Subfunctor.whiskerLeft_obj]
  exact (mem_topLocus_iff (I.whiskerLeft φ) x).trans (I.mem_topLocus_iff x).symm

/-- If `m` is an ideal of `ι.obj c` not containing `I.ideal c`, some `a ∉ m` forces `I.ideal d = ⊤`
along every morphism `f : c ⟶ d` for which `ι.map f a` is a unit. -/
lemma exists_notMem_eq_top {c : C} {m : Ideal (ι.obj c)} (h : ¬I.ideal c ≤ m) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → I.ideal d = ⊤ := by
  obtain ⟨a, haI, ham⟩ := not_le_iff_exists_mem_notMem.mp h
  exact ⟨a, ham, fun d f hf ↦
    Ideal.eq_top_of_isUnit_mem _ ((I.map_eq f).le (Ideal.mem_map_of_mem _ haI)) hf⟩

/-- Subgroup of sections of `G.obj c` killed by every `f : c ⟶ d` with `I.ideal d = ⊥`. -/
def zerosKer (G : C ⥤ AddCommGrpCat.{w}) (c : C) : AddSubgroup (G.obj c) where
  carrier := {x : G.obj c | ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map f x = 0}
  zero_mem' _ f _ := map_zero (G.map f).hom
  add_mem' hx hy d f hd := by rw [map_add, hx d f hd, hy d f hd, add_zero]
  neg_mem' hx d f hd := by rw [map_neg, hx d f hd, neg_zero]

/-- Membership in `I.zerosKer G c`: vanishing along every `f : c ⟶ d` with `I.ideal d = ⊥`. -/
@[simp]
lemma mem_zerosKer_iff (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x : G.obj c) :
    x ∈ I.zerosKer G c ↔ ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map f x = 0 := by rfl

/-- Quotient of `G : C ⥤ AddCommGrpCat` modulo sections killed on all objects where `I = ⊥`. -/
def zerosCoeff (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (G.obj c ⧸ I.zerosKer G c)
  map {a b} f := AddCommGrpCat.ofHom
    (QuotientAddGroup.map (I.zerosKer G a) (I.zerosKer G b) (G.map f).hom fun x hx d g hd ↦ by
      rw [← Functor.map_comp_apply]; exact hx d (f ≫ g) hd)
  map_id _ := by ext x; simp
  map_comp _ _ := by
    ext x
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
      Functor.map_comp, QuotientAddGroup.mk'_apply]
    rfl

/-- The canonical quotient morphism `G ⟶ I.zerosCoeff G`. -/
def toZerosCoeff (G : C ⥤ AddCommGrpCat.{w}) : G ⟶ I.zerosCoeff G where
  app c := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (I.zerosKer G c))
  naturality {_ _} _ := by ext x; rfl

/-- `(I.toZerosCoeff G).app c x = 0` iff `x` dies along every `f : c ⟶ d` with `I.ideal d = ⊥`. -/
lemma toZerosCoeff_app_eq_zero_iff (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x : G.obj c) :
    (I.toZerosCoeff G).app c x = 0 ↔ ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map f x = 0 :=
  QuotientAddGroup.eq_zero_iff x

/-- Each component of `I.toZerosCoeff G` is surjective. -/
lemma toZerosCoeff_app_surjective (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    Function.Surjective ((I.toZerosCoeff G).app c) :=
  QuotientAddGroup.mk_surjective

/-- At an object `d` with `I.ideal d = ⊥`, `(I.toZerosCoeff G).app d` is bijective. -/
lemma bijective_toZerosCoeff (G : C ⥤ AddCommGrpCat.{w}) {d : C} (h_bot : I.ideal d = ⊥) :
    Function.Bijective ((I.toZerosCoeff G).app d) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, I.toZerosCoeff_app_surjective G d⟩
  simpa using (I.toZerosCoeff_app_eq_zero_iff G x).mp hx d (𝟙 d) h_bot

/-- If `G` vanishes on objects whose ring is subsingleton, then `(I.zerosCoeff G).obj c` is
subsingleton whenever `I.ideal c = ⊤`. -/
lemma subsingleton_zerosCoeff_of_eq_top {G : C ⥤ AddCommGrpCat.{w}}
    (hG : ∀ d : C, Subsingleton (ι.obj d) → Subsingleton (G.obj d)) {c : C}
    (h_top : I.ideal c = ⊤) : Subsingleton ((I.zerosCoeff G).obj c) := by
  have hzero (y : (I.zerosCoeff G).obj c) : y = 0 := by
    obtain ⟨x, rfl⟩ := I.toZerosCoeff_app_surjective G c y
    refine (I.toZerosCoeff_app_eq_zero_iff G x).mpr fun d f hd ↦ ?_
    have h_top_d : I.ideal d = ⊤ := by rw [← I.map_eq f, h_top, Ideal.map_top]
    have h_sub : Subsingleton (ι.obj d) :=
      subsingleton_of_zero_eq_one (Ideal.mem_bot.mp (hd ▸ h_top_d ▸ Submodule.mem_top)).symm
    exact (hG d h_sub).elim _ _
  exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

end IdealFamily

end CategoryTheory
