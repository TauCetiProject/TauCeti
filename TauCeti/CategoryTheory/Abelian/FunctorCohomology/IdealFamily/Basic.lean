/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.CategoryTheory.Subfunctor.Basic

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Families of ideals and closed-locus quotients for functors to rings

For a functor `ι : C ⥤ CommRingCat`, a *family of ideals* (`CategoryTheory.IdealFamily ι`) assigns
an ideal `I.ideal c` of `ι.obj c` to each `c : C` with `(I.ideal a).map (ι.map f).hom = I.ideal b`
for every `f : a ⟶ b`.

## Main definitions and results

* `CategoryTheory.killingMaps ι I`: subfunctor of `coyoneda.obj (Opposite.op c)` of morphisms
  sending `I` to `⊥`, with `mem_killingMaps_iff`, `killingMaps_antitone`, and
  `IdealFamily.mem_killingMaps_iff_ideal_eq_bot`.
* `CategoryTheory.Functor.CorepresentableBy.killingPoints h ι a`: for `R` corepresented by `A` and
  `a : ι A`, the subfunctor of `R` of the points whose map out of `A` kills `a`, with
  `mem_killingPoints_iff`, `killingPoints_zero`, `killingPoints_inf_le_add`, `killingPoints_le_mul`,
  `preimage_killingPoints`, and `killingPointsCorepresentableBy` (a universal map killing `a`
  corepresents it). Unlike `killingMaps`, it lives on any corepresented functor `R : C ⥤ Type w`.
* `CategoryTheory.IdealFamily.ideal_eq_bot_of_hom` and `ideal_eq_top_of_hom`: propagation of
  `I.ideal a = ⊥` and `I.ideal a = ⊤` along morphisms `f : a ⟶ b`.
* `CategoryTheory.IdealFamily.whiskerLeft` (`whiskerLeft_ideal`), `botLocus` (`mem_botLocus_iff`,
  `botLocus_whiskerLeft`, `preimage_botLocus_eq_killingMaps`), and `topLocus` (`mem_topLocus_iff`,
  `topLocus_whiskerLeft`): pull-back and closed/open locus subfunctors of
  `(Functor.const C).obj PUnit`.
* `CategoryTheory.IdealFamily.exists_notMem_eq_top` and `exists_notMem_map_eq_zero_or_eq_top`: if
  `¬I.ideal c ≤ m`, some `a ∉ m` forces `I.ideal d = ⊤` along every morphism `f : c ⟶ d` inverting
  `a`; combined with local vanishing when `I.ideal c ≤ m`, a section vanishes or lands where
  `I = ⊤` on a Zariski neighbourhood of `m`.
* `CategoryTheory.IdealFamily.zerosKer` (`mem_zerosKer_iff`), `zerosCoeff`, `toZerosCoeff`
  (`toZerosCoeff_app_eq_zero_iff`, `toZerosCoeff_app_eq_iff`, `toZerosCoeff_app_surjective`,
  `epi_toZerosCoeff`, `toZerosCoeff_app_bijective`), `zerosCoeffDesc`
  (`zerosCoeffDesc_app_toZerosCoeff_app`, `toZerosCoeff_comp_zerosCoeffDesc`),
  `subsingleton_zerosCoeff_of_eq_top`, and `nsmul_zerosCoeff_eq_zero`: the quotient `I.zerosCoeff G`
  of `G : C ⥤ AddCommGrpCat` by sections killed on the locus `I = ⊥`, its universal property,
  bijectivity where `I.ideal d = ⊥`, vanishing where `I.ideal c = ⊤` when `G` vanishes on zero
  rings, and preservation of `m`-torsion at `c`.

## References

* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter VI.
* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC, file
  `src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.IdealFamily`, `New.Variety.killingMaps`,
  `New.Variety.IdealFamily.whisker`, `botLocus`, `topLocus`, `exists_notMem_eq_top`, `zerosCoeff`,
  `toZerosCoeff`, `bijective_toZerosCoeff`).
* [ShortProof]: `riemann-hypothesis`, https://github.com/leanprover-community/riemann-hypothesis
  at commit `bc0e48a9c6`, file `src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
  (`New.Variety.elemKillingMaps`, `New.Variety.preimage_pointMap_elemKillingMaps_sup`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. `killingPoints` is adapted from `elemKillingMaps`,
  with an arbitrary corepresentation in place of the functor of maps out of `A`.
-/

public section

open CategoryTheory

universe w w' v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A *family of ideals* for `ι : C ⥤ CommRingCat`: an ideal `ideal c` of `ι.obj c` at each
object `c : C` such that `(ideal a).map (ι.map f).hom = ideal b` for every `f : a ⟶ b`. -/
@[ext]
structure IdealFamily (ι : C ⥤ CommRingCat.{w'}) where
  /-- The ideal `ideal c` of the ring `ι.obj c`. -/
  ideal (c : C) : Ideal (ι.obj c)
  /-- For every morphism `f : a ⟶ b`, the image of `ideal a` generates `ideal b`. -/
  map_eq {a b : C} (f : a ⟶ b) : (ideal a).map (ι.map f).hom = ideal b

attribute [simp] IdealFamily.map_eq

/-- For an ideal `I` of `ι.obj c`, the subfunctor of `coyoneda.obj (Opposite.op c)` of morphisms
`f : c ⟶ d` whose ring map sends `I` to `⊥`. -/
def killingMaps (ι : C ⥤ CommRingCat.{w'}) {c : C} (I : Ideal (ι.obj c)) :
    Subfunctor (coyoneda.obj (Opposite.op c)) where
  obj d := {f : c ⟶ d | I.map (ι.map f).hom = ⊥}
  map {d d'} g := fun f hf ↦ by
    simp_all [← Ideal.map_map]

/-- A morphism `f : c ⟶ d` lies in `killingMaps ι I` iff `ι.map f` sends `I` to `⊥`. -/
@[simp]
lemma mem_killingMaps_iff {ι : C ⥤ CommRingCat.{w'}} {c d : C} (I : Ideal (ι.obj c))
    (f : c ⟶ d) : f ∈ (killingMaps ι I).obj d ↔ I.map (ι.map f).hom = ⊥ := by rfl

/-- Larger ideals have smaller subfunctors of killing maps. -/
lemma killingMaps_antitone {ι : C ⥤ CommRingCat.{w'}} {c : C} :
    Antitone (killingMaps ι (c := c)) := fun _ _ h _ f hf ↦
  (mem_killingMaps_iff _ f).2
    (le_bot_iff.mp ((Ideal.map_mono h).trans ((mem_killingMaps_iff _ f).1 hf).le))

namespace Functor.CorepresentableBy

variable (ι : C ⥤ CommRingCat.{w'}) {R : C ⥤ Type w} {A : C} (h : R.CorepresentableBy A)

/-- For `R` corepresented by `A` and `a : ι A`, the subfunctor of `R` of the points whose map
`A ⟶ B` sends `a` to `0`. -/
def killingPoints (a : ι.obj A) : Subfunctor R where
  obj B := {r | ι.map (h.homEquiv.symm r) a = 0}
  map {B B'} g r hr := by
    -- membership in the preimage under `R.map g` of a set-builder set, unfolded
    change ι.map (h.homEquiv.symm (R.map g r)) a = 0
    rw [← h.homEquiv_symm_comp, Functor.map_comp, CommRingCat.comp_apply, hr, _root_.map_zero]

variable {ι h}

/-- A point lies in `h.killingPoints ι a` exactly when its map out of `A` kills `a`. -/
@[simp]
lemma mem_killingPoints_iff (a : ι.obj A) {B : C} (r : R.obj B) :
    r ∈ (h.killingPoints ι a).obj B ↔ ι.map (h.homEquiv.symm r) a = 0 :=
  Iff.rfl

variable (ι h)

/-- Every point kills `0`. -/
@[simp]
lemma killingPoints_zero : h.killingPoints ι 0 = ⊤ := by
  ext B r
  simp

/-- The points killing `a` and `b` kill `a + b`. -/
lemma killingPoints_inf_le_add (a b : ι.obj A) :
    h.killingPoints ι a ⊓ h.killingPoints ι b ≤ h.killingPoints ι (a + b) := fun B r ⟨ha, hb⟩ ↦ by
  rw [mem_killingPoints_iff] at ha hb ⊢
  rw [_root_.map_add, ha, hb, add_zero]

/-- The points killing `a` kill every multiple of `a`. -/
lemma killingPoints_le_mul (c a : ι.obj A) :
    h.killingPoints ι a ≤ h.killingPoints ι (c * a) := fun B r ha ↦ by
  rw [mem_killingPoints_iff] at ha ⊢
  rw [_root_.map_mul, ha, mul_zero]

/-- The preimage of `h.killingPoints ι a` under `y : R' ⟶ R` consists of the points killing the
image of `a` under the map `k : A ⟶ A'` classifying the image of the universal point of `R'`. -/
lemma preimage_killingPoints {R' : C ⥤ Type w} {A' : C} (h' : R'.CorepresentableBy A') (y : R' ⟶ R)
    (a : ι.obj A) :
    (h.killingPoints ι a).preimage y =
      h'.killingPoints ι (ι.map (h.homEquiv.symm (y.app A' (h'.homEquiv (𝟙 A')))) a) := by
  ext B r
  have hk : h.homEquiv.symm (y.app B r) =
      h.homEquiv.symm (y.app A' (h'.homEquiv (𝟙 A'))) ≫ h'.homEquiv.symm r := by
    rw [h.homEquiv_symm_comp, ← NatTrans.naturality_apply, ← h'.homEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_killingPoints_iff]
  rw [hk, Functor.map_comp, CommRingCat.comp_apply]

/-- A map `π : A ⟶ B` killing `a`, through which every map killing `a` factors uniquely,
corepresents the subfunctor of points killing `a`. -/
noncomputable def killingPointsCorepresentableBy {a : ι.obj A} {B : C} {π : A ⟶ B}
    (hπ : ι.map π a = 0)
    (huniv : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f a = 0 → ∃! g : B ⟶ B', π ≫ g = f) :
    (h.killingPoints ι a).toFunctor.CorepresentableBy B where
  homEquiv {D} := Equiv.ofBijective
    (fun g ↦ ⟨h.homEquiv (π ≫ g), by
      rw [mem_killingPoints_iff, Equiv.symm_apply_apply, Functor.map_comp, CommRingCat.comp_apply,
        hπ, _root_.map_zero]⟩)
    ⟨fun g₁ g₂ hg ↦ by
      have h₁₂ : π ≫ g₁ = π ≫ g₂ := h.homEquiv.injective (congrArg Subtype.val hg)
      have h₀ : ι.map (π ≫ g₁) a = 0 := by
        rw [Functor.map_comp, CommRingCat.comp_apply, hπ, _root_.map_zero]
      exact (huniv _ h₀).unique rfl h₁₂.symm,
    fun r ↦ by
      obtain ⟨g, hg, -⟩ := huniv _ r.property
      exact ⟨g, Subtype.ext (by simp [hg])⟩⟩
  homEquiv_comp {D D'} g f := Subtype.ext (by
    -- both sides are values of points of `R`, and `homEquiv` sends `f` to `h.homEquiv (π ≫ f)`
    change h.homEquiv (π ≫ f ≫ g) = R.map g (h.homEquiv (π ≫ f))
    rw [← Category.assoc, h.homEquiv_comp])

/-- The point of `h.killingPoints ι a` corresponding to `g : B ⟶ D` is the point of `R` classified
by `π ≫ g`. -/
@[simp]
lemma killingPointsCorepresentableBy_homEquiv_val {a : ι.obj A} {B : C} {π : A ⟶ B}
    (hπ : ι.map π a = 0)
    (huniv : ∀ ⦃B' : C⦄ (f : A ⟶ B'), ι.map f a = 0 → ∃! g : B ⟶ B', π ≫ g = f) {D : C}
    (g : B ⟶ D) :
    ((h.killingPointsCorepresentableBy ι hπ huniv).homEquiv g).val = h.homEquiv (π ≫ g) :=
  (rfl)

end Functor.CorepresentableBy

namespace IdealFamily

variable {ι : C ⥤ CommRingCat.{w'}} (I : IdealFamily ι)

/-- If `I.ideal a = ⊥`, then `I.ideal b = ⊥` for any morphism `f : a ⟶ b`. -/
lemma ideal_eq_bot_of_hom {a b : C} (f : a ⟶ b) (h : I.ideal a = ⊥) : I.ideal b = ⊥ := by
  rw [← I.map_eq f, h, Ideal.map_bot]

/-- If `I.ideal a = ⊤`, then `I.ideal b = ⊤` for any morphism `f : a ⟶ b`. -/
lemma ideal_eq_top_of_hom {a b : C} (f : a ⟶ b) (h : I.ideal a = ⊤) : I.ideal b = ⊤ := by
  rw [← I.map_eq f, h, Ideal.map_top]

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
    exact I.ideal_eq_bot_of_hom f hx

/-- The unique point lies in `I.botLocus` at `c` iff `I.ideal c = ⊥`. -/
@[simp]
lemma mem_botLocus_iff {c : C} (x : PUnit.{w + 1}) :
    x ∈ (I.botLocus.{w}).obj c ↔ I.ideal c = ⊥ := by rfl

/-- Subfunctor of `(Functor.const C).obj PUnit` non-empty exactly where `I.ideal c = ⊤`. -/
def topLocus : Subfunctor ((Functor.const C).obj PUnit.{w + 1}) where
  obj c := {_x : PUnit.{w + 1} | I.ideal c = ⊤}
  map {a b} f := fun _ hx ↦ by
    simp only [Functor.const_obj_obj, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    exact I.ideal_eq_top_of_hom f hx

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
    (QuotientAddGroup.map (I.zerosKer G a) (I.zerosKer G b) (G.map f).hom (by
      intro x hx
      rw [AddSubgroup.mem_comap, I.mem_zerosKer_iff]
      intro d g hd
      rw [← Functor.map_comp_apply]
      exact (I.mem_zerosKer_iff G x).mp hx d (f ≫ g) hd))
  map_id _ := by ext x; simp
  map_comp _ _ := by
    ext x
    simp

@[local simp]
private lemma zerosCoeff_map_mk (G : C ⥤ AddCommGrpCat.{w}) {a b : C} (f : a ⟶ b) (x : G.obj a) :
    (I.zerosCoeff G).map f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (G.map f x) := by
  dsimp [zerosCoeff]
  exact QuotientAddGroup.map_mk (I.zerosKer G a) (I.zerosKer G b) (G.map f).hom _ x

/-- The canonical quotient morphism `G ⟶ I.zerosCoeff G`. -/
def toZerosCoeff (G : C ⥤ AddCommGrpCat.{w}) : G ⟶ I.zerosCoeff G where
  app c := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (I.zerosKer G c))
  naturality {_ _} f := by
    ext x
    exact (I.zerosCoeff_map_mk G f x).symm

private lemma toZerosCoeff_app_apply (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x : G.obj c) :
    (I.toZerosCoeff G).app c x = QuotientAddGroup.mk x :=
  rfl

/-- `(I.toZerosCoeff G).app c x = 0` iff `x` dies along every `f : c ⟶ d` with `I.ideal d = ⊥`. -/
lemma toZerosCoeff_app_eq_zero_iff (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x : G.obj c) :
    (I.toZerosCoeff G).app c x = 0 ↔ ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map f x = 0 := by
  rw [I.toZerosCoeff_app_apply]
  exact (QuotientAddGroup.eq_zero_iff x).trans (I.mem_zerosKer_iff G x)

/-- Two sections of `G.obj c` have the same image under `(I.toZerosCoeff G).app c` iff their
difference lies in `I.zerosKer G c`. -/
lemma toZerosCoeff_app_eq_iff (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x y : G.obj c) :
    (I.toZerosCoeff G).app c x = (I.toZerosCoeff G).app c y ↔ x - y ∈ I.zerosKer G c := by
  rw [← sub_eq_zero, ← map_sub, toZerosCoeff_app_eq_zero_iff, mem_zerosKer_iff]

/-- Each component of `I.toZerosCoeff G` is surjective. -/
lemma toZerosCoeff_app_surjective (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    Function.Surjective ((I.toZerosCoeff G).app c) := fun y ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨x, I.toZerosCoeff_app_apply G x⟩

/-- The canonical quotient natural transformation `I.toZerosCoeff G` is an epimorphism. -/
instance epi_toZerosCoeff (G : C ⥤ AddCommGrpCat.{w}) : Epi (I.toZerosCoeff G) :=
  have (c : C) : Epi ((I.toZerosCoeff G).app c) :=
    ConcreteCategory.epi_of_surjective _ (I.toZerosCoeff_app_surjective G c)
  NatTrans.epi_of_epi_app (I.toZerosCoeff G)

/-- Universal property of `I.zerosCoeff G`: a natural transformation `α : G ⟶ H` vanishing on
`I.zerosKer G` descends to a natural transformation `I.zerosCoeff G ⟶ H`. -/
def zerosCoeffDesc {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) : I.zerosCoeff G ⟶ H where
  app c := AddCommGrpCat.ofHom
    (QuotientAddGroup.lift (I.zerosKer G c) (α.app c).hom
      (fun x hx ↦ AddMonoidHom.mem_ker.mpr (h c x hx)))
  naturality {a b} f := by
    dsimp [zerosCoeff]
    ext x
    simp [QuotientAddGroup.map_mk, QuotientAddGroup.lift_mk]

private lemma zerosCoeffDesc_app_mk {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) (c : C) (x : G.obj c) :
    (I.zerosCoeffDesc α h).app c (QuotientAddGroup.mk x) = α.app c x :=
  rfl

/-- Evaluating `I.zerosCoeffDesc α h` on the image of `I.toZerosCoeff G` recovers `α`. -/
@[simp]
lemma zerosCoeffDesc_app_toZerosCoeff_app {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) (c : C) (x : G.obj c) :
    (I.zerosCoeffDesc α h).app c ((I.toZerosCoeff G).app c x) = α.app c x := by
  rw [I.toZerosCoeff_app_apply, I.zerosCoeffDesc_app_mk]

/-- Composing `I.toZerosCoeff G` with `I.zerosCoeffDesc α h` recovers `α`. -/
@[reassoc (attr := simp)]
lemma toZerosCoeff_comp_zerosCoeffDesc {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) :
    I.toZerosCoeff G ≫ I.zerosCoeffDesc α h = α := by
  ext c x
  simp

/-- At an object `d` with `I.ideal d = ⊥`, `(I.toZerosCoeff G).app d` is bijective. -/
lemma toZerosCoeff_app_bijective (G : C ⥤ AddCommGrpCat.{w}) {d : C} (h_bot : I.ideal d = ⊥) :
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
    have h_top_d : I.ideal d = ⊤ := I.ideal_eq_top_of_hom f h_top
    have h_sub : Subsingleton (ι.obj d) :=
      (Submodule.subsingleton_iff (ι.obj d)).mp (subsingleton_of_bot_eq_top (hd.symm.trans h_top_d))
    exact (hG d h_sub).elim _ _
  exact subsingleton_of_forall_eq 0 hzero

/-- If `G.obj c` is `m`-torsion, then `(I.zerosCoeff G).obj c` is `m`-torsion. -/
theorem nsmul_zerosCoeff_eq_zero (G : C ⥤ AddCommGrpCat.{w}) (m : ℕ) (c : C)
    (hm : ∀ x : G.obj c, m • x = 0) (y : (I.zerosCoeff G).obj c) : m • y = 0 := by
  obtain ⟨x, rfl⟩ := I.toZerosCoeff_app_surjective G c y; rw [← map_nsmul, hm x, map_zero]

/-- If `x : G.obj c` vanishes on a Zariski neighbourhood of an ideal `m` whenever `I.ideal c ≤ m`,
then `x` either vanishes or lands where `I = ⊤` on a Zariski neighbourhood of `m`. -/
theorem exists_notMem_map_eq_zero_or_eq_top (G : C ⥤ AddCommGrpCat.{w})
    {c : C} {x : G.obj c} (m : Ideal (ι.obj c))
    (hvanish : I.ideal c ≤ m →
      ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → G.map f x = 0) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → G.map f x = 0 ∨ I.ideal d = ⊤ := by
  by_cases hI : I.ideal c ≤ m
  · obtain ⟨a, ha, hzero⟩ := hvanish hI
    exact ⟨a, ha, fun d f hf ↦ Or.inl (hzero d f hf)⟩
  · obtain ⟨a, ha, htop⟩ := I.exists_notMem_eq_top hI
    exact ⟨a, ha, fun d f hf ↦ Or.inr (htop d f hf)⟩

/-- Under any morphism `y : coyoneda.obj (op c) ⟶ const PUnit`, the preimage of `I.botLocus` is
`killingMaps ι (I.ideal c)`. -/
@[simp]
theorem preimage_botLocus_eq_killingMaps (c : C)
    (y : coyoneda.obj (Opposite.op c) ⟶ (Functor.const C).obj PUnit.{v + 1}) :
    (I.botLocus.{v}).preimage y = killingMaps ι (I.ideal c) := by
  ext d f
  simp [I.mem_botLocus_iff, I.mem_killingMaps_iff_ideal_eq_bot]

end IdealFamily

end CategoryTheory
