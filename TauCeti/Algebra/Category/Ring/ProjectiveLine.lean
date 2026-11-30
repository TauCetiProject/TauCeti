/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import TauCeti.CategoryTheory.Subfunctor.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.LinearCombination

/-!
# The projective line functor and its `𝒪(1)` transition cocycle

Defines the projective line `ℙ¹` as a functor `TauCeti.projLine : CommRingCat.{u} ⥤ Type u`
sending a commutative ring `B` to pairs `(u, v) ∈ B × B` modulo
`(1 + u * v) * v' = v * (1 + u' * v')`, representing unimodular rows `(1 + u * v, v)` up to unit
scaling. Each point carries a chosen representative row `unimodularRow q`, whose change under a
ring homomorphism `f : B ⟶ B'` is governed by a unique transition unit `rowUnit f q : B'ˣ`
satisfying the 1-cocycle law
`rowUnit (f ≫ g) q = Units.map g.hom (rowUnit f q) * rowUnit g (projLine.map f q)`. The two
standard charts `affineChart` and `inftyChart` cover `projLine` Zariski-locally (also after
whiskering along any ring-valued functor `g : C ⥤ CommRingCat.{u}`).

## Main definitions and results

* `TauCeti.projLineSetoid`: the equivalence relation on `B × B` defining `ℙ¹(B)`, with
  `projLineSetoid_r`.
* `TauCeti.projLine`: the projective line functor `CommRingCat.{u} ⥤ Type u`, with
  `projLine_map_mk`.
* `TauCeti.projLine.unimodularRow`: chosen homogeneous coordinates `(1 + u * v, v)` of a point,
  with `exists_unit_smul_unimodularRow` and `eq_and_eq_of_smul_unimodularRow_eq`.
* `TauCeti.projLine.rowUnit`: the transition unit of `unimodularRow` along `f : B ⟶ B'`, with
  `unimodularRow_map`, `rowUnit_id`, and the 1-cocycle identity `rowUnit_comp`.
* `TauCeti.projLine.affinePt`: the affine point `(x : 1)`, with `map_affinePt`,
  `affinePt_injective`, and `isUnit_unimodularRow_affinePt_iff`.
* `TauCeti.projLine.affineChart`, `TauCeti.projLine.inftyChart`: the two standard charts of
  `projLine`, with `mem_affineChart_iff`, `mem_inftyChart_iff`, and
  `exists_notMem_mem_whiskerLeft_affineChart_sup_inftyChart`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean`
(`New.Variety.projLineSetoid`, `New.Variety.projLine`, `New.Variety.projLine.unimodularRow`,
`New.Variety.projLine.exists_unit_smul_unimodularRow`,
`New.Variety.projLine.eq_and_eq_of_smul_unimodularRow_eq`, `New.Variety.projLine.rowUnit`,
`New.Variety.projLine.unimodularRow_map`, `New.Variety.projLine.affinePt`, and
`New.Variety.projLine.affineChart`).
-/

public section

open CategoryTheory

universe u v u'

namespace TauCeti

/-- The equivalence relation on `B × B` whose quotient is `ℙ¹(B)`: `(u, v)` represents the
unimodular row `(1 + u * v, v)`, and two pairs are equivalent when their rows have determinant
zero. -/
def projLineSetoid (B : Type u) [CommRing B] : Setoid (B × B) where
  r x y := (1 + x.fst * x.snd) * y.snd = x.snd * (1 + y.fst * y.snd)
  iseqv :=
    ⟨fun _ ↦ mul_comm _ _,
     fun h ↦ by linear_combination -h,
     fun {x y z} hxy hyz ↦ by
       linear_combination
         (1 + z.fst * z.snd - y.fst * z.snd) * hxy +
         (1 + x.fst * x.snd - x.snd * y.fst) * hyz⟩

@[simp]
lemma projLineSetoid_r {B : Type u} [CommRing B] (x y : B × B) :
    (projLineSetoid B).r x y ↔ (1 + x.fst * x.snd) * y.snd = x.snd * (1 + y.fst * y.snd) :=
  Iff.rfl

/-- The projective line as a functor `CommRingCat.{u} ⥤ Type u`, sending `B` to pairs `(u, v)`
modulo `projLineSetoid B`. -/
@[expose] def projLine : CommRingCat.{u} ⥤ Type u where
  obj B := Quotient (projLineSetoid B)
  map {B B'} f := TypeCat.ofHom <| Quotient.map (Prod.map f.hom f.hom) fun x y h ↦ by
    have h' := congrArg f.hom h
    simpa [projLineSetoid_r] using h'
  map_id _ := by
    ext q
    induction q using Quotient.inductionOn with
    | h _ => rfl
  map_comp _ _ := by
    ext q
    induction q using Quotient.inductionOn with
    | h _ => rfl

@[simp]
lemma projLine_map_mk {B B' : CommRingCat.{u}} (f : B ⟶ B') (x : B × B) :
    projLine.map f (Quotient.mk (projLineSetoid B) x) =
      Quotient.mk (projLineSetoid B') (f.hom x.fst, f.hom x.snd) :=
  rfl

namespace projLine

variable {B B' B'' : CommRingCat.{u}}

/-- The chosen unimodular row `(1 + u * v, v)` of a point `q ∈ projLine.obj B`. -/
noncomputable def unimodularRow (q : projLine.obj B) : B × B :=
  (1 + q.out.fst * q.out.snd, q.out.snd)

/-- The row `(1 + u * v, v)` of a pair `x = (u, v)` is a unit multiple of `unimodularRow ⟦x⟧`. -/
theorem exists_unit_smul_unimodularRow (x : B × B) :
    ∃ ε : Bˣ, (1 + x.fst * x.snd, x.snd) =
      ε.val • unimodularRow (Quotient.mk (projLineSetoid B) x) := by
  let y : B × B := (Quotient.mk (projLineSetoid B) x).out
  have hdet : (1 + y.fst * y.snd) * x.snd = y.snd * (1 + x.fst * x.snd) :=
    Quotient.mk_out (s := projLineSetoid B) x
  have hmul : (1 + (x.fst - y.fst) * x.snd) * (1 + (y.fst - x.fst) * y.snd) = 1 := by
    linear_combination (x.fst - y.fst) * hdet
  refine ⟨Units.mkOfMulEqOne _ _ hmul, ?_⟩
  ext <;> dsimp [unimodularRow, y]
  · linear_combination y.fst * hdet
  · linear_combination hdet

/-- Unit multiples of chosen unimodular rows determine both the unit and the point. -/
theorem eq_and_eq_of_smul_unimodularRow_eq {q q' : projLine.obj B} {a b : Bˣ}
    (h : a.val • unimodularRow q = b.val • unimodularRow q') : a = b ∧ q = q' := by
  have hfst : a.val * (1 + q.out.fst * q.out.snd) = b.val * (1 + q'.out.fst * q'.out.snd) :=
    congrArg Prod.fst h
  have hsnd : a.val * q.out.snd = b.val * q'.out.snd := congrArg Prod.snd h
  have hrel : (projLineSetoid B).r q.out q'.out := by
    rw [projLineSetoid_r]
    apply a.mul_right_inj.mp
    linear_combination q'.out.snd * hfst - (1 + q'.out.fst * q'.out.snd) * hsnd
  obtain rfl : q = q' := Quotient.out_equiv_out.mp hrel
  exact ⟨Units.ext (by linear_combination hfst - q.out.fst * hsnd), rfl⟩

/-- The unique transition unit `ε ∈ B'ˣ` scaling `unimodularRow (projLine.map f q)` to the image
of `unimodularRow q` under `f : B ⟶ B'`. -/
noncomputable def rowUnit (f : B ⟶ B') (q : projLine.obj B) : B'ˣ :=
  (exists_unit_smul_unimodularRow (Prod.map f.hom f.hom q.out)).choose

/-- Mapping `unimodularRow q` along `f` multiplies `unimodularRow (projLine.map f q)` by
`rowUnit f q`. -/
theorem unimodularRow_map (f : B ⟶ B') (q : projLine.obj B) :
    Prod.map f.hom f.hom (unimodularRow q) =
      (rowUnit f q).val • unimodularRow (projLine.map f q) := by
  have hq : projLine.map f q = Quotient.mk (projLineSetoid B') (Prod.map f.hom f.hom q.out) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rw [hq]
  simpa [unimodularRow, rowUnit] using
    (exists_unit_smul_unimodularRow (Prod.map f.hom f.hom q.out)).choose_spec

/-- The transition unit along the identity morphism is `1`. -/
@[simp]
theorem rowUnit_id (q : projLine.obj B) : rowUnit (𝟙 B) q = 1 := by
  have h : (rowUnit (𝟙 B) q).val • unimodularRow q = (1 : Bˣ).val • unimodularRow q := by
    simpa [unimodularRow] using (unimodularRow_map (𝟙 B) q).symm
  exact (eq_and_eq_of_smul_unimodularRow_eq h).left

/-- **1-cocycle identity**: the transition unit of a composite morphism `f ≫ g` is the product of
`g(rowUnit f q)` and `rowUnit g (projLine.map f q)`. -/
theorem rowUnit_comp (f : B ⟶ B') (g : B' ⟶ B'') (q : projLine.obj B) :
    rowUnit (f ≫ g) q = Units.map g.hom (rowUnit f q) * rowUnit g (projLine.map f q) := by
  have h : (rowUnit (f ≫ g) q).val • unimodularRow (projLine.map (f ≫ g) q) =
      (Units.map g.hom (rowUnit f q) * rowUnit g (projLine.map f q)).val •
        unimodularRow (projLine.map (f ≫ g) q) := by
    rw [← unimodularRow_map, Units.val_mul, mul_smul, Functor.map_comp,
      CategoryTheory.types_comp_apply, ← unimodularRow_map g]
    have hfg : Prod.map (f ≫ g).hom (f ≫ g).hom (unimodularRow q) =
        Prod.map g.hom g.hom (Prod.map f.hom f.hom (unimodularRow q)) := by
      ext <;> rfl
    rw [hfg, unimodularRow_map f]
    ext <;> simp
  exact (eq_and_eq_of_smul_unimodularRow_eq h).left

/-- The affine point `(x : 1)` of `projLine.obj B`. -/
def affinePt (x : B) : projLine.obj B :=
  Quotient.mk (projLineSetoid B) (x - 1, 1)

@[simp]
theorem map_affinePt (f : B ⟶ B') (x : B) : projLine.map f (affinePt x) = affinePt (f.hom x) := by
  rw [affinePt, affinePt, projLine_map_mk]
  congr 1
  ext <;> simp

theorem affinePt_injective : Function.Injective (affinePt (B := B)) := by
  intro x y h
  have hrel : (projLineSetoid B).r (x - 1, 1) (y - 1, 1) := Quotient.exact h
  rw [projLineSetoid_r] at hrel
  linear_combination hrel

theorem isUnit_unimodularRow_affinePt_iff (x : B) :
    IsUnit (unimodularRow (affinePt x)).fst ↔ IsUnit x := by
  obtain ⟨ε, hε⟩ := exists_unit_smul_unimodularRow (B := B) (x - 1, 1)
  have hfst : x = ε.val * (unimodularRow (affinePt x)).fst := by
    simpa [affinePt] using congrArg Prod.fst hε
  rw [← ε.isUnit_units_mul, ← hfst]

/-- The standard chart where the first coordinate of `unimodularRow` is a unit. -/
def affineChart : Subfunctor projLine.{u} where
  obj _ := {q | IsUnit (unimodularRow q).fst}
  map f q hq := by
    have h : IsUnit (f.hom (unimodularRow q).fst) := hq.map f.hom
    have hmap : f.hom (unimodularRow q).fst =
        (rowUnit f q).val * (unimodularRow (projLine.map f q)).fst :=
      congrArg Prod.fst (unimodularRow_map f q)
    rw [hmap] at h
    exact (IsUnit.mul_iff.mp h).right

/-- The standard chart where the second coordinate of `unimodularRow` is a unit. -/
def inftyChart : Subfunctor projLine.{u} where
  obj _ := {q | IsUnit (unimodularRow q).snd}
  map f q hq := by
    have h : IsUnit (f.hom (unimodularRow q).snd) := hq.map f.hom
    have hmap : f.hom (unimodularRow q).snd =
        (rowUnit f q).val * (unimodularRow (projLine.map f q)).snd :=
      congrArg Prod.snd (unimodularRow_map f q)
    rw [hmap] at h
    exact (IsUnit.mul_iff.mp h).right

@[simp]
lemma mem_affineChart_iff (q : projLine.obj B) :
    q ∈ affineChart.obj B ↔ IsUnit (unimodularRow q).fst :=
  Iff.rfl

@[simp]
lemma mem_inftyChart_iff (q : projLine.obj B) :
    q ∈ inftyChart.obj B ↔ IsUnit (unimodularRow q).snd :=
  Iff.rfl

/-- For any ring-valued functor `g : C ⥤ CommRingCat.{u}`, any point `q ∈ (g ⋙ projLine).obj A`,
and any proper ideal `m ≠ ⊤` of `g.obj A`, there is `a ∉ m` such that `q` maps into the whiskered
two-chart union `(affineChart ⊔ inftyChart).whiskerLeft g` along every morphism making `a` a
unit. -/
theorem exists_notMem_mem_whiskerLeft_affineChart_sup_inftyChart
    {C : Type u'} [Category.{v} C] (g : C ⥤ CommRingCat.{u})
    (A : C) (q : (g ⋙ projLine.{u}).obj A) (m : Ideal (g.obj A)) (hm : m ≠ ⊤) :
    ∃ a ∉ m, ∀ (A' : C) (f : A ⟶ A'), IsUnit ((g.map f).hom a) →
      (g ⋙ projLine.{u}).map f q ∈ ((affineChart.{u} ⊔ inftyChart.{u}).whiskerLeft g).obj A' := by
  by_cases h1 : (unimodularRow q).fst ∈ m
  · refine ⟨(unimodularRow q).snd, fun h2 ↦ hm ?_, fun A' f hf ↦ ?_⟩
    · refine Ideal.eq_top_of_isUnit_mem m ?_ isUnit_one
      have hcomb : (1 : g.obj A) = (unimodularRow q).fst - q.out.fst * (unimodularRow q).snd := by
        dsimp [unimodularRow]; ring
      rw [hcomb]
      exact m.sub_mem h1 (m.mul_mem_left q.out.fst h2)
    · rw [Subfunctor.mem_whiskerLeft_obj_iff]
      refine Or.inr ?_
      rw [mem_inftyChart_iff]
      have hmap : (g.map f).hom (unimodularRow q).snd =
          (rowUnit (g.map f) q).val * (unimodularRow (projLine.map (g.map f) q)).snd :=
        congrArg Prod.snd (unimodularRow_map (g.map f) q)
      rw [hmap] at hf
      exact (IsUnit.mul_iff.mp hf).right
  · refine ⟨(unimodularRow q).fst, h1, fun A' f hf ↦ ?_⟩
    rw [Subfunctor.mem_whiskerLeft_obj_iff]
    refine Or.inl ?_
    rw [mem_affineChart_iff]
    have hmap : (g.map f).hom (unimodularRow q).fst =
        (rowUnit (g.map f) q).val * (unimodularRow (projLine.map (g.map f) q)).fst :=
      congrArg Prod.fst (unimodularRow_map (g.map f) q)
    rw [hmap] at hf
    exact (IsUnit.mul_iff.mp hf).right

end projLine

end TauCeti
