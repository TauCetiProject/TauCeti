/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.CategoryTheory.Subfunctor.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The projective line functor and its `𝒪(1)` transition cocycle

Defines the functor `TauCeti.projLine : CommRingCat.{u} ⥤ Type u` sending a commutative ring `B`
to pairs `(u, v) ∈ B × B` modulo `(1 + u * v) * v' = v * (1 + u' * v')`. This quotient is the
subpresheaf of `ℙ¹(B)` consisting of unit classes of unimodular rows `(a, b) ∈ B × B` for which
`a - u * b` is a unit for some `u : B`; it coincides with `ℙ¹(B)` over every local ring (more
generally, every ring of stable rank 1), and hence agrees with `ℙ¹` Zariski-locally.

Each point carries a chosen representative row `unimodularRow q`, whose change under a ring
homomorphism `f : B ⟶ B'` is governed by a unique transition unit `rowUnit f q : B'ˣ` satisfying
the 1-cocycle law
`rowUnit (f ≫ g) q = Units.map g.hom (rowUnit f q) * rowUnit g (projLine.map f q)`.
The two standard charts `affineChart` (containing every affine point `affinePt x = (1 : x)`) and
`inftyChart` (containing `(0 : 1)` and `affinePt x` for `IsUnit x`) cover `projLine`
Zariski-locally, also after whiskering along any ring-valued functor `g : C ⥤ CommRingCat.{u}`.

## Main definitions and results

* `TauCeti.projLineSetoid`: the equivalence relation on `B × B`, with `projLineSetoid_r`.
* `TauCeti.projLine`: the functor `CommRingCat.{u} ⥤ Type u`, with `projLine_map_mk`.
* `TauCeti.projLinePow`: the product functor `(ℙ¹)^ι : CommRingCat.{u} ⥤ Type (max u v)`, with
  `projLinePow_map_apply`.
* `TauCeti.projLine.unimodularRow`: chosen row `(1 + u * v, v)` of a point, with
  `unimodularRow_def`, `exists_sub_mul_unimodularRow_eq_one`, `exists_unit_smul_unimodularRow`,
  and `eq_and_eq_of_smul_unimodularRow_eq`.
* `TauCeti.projLine.rowDet`: the determinant of the chosen rows of two points, with `rowDet_def`,
  `rowDet_self`, `rowDet_swap`, `map_eq_map_iff` (two points agree after a ring map exactly when
  it kills their determinant), `rowDet_eq_zero_iff`, and `map_rowDet` (how a ring map rescales the
  determinant).
* `TauCeti.projLine.rowUnit`: the transition unit of `unimodularRow` along `f : B ⟶ B'`, with
  `unimodularRow_map`, `fst_unimodularRow_map`, `snd_unimodularRow_map`,
  `eq_rowUnit_of_map_unimodularRow_eq_smul`, `rowUnit_id`, `rowUnit_comp`,
  `isUnit_unimodularRow_map_fst_iff`, and `isUnit_unimodularRow_map_snd_iff`.
* `TauCeti.projLine.affinePt`: the affine point `(1 : x)`, with `affinePt_def`, `map_affinePt`,
  `affinePt_injective`, `affinePt_inj`, `exists_unit_smul_unimodularRow_affinePt`,
  `affinePt_mem_affineChart`, `mem_affineChart_iff_exists_affinePt`,
  `affinePt_mem_inftyChart_iff`, `eq_affinePt_of_snd_eq_mul` (a point with chosen row
  `(u, u * x)` is `affinePt x`), and its mapped form
  `map_eq_affinePt_of_snd_eq_mul`.
* `TauCeti.projLine.basePt`: the constant point `affinePt 0` as a natural transformation from the
  constant functor `PUnit` to `h ⋙ projLine`, with `basePt_app_apply` and its restriction
  `whiskerLeft_basePt`.
* `TauCeti.projLine.affineChart`, `TauCeti.projLine.inftyChart`: the two standard charts of
  `projLine`, with `mem_affineChart_iff`, `mem_inftyChart_iff`, and
  `exists_notMem_mem_whiskerLeft_affineChart_sup_inftyChart`.
* `TauCeti.projLine.sndInftyChart`: the points of `F × (g ⋙ projLine)` whose second coordinate
  lies in the chart at infinity, with `mem_sndInftyChart_iff`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean`
(`New.Variety.projLineSetoid`, `New.Variety.projLine`, `New.Variety.projLine.unimodularRow`,
`New.Variety.projLine.exists_unit_smul_unimodularRow`,
`New.Variety.projLine.eq_and_eq_of_smul_unimodularRow_eq`, `New.Variety.projLine.rowUnit`,
`New.Variety.projLine.unimodularRow_map`, `New.Variety.projLine.affinePt`, and
`New.Variety.projLine.affineChart`); `map_eq_map_iff` is adapted from the separatedness part of
the proof of `New.Variety.isProperOver_projLinePow` in
`grh/src/Lib/Cohomology/ProperBaseChange/Theorem.lean`. `rowDet`, `map_rowDet` and
`rowDet_eq_zero_iff` are adapted from `New.Variety.projLine.rowDet`,
`New.Variety.projLine.map_rowDet` and `New.Variety.projLine.eq_iff_unimodularRow_fst_mul_snd_eq` in
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6`, which descends from `grh-lean`; `eq_affinePt_of_snd_eq_mul` and
`map_eq_affinePt_of_snd_eq_mul` are adapted from `New.Variety.affinePt_eq_map` in the same
`ChernClass.lean`. `basePt` is adapted from `New.Variety.projLine.basePt` in that file (Apache 2.0).
-/

public section

open CategoryTheory MonoidalCategory

universe u v u' w

namespace TauCeti

/-- The equivalence relation on `B × B` whose quotient is the subpresheaf of `ℙ¹(B)` consisting of
unit classes of unimodular rows `(a, b)` with `a - u * b` a unit for some `u : B` (agreeing with
`ℙ¹(B)` over local rings and rings of stable rank 1). Each pair `(u, v)` represents the row
`(1 + u * v, v)`, and two pairs are equivalent when their rows have determinant zero. -/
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

/-- The functor `CommRingCat.{u} ⥤ Type u` sending `B` to `B × B` modulo `projLineSetoid B`
(the subpresheaf of `ℙ¹(B)` agreeing with `ℙ¹(B)` over local rings and Zariski-locally). -/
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

/-- The product functor `(ℙ¹)^ι : CommRingCat.{u} ⥤ Type (max u v)` sending a commutative ring
`B` to `ι → projLine.obj B`. -/
@[expose]
def projLinePow (ι : Type v) : CommRingCat.{u} ⥤ Type (max u v) where
  obj B := ι → projLine.obj B
  map f := TypeCat.ofHom fun q i ↦ projLine.map f (q i)

@[simp]
theorem projLinePow_map_apply (ι : Type v) {B B' : CommRingCat.{u}} (f : B ⟶ B')
    (q : ι → projLine.obj B) (i : ι) :
    (projLinePow ι).map f q i = projLine.map f (q i) :=
  (rfl)

namespace projLine

variable {B B' B'' : CommRingCat.{u}}

/-- The chosen unimodular row `(1 + u * v, v)` of a point `q ∈ projLine.obj B`. -/
noncomputable def unimodularRow (q : projLine.obj B) : B × B :=
  (1 + q.out.fst * q.out.snd, q.out.snd)

/-- Characterizing equation for `unimodularRow` in terms of the chosen quotient representative. -/
lemma unimodularRow_def (q : projLine.obj B) :
    unimodularRow q = (1 + q.out.fst * q.out.snd, q.out.snd) := (rfl)

/-- The chosen row `unimodularRow q` is unimodular: there exists `u : B` such that
`(unimodularRow q).fst - u * (unimodularRow q).snd = 1`. -/
theorem exists_sub_mul_unimodularRow_eq_one (q : projLine.obj B) :
    ∃ u : B, (unimodularRow q).fst - u * (unimodularRow q).snd = 1 :=
  ⟨q.out.fst, by dsimp [unimodularRow]; ring⟩

/-- The row `(1 + u * v, v)` of a pair `x = (u, v)` is a unit multiple of `unimodularRow ⟦x⟧`. -/
theorem exists_unit_smul_unimodularRow (x : B × B) :
    ∃ ε : Bˣ, (1 + x.fst * x.snd, x.snd) =
      ε.val • unimodularRow (Quotient.mk (projLineSetoid B) x) := by
  let y : B × B := (Quotient.mk (projLineSetoid B) x).out
  have hdet : (projLineSetoid B).r y x := Quotient.mk_out (s := projLineSetoid B) x
  rw [projLineSetoid_r] at hdet
  have hmul : (1 + (x.fst - y.fst) * x.snd) * (1 + (y.fst - x.fst) * y.snd) = 1 := by
    linear_combination (x.fst - y.fst) * hdet
  refine ⟨Units.mkOfMulEqOne _ _ hmul, ?_⟩
  ext <;> dsimp [unimodularRow, y]
  · linear_combination y.fst * hdet
  · linear_combination hdet

/-- Unit multiples of chosen unimodular rows determine both the unit and the point. -/
theorem eq_and_eq_of_smul_unimodularRow_eq {q q' : projLine.obj B} {a b : Bˣ}
    (h : a.val • unimodularRow q = b.val • unimodularRow q') : a = b ∧ q = q' := by
  have hfst : a.val * (1 + q.out.fst * q.out.snd) = b.val * (1 + q'.out.fst * q'.out.snd) := by
    simpa [unimodularRow] using congrArg Prod.fst h
  have hsnd : a.val * q.out.snd = b.val * q'.out.snd := by
    simpa [unimodularRow] using congrArg Prod.snd h
  have hrel : (projLineSetoid B).r q.out q'.out := by
    rw [projLineSetoid_r]
    apply a.mul_right_inj.mp
    linear_combination q'.out.snd * hfst - (1 + q'.out.fst * q'.out.snd) * hsnd
  obtain rfl : q = q' := Quotient.out_equiv_out.mp hrel
  exact ⟨Units.ext (by linear_combination hfst - q.out.fst * hsnd), rfl⟩

/-- The determinant `a v' - v a'` of the chosen rows `(a, v)` and `(a', v')` of two points `q`,
`q'` of the projective line. -/
noncomputable def rowDet (q q' : projLine.obj B) : B :=
  (unimodularRow q).fst * (unimodularRow q').snd - (unimodularRow q).snd * (unimodularRow q').fst

/-- Characterizing equation for `rowDet` in terms of the chosen unimodular rows. -/
lemma rowDet_def (q q' : projLine.obj B) :
    rowDet q q' = (unimodularRow q).fst * (unimodularRow q').snd -
      (unimodularRow q).snd * (unimodularRow q').fst := (rfl)

/-- The determinant of the chosen rows of a point with itself vanishes. -/
@[simp]
theorem rowDet_self (q : projLine.obj B) : rowDet q q = 0 := by
  rw [rowDet_def]
  ring

/-- Exchanging the two points negates the determinant of their chosen rows. -/
theorem rowDet_swap (q q' : projLine.obj B) : rowDet q' q = -rowDet q q' := by
  rw [rowDet_def, rowDet_def]
  ring

/-- Two points of `projLine` agree after a ring map `f` exactly when `f` kills the determinant
of their chosen unimodular rows. -/
theorem map_eq_map_iff (f : B ⟶ B') (q q' : projLine.obj B) :
    projLine.map f q = projLine.map f q' ↔ f.hom (rowDet q q') = 0 := by
  conv_lhs => rw [← Quotient.out_eq q, ← Quotient.out_eq q', projLine_map_mk, projLine_map_mk]
  refine Quotient.eq.trans ?_
  simp only [projLineSetoid_r, rowDet_def, unimodularRow_def, map_sub, map_mul, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

/-- The determinant of the chosen unimodular rows of two points of the projective line vanishes
exactly when the points are equal. -/
@[simp]
theorem rowDet_eq_zero_iff {q q' : projLine.obj B} : rowDet q q' = 0 ↔ q = q' := by
  simpa using (map_eq_map_iff (𝟙 B) q q').symm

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
    rw [projLine_map_mk, Prod.map_apply]
  have hspec : (1 + (Prod.map f.hom f.hom q.out).fst * (Prod.map f.hom f.hom q.out).snd,
      (Prod.map f.hom f.hom q.out).snd) =
      (rowUnit f q).val • unimodularRow (projLine.map f q) := by
    rw [hq]
    -- `rowUnit f q` is defined as the chosen unit from `exists_unit_smul_unimodularRow`.
    exact (exists_unit_smul_unimodularRow (Prod.map f.hom f.hom q.out)).choose_spec
  rw [← hspec]
  ext <;> simp [unimodularRow]

/-- First coordinate of `unimodularRow_map`. -/
theorem fst_unimodularRow_map (f : B ⟶ B') (q : projLine.obj B) :
    f.hom (unimodularRow q).fst = (rowUnit f q).val * (unimodularRow (projLine.map f q)).fst := by
  simpa using congrArg Prod.fst (unimodularRow_map f q)

/-- Second coordinate of `unimodularRow_map`. -/
theorem snd_unimodularRow_map (f : B ⟶ B') (q : projLine.obj B) :
    f.hom (unimodularRow q).snd = (rowUnit f q).val * (unimodularRow (projLine.map f q)).snd := by
  simpa using congrArg Prod.snd (unimodularRow_map f q)

/-- A ring map `f` sends the determinant of the rows of `q` and `q'` to the transition units of `q`
and `q'` times the determinant of the rows of the image points. -/
theorem map_rowDet (f : B ⟶ B') (q q' : projLine.obj B) :
    f.hom (rowDet q q') = (rowUnit f q).val * (rowUnit f q').val *
      rowDet (projLine.map f q) (projLine.map f q') := by
  simp only [rowDet_def, map_sub, map_mul, fst_unimodularRow_map, snd_unimodularRow_map]
  ring

/-- Uniqueness of the transition unit `rowUnit f q`. -/
theorem eq_rowUnit_of_map_unimodularRow_eq_smul {f : B ⟶ B'} {q : projLine.obj B} {ε : B'ˣ}
    (h : Prod.map f.hom f.hom (unimodularRow q) = ε.val • unimodularRow (projLine.map f q)) :
    ε = rowUnit f q :=
  (eq_and_eq_of_smul_unimodularRow_eq (h.symm.trans (unimodularRow_map f q))).left

/-- The transition unit along the identity morphism is `1`. -/
@[simp]
theorem rowUnit_id (q : projLine.obj B) : rowUnit (𝟙 B) q = 1 :=
  (eq_rowUnit_of_map_unimodularRow_eq_smul (ε := 1) (by ext <;> simp)).symm

/-- **1-cocycle identity**: the transition unit of a composite morphism `f ≫ g` is the product of
`g(rowUnit f q)` and `rowUnit g (projLine.map f q)`. -/
theorem rowUnit_comp (f : B ⟶ B') (g : B' ⟶ B'') (q : projLine.obj B) :
    rowUnit (f ≫ g) q = Units.map g.hom (rowUnit f q) * rowUnit g (projLine.map f q) := by
  symm
  refine eq_rowUnit_of_map_unimodularRow_eq_smul ?_
  have hfg : Prod.map (f ≫ g).hom (f ≫ g).hom (unimodularRow q) =
      Prod.map g.hom g.hom (Prod.map f.hom f.hom (unimodularRow q)) := by
    ext <;> simp
  rw [hfg, unimodularRow_map f]
  have hsmul : Prod.map g.hom g.hom ((rowUnit f q).val • unimodularRow (projLine.map f q)) =
      g.hom (rowUnit f q).val • Prod.map g.hom g.hom (unimodularRow (projLine.map f q)) := by
    ext <;> simp
  rw [hsmul, unimodularRow_map g]
  simp [mul_smul]

/-- The first coordinate of `unimodularRow (projLine.map f q)` is a unit iff the image of the
first coordinate of `unimodularRow q` under `f` is a unit. -/
@[simp]
theorem isUnit_unimodularRow_map_fst_iff (f : B ⟶ B') (q : projLine.obj B) :
    IsUnit (unimodularRow (projLine.map f q)).fst ↔ IsUnit (f.hom (unimodularRow q).fst) := by
  rw [fst_unimodularRow_map, (rowUnit f q).isUnit_units_mul]

/-- The second coordinate of `unimodularRow (projLine.map f q)` is a unit iff the image of the
second coordinate of `unimodularRow q` under `f` is a unit. -/
@[simp]
theorem isUnit_unimodularRow_map_snd_iff (f : B ⟶ B') (q : projLine.obj B) :
    IsUnit (unimodularRow (projLine.map f q)).snd ↔ IsUnit (f.hom (unimodularRow q).snd) := by
  rw [snd_unimodularRow_map, (rowUnit f q).isUnit_units_mul]

/-- The affine point `(1 : x)` of `projLine.obj B`, represented by `(0, x)`. -/
def affinePt (x : B) : projLine.obj B :=
  Quotient.mk (projLineSetoid B) (0, x)

/-- Characterizing equation for `affinePt` in terms of its quotient representative `(0, x)`. -/
lemma affinePt_def (x : B) : affinePt x = Quotient.mk (projLineSetoid B) (0, x) := by
  rfl

@[simp]
theorem map_affinePt (f : B ⟶ B') (x : B) : projLine.map f (affinePt x) = affinePt (f.hom x) := by
  rw [affinePt, affinePt, projLine_map_mk]
  dsimp only
  rw [map_zero]

theorem affinePt_injective : Function.Injective (affinePt (B := B)) := by
  intro x y h
  have hrel : (projLineSetoid B).r (0, x) (0, y) := Quotient.exact h
  rw [projLineSetoid_r] at hrel
  linear_combination -hrel

@[simp]
theorem affinePt_inj {x y : B} : affinePt x = affinePt y ↔ x = y :=
  affinePt_injective.eq_iff

/-- The standard affine chart of `projLine`, consisting of points whose chosen unimodular row has
a unit first coordinate. It contains every affine point `affinePt x = (1 : x)`. -/
def affineChart : Subfunctor projLine.{u} where
  obj _ := {q | IsUnit (unimodularRow q).fst}
  map f _ hq := (isUnit_unimodularRow_map_fst_iff f _).mpr (hq.map f.hom)

/-- The chart at infinity of `projLine`, consisting of points whose chosen unimodular row has a
unit second coordinate. It contains `(0 : 1)` and contains `affinePt x = (1 : x)` exactly when
`IsUnit x`. -/
def inftyChart : Subfunctor projLine.{u} where
  obj _ := {q | IsUnit (unimodularRow q).snd}
  map f _ hq := (isUnit_unimodularRow_map_snd_iff f _).mpr (hq.map f.hom)

@[simp]
lemma mem_affineChart_iff (q : projLine.obj B) :
    q ∈ affineChart.obj B ↔ IsUnit (unimodularRow q).fst :=
  Iff.rfl

@[simp]
lemma mem_inftyChart_iff (q : projLine.obj B) :
    q ∈ inftyChart.obj B ↔ IsUnit (unimodularRow q).snd :=
  Iff.rfl

/-- For a ring-valued functor `g` and a set-valued functor `F` on `C`, the points `(z, q)` of
`F × (g ⋙ projLine)` whose second coordinate `q` lies in the chart at infinity. -/
def sndInftyChart {C : Type u'} [Category.{v} C] (g : C ⥤ CommRingCat.{u})
    (F : C ⥤ Type (max u w)) :
    Subfunctor (F ⊗ (g ⋙ projLine.{u} ⋙ uliftFunctor.{w})) where
  obj _ := {p | p.2.down ∈ inftyChart.obj _}
  map f _ hp := inftyChart.map (g.map f) hp

/-- Membership in `sndInftyChart`: the second coordinate lies in the chart at infinity. -/
@[simp]
theorem mem_sndInftyChart_iff {C : Type u'} [Category.{v} C] (g : C ⥤ CommRingCat.{u})
    (F : C ⥤ Type (max u w)) {c : C}
    (p : (F ⊗ (g ⋙ projLine.{u} ⋙ uliftFunctor.{w})).obj c) :
    p ∈ (sndInftyChart g F).obj c ↔ p.2.down ∈ inftyChart.obj _ :=
  Iff.rfl

/-- The row `(1, x)` is a unit multiple of `unimodularRow (affinePt x)`. -/
theorem exists_unit_smul_unimodularRow_affinePt (x : B) :
    ∃ ε : Bˣ, (1, x) = ε.val • unimodularRow (affinePt x) := by
  simpa [affinePt] using exists_unit_smul_unimodularRow (B := B) (0, x)

/-- Every affine point `affinePt x = (1 : x)` lies in `affineChart`. -/
theorem affinePt_mem_affineChart (x : B) : affinePt x ∈ affineChart.obj B := by
  obtain ⟨ε, hε⟩ := exists_unit_smul_unimodularRow_affinePt x
  have hfst : (1 : B) = ε.val * (unimodularRow (affinePt x)).fst := by
    simpa using congrArg Prod.fst hε
  rw [mem_affineChart_iff, ← ε.isUnit_units_mul, ← hfst]
  exact isUnit_one

/-- A point of `ℙ¹` whose chosen row is `(u, u * x)` is the affine point `(1 : x)` (then `u` is a
unit, as the row is unimodular). -/
theorem eq_affinePt_of_snd_eq_mul {q : projLine.obj B} {x : B}
    (hx : (unimodularRow q).snd = (unimodularRow q).fst * x) :
    q = affinePt x := by
  have hu : IsUnit (unimodularRow q).fst := by
    obtain ⟨u, hu⟩ := exists_sub_mul_unimodularRow_eq_one q
    exact IsUnit.of_mul_eq_one (1 - u * x) (by linear_combination hu + u * hx)
  obtain ⟨ε, hε⟩ := exists_unit_smul_unimodularRow_affinePt x
  refine (eq_and_eq_of_smul_unimodularRow_eq (a := 1) (b := hu.unit * ε) ?_).2
  rw [Units.val_one, one_smul, Units.val_mul, mul_smul, ← hε]
  ext <;> simp [hx]

/-- A point of `projLine.obj B` lies in `affineChart.obj B` if and only if it is `affinePt x` for
some `x : B`. -/
theorem mem_affineChart_iff_exists_affinePt (q : projLine.obj B) :
    q ∈ affineChart.obj B ↔ ∃ x : B, affinePt x = q := by
  constructor
  · intro hq
    rw [mem_affineChart_iff] at hq
    exact ⟨hq.unit⁻¹.val * (unimodularRow q).snd,
      (eq_affinePt_of_snd_eq_mul (by rw [← mul_assoc, hq.mul_val_inv, one_mul])).symm⟩
  · rintro ⟨x, rfl⟩
    exact affinePt_mem_affineChart x

/-- An affine point `affinePt x = (1 : x)` lies in `inftyChart` iff `x` is a unit. -/
theorem affinePt_mem_inftyChart_iff (x : B) : affinePt x ∈ inftyChart.obj B ↔ IsUnit x := by
  obtain ⟨ε, hε⟩ := exists_unit_smul_unimodularRow_affinePt x
  have hsnd : x = ε.val * (unimodularRow (affinePt x)).snd := by
    simpa using congrArg Prod.snd hε
  rw [mem_inftyChart_iff, ← ε.isUnit_units_mul, ← hsnd]

/-- If `f` sends the chosen row `(u, v)` of `q` to `(f u, f u * x)`, then `projLine.map f q` is the
affine point `(1 : x)`. -/
theorem map_eq_affinePt_of_snd_eq_mul (f : B ⟶ B') {q : projLine.obj B} {x : B'}
    (hx : f.hom (unimodularRow q).snd = f.hom (unimodularRow q).fst * x) :
    projLine.map f q = affinePt x := by
  refine eq_affinePt_of_snd_eq_mul ?_
  refine (Units.mul_right_inj (rowUnit f q)).mp ?_
  rw [← mul_assoc, ← fst_unimodularRow_map, ← snd_unimodularRow_map]
  exact hx

/-- The constant base point `affinePt 0` of `projLine`, as a section of `h ⋙ projLine` for a
ring-valued functor `h : E ⥤ CommRingCat`. -/
def basePt {E : Type*} [Category* E] (h : E ⥤ CommRingCat.{u}) :
    (Functor.const E).obj PUnit.{u + 1} ⟶ h ⋙ projLine where
  app _ := TypeCat.ofHom fun _ ↦ affinePt 0
  naturality _ _ f := by
    ext
    -- both sides evaluate the constant map `_ ↦ affinePt 0`, the right one after `h.map f`
    change affinePt 0 = projLine.map (h.map f) (affinePt 0)
    exact ((map_affinePt _ _).trans (congrArg _ (map_zero _))).symm

/-- Evaluation of `TauCeti.projLine.basePt`. -/
@[simp]
theorem basePt_app_apply {E : Type*} [Category* E] (h : E ⥤ CommRingCat.{u}) (e : E)
    (x : PUnit.{u + 1}) :
    (show PUnit.{u + 1} ⟶ projLine.obj (h.obj e) from (basePt h).app e) x = affinePt 0 := by
  rfl

/-- Restricting `TauCeti.projLine.basePt` along `ψ : E' ⥤ E` gives the base point of `ψ ⋙ h`. -/
@[simp]
theorem whiskerLeft_basePt {E E' : Type*} [Category* E] [Category* E'] (ψ : E' ⥤ E)
    (h : E ⥤ CommRingCat.{u}) : ψ.whiskerLeft (basePt h) = basePt (ψ ⋙ h) := by
  ext e x
  exact (basePt_app_apply h (ψ.obj e) x).trans (basePt_app_apply (ψ ⋙ h) e x).symm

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
      obtain ⟨u, hu⟩ := exists_sub_mul_unimodularRow_eq_one q
      rw [← hu]
      exact m.sub_mem h1 (m.mul_mem_left u h2)
    · rw [Subfunctor.mem_whiskerLeft_obj_iff]
      exact Or.inr ((isUnit_unimodularRow_map_snd_iff (g.map f) q).mpr hf)
  · refine ⟨(unimodularRow q).fst, h1, fun A' f hf ↦ ?_⟩
    rw [Subfunctor.mem_whiskerLeft_obj_iff]
    exact Or.inl ((isUnit_unimodularRow_map_fst_iff (g.map f) q).mpr hf)

end projLine

end TauCeti
