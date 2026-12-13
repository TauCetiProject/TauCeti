/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order

/-!
# Cone complexes, matrices, and integral affine charts of a cycle pair

Let `D = D_1 + ⋯ + D_n` be a cycle of rational curves with self-intersection numbers
`d_i = D_i^2 ∈ ℤ`. Its cone complex `Σ(D)` (`CycleConePoint n R`) consists of the origin,
rays `ρ_i = R_{>0} v_i`, and two-dimensional cones `σ_{i, i+1}` spanned by `v_i` and `v_{i+1}`,
indexed cyclically by `i ∈ ℤ/nℤ`, equipped with the quotient topology glued from the closed cones
`σ_{i, i+1} ≅ R_{≥ 0}^2`.

For `n ≥ 3`, the closed star `chartDomain i = σ_{i-1,i} ∪ σ_{i,i+1}` and the open star
`openStar i` around each ray `v_i` carry the integral affine chart `chart d i` sending
`v_{i-1} ↦ (1, 0)`, `v_i ↦ (0, 1)`, and `v_{i+1} ↦ (-1, -d_i)`. On `openStar i`, `chart d i`
restricts to a homeomorphism `chartHomeomorph` onto the open set `chartImage d i ⊆ R^2`, and on
overlaps `openStar i ∩ openStar (i + 1) = openCone i` adjacent charts differ by the `SL(2, ℤ)`
transition matrix `[[-d_i, 1], [-1, 0]]`.

## Main declarations

* `TauCeti.LogCalabiYau.CycleConePoint`: points of the cyclic cone complex with its glued
  topology, `coneMk`, `coneMkPair`, `cone`, `openCone`, `chartDomain` (closed star), `openStar`,
  and `CycleConePoint.map`.
* `TauCeti.LogCalabiYau.transitionMatrix`, `stepMatrix`, `shearMatrix`, `cornerLowerMatrix`,
  `affineWeight`: the `SL(2, ℤ)` matrices and effective affine weights governing chart transitions,
  developing, shears, and corner blow-ups.
* `TauCeti.LogCalabiYau.chart`, `chartImage`, `chartHomeomorph`: the integral affine chart on
  `openStar i`, with transition laws `transitionMatrix_mulVec_chart` and
  `transitionMatrix_mulVec_chart_of_mem_inter`, and injectivity `injOn_chart`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1), Lemma 1.6, and Example 1.7.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

section ConeComplex

/-- Points of the cone complex of a cycle of `n` rational curves over `R` (`0 < x` coordinates on
rays and two-dimensional cones). -/
inductive CycleConePoint (n : ℕ) (R : Type*) [Zero R] [LT R] where
  | origin : CycleConePoint n R
  | ray : ZMod n → {x : R // 0 < x} → CycleConePoint n R
  | interior : ZMod n → {x : R // 0 < x} → {x : R // 0 < x} → CycleConePoint n R

namespace CycleConePoint

section Map

variable {n : ℕ} {R S : Type*} [Zero R] [LT R] [Zero S] [LT S]

/-- Functorial map on `CycleConePoint` induced by a strictly increasing zero-preserving map. -/
def map (f : R → S) (hf0 : f 0 = 0)
    (hf : ∀ {a b : R}, a < b → f a < f b) : CycleConePoint n R → CycleConePoint n S
  | .origin => .origin
  | .ray i r => .ray i ⟨f r.val, hf0 ▸ hf r.property⟩
  | .interior i a b => .interior i ⟨f a.val, hf0 ▸ hf a.property⟩ ⟨f b.val, hf0 ▸ hf b.property⟩

@[simp] theorem map_origin (f : R → S) (hf0 : f 0 = 0) (hf : ∀ {a b : R}, a < b → f a < f b) :
    map (n := n) f hf0 hf .origin = .origin := (rfl)
@[simp] theorem map_ray (f : R → S) (hf0 : f 0 = 0) (hf : ∀ {a b : R}, a < b → f a < f b)
    (i : ZMod n) (r : {x : R // 0 < x}) :
    map f hf0 hf (.ray i r) = .ray i ⟨f r.val, hf0 ▸ hf r.property⟩ := (rfl)
@[simp] theorem map_interior (f : R → S) (hf0 : f 0 = 0) (hf : ∀ {a b : R}, a < b → f a < f b)
    (i : ZMod n) (a b : {x : R // 0 < x}) :
    map f hf0 hf (.interior i a b) =
      .interior i ⟨f a.val, hf0 ▸ hf a.property⟩ ⟨f b.val, hf0 ▸ hf b.property⟩ := (rfl)

end Map

@[simp]
theorem map_id {n : ℕ} {R : Type*} [Zero R] [LT R] (p : CycleConePoint n R) :
    map (n := n) id rfl (fun h => h) p = p := by
  cases p <;> rfl

theorem map_comp {n : ℕ} {R S T : Type*} [Zero R] [LT R] [Zero S] [LT S] [Zero T] [LT T]
    (g : S → T) (hg0 : g 0 = 0) (hg : ∀ {a b : S}, a < b → g a < g b)
    (f : R → S) (hf0 : f 0 = 0) (hf : ∀ {a b : R}, a < b → f a < f b)
    (p : CycleConePoint n R) :
    map g hg0 hg (map f hf0 hf p) =
      map (g ∘ f) (by simp [hf0, hg0]) (fun h => hg (hf h)) p := by
  cases p <;> rfl

section Order

variable {n : ℕ} {R : Type*} [Zero R] [LinearOrder R]

/-- Construct a point of the `i`-th two-dimensional cone from nonnegative coordinates `(a, b)`. -/
def coneMk (i : ZMod n) (a b : R) (_ha : 0 ≤ a) (_hb : 0 ≤ b) : CycleConePoint n R :=
  if ha0 : 0 < a then
    if hb0 : 0 < b then .interior i ⟨a, ha0⟩ ⟨b, hb0⟩ else .ray i ⟨a, ha0⟩
  else
    if hb0 : 0 < b then .ray (i + 1) ⟨b, hb0⟩ else .origin

/-- Construct a point of the `i`-th cone from a pair of nonnegative coordinates in `R`. -/
def coneMkPair (i : ZMod n) (x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b}) : CycleConePoint n R :=
  coneMk i x.1.val x.2.val x.1.property x.2.property

@[simp]
theorem coneMkPair_apply (i : ZMod n) (x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b}) :
    coneMkPair i x = coneMk i x.1.val x.2.val x.1.property x.2.property := (rfl)

@[simp]
theorem coneMk_zero_zero (i : ZMod n) : coneMk i (0 : R) 0 le_rfl le_rfl = .origin := by
  simp [coneMk]

@[simp]
theorem coneMk_pos_zero (i : ZMod n) {a : R} (ha : 0 < a) :
    coneMk i a 0 ha.le le_rfl = .ray i ⟨a, ha⟩ := by simp [coneMk, ha]

@[simp]
theorem coneMk_zero_pos (i : ZMod n) {b : R} (hb : 0 < b) :
    coneMk i 0 b le_rfl hb.le = .ray (i + 1) ⟨b, hb⟩ := by simp [coneMk, hb]

@[simp]
theorem coneMk_pos_pos (i : ZMod n) {a b : R} (ha : 0 < a) (hb : 0 < b) :
    coneMk i a b ha.le hb.le = .interior i ⟨a, ha⟩ ⟨b, hb⟩ := by simp [coneMk, ha, hb]

theorem coneMk_zero_left (i : ZMod n) {b : R} (hb : 0 ≤ b) :
    coneMk i 0 b le_rfl hb = coneMk (i + 1) b 0 hb le_rfl := by
  rcases lt_or_eq_of_le hb with hb0 | rfl <;> simp [*]

/-- `CycleConePoint.map` commutes with `coneMk`. -/
@[simp]
theorem map_coneMk {S : Type*} [Zero S] [LinearOrder S]
    (f : R → S) (hf0 : f 0 = 0) (hf : ∀ {a b : R}, a < b → f a < f b)
    (hfle : ∀ {a b : R}, a ≤ b → f a ≤ f b)
    (i : ZMod n) (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    map f hf0 hf (coneMk i a b ha hb) =
      coneMk i (f a) (f b) (hf0 ▸ hfle ha) (hf0 ▸ hfle hb) := by
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [coneMk_pos_pos _ ha0 hb0, coneMk_pos_pos _ (hf0 ▸ hf ha0) (hf0 ▸ hf hb0)]
  · simp [coneMk_pos_zero _ ha0, hf0, coneMk_pos_zero _ (hf0 ▸ hf ha0)]
  · simp [coneMk_zero_pos _ hb0, hf0, coneMk_zero_pos _ (hf0 ▸ hf hb0)]
  · simp [hf0]

/-- The `i`-th closed two-dimensional cone `σ_{i, i+1}` in `CycleConePoint n R`. -/
def cone (i : ZMod n) : Set (CycleConePoint n R) := {p | ∃ a b ha hb, p = coneMk i a b ha hb}

theorem mem_cone_iff_exists_coneMk {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ cone i ↔ ∃ a b ha hb, p = coneMk i a b ha hb := (Iff.rfl)

theorem mem_cone_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ cone i ↔ p = .origin ∨ (∃ r, p = .ray i r) ∨
      (∃ r, p = .ray (i + 1) r) ∨ (∃ a b, p = .interior i a b) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl <;>
      simp [coneMk, *]
  · rintro (rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨a, b, rfl⟩)
    · exact ⟨0, 0, le_rfl, le_rfl, (coneMk_zero_zero i).symm⟩
    · exact ⟨r.val, 0, r.property.le, le_rfl, (coneMk_pos_zero i r.property).symm⟩
    · exact ⟨0, r.val, le_rfl, r.property.le, (coneMk_zero_pos i r.property).symm⟩
    · exact ⟨a.val, b.val, a.property.le, b.property.le,
        (coneMk_pos_pos i a.property b.property).symm⟩

/-- `CycleConePoint.map` maps `cone i` into `cone i`. -/
theorem map_mem_cone {S : Type*} [Zero S] [LinearOrder S]
    (f : R → S) (hf0 : f 0 = 0) (hf : ∀ {a b : R}, a < b → f a < f b)
    (hfle : ∀ {a b : R}, a ≤ b → f a ≤ f b)
    {i : ZMod n} {p : CycleConePoint n R} (hp : p ∈ cone i) :
    map f hf0 hf p ∈ cone i := by
  rcases hp with ⟨a, b, ha, hb, rfl⟩
  exact ⟨f a, f b, hf0 ▸ hfle ha, hf0 ▸ hfle hb, map_coneMk f hf0 hf hfle i a b ha hb⟩

/-- The open interior of the `i`-th two-dimensional cone `σ_{i, i+1}`. -/
def openCone (i : ZMod n) : Set (CycleConePoint n R) := {p | ∃ a b, p = .interior i a b}
@[simp] theorem mem_openCone_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ openCone i ↔ ∃ a b, p = .interior i a b := Iff.rfl
theorem openCone_subset_cone (i : ZMod n) : (openCone (R := R) i) ⊆ cone i := by
  rintro p ⟨a, b, rfl⟩; exact mem_cone_iff.mpr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩)))

/-- The closed star `σ_{i-1, i} ∪ σ_{i, i+1}` of ray `ρ_i`. -/
def chartDomain (i : ZMod n) : Set (CycleConePoint n R) := cone (i - 1) ∪ cone i
@[simp] theorem mem_chartDomain_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ chartDomain i ↔ p ∈ cone (i - 1) ∨ p ∈ cone i := Iff.rfl

/-- The open star of ray `ρ_i` in the punctured cone complex `Σ(D) \ {0}`. -/
def openStar (i : ZMod n) : Set (CycleConePoint n R) :=
  {p | (∃ r, p = .ray i r) ∨ (∃ a b, p = .interior (i - 1) a b) ∨
    (∃ a b, p = .interior i a b)}
@[simp] theorem mem_openStar_iff {i : ZMod n} {p : CycleConePoint n R} :
    p ∈ openStar i ↔ (∃ r, p = .ray i r) ∨ (∃ a b, p = .interior (i - 1) a b) ∨
      (∃ a b, p = .interior i a b) := Iff.rfl

/-- The origin never lies in `openStar i`. -/
theorem origin_notMem_openStar (i : ZMod n) : (.origin : CycleConePoint n R) ∉ openStar i := by
  rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

/-- Every point of `openStar i` lies in the closed star `chartDomain i`. -/
theorem openStar_subset_chartDomain (i : ZMod n) :
    (openStar (R := R) i) ⊆ chartDomain i := by
  rintro p (⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · exact Or.inr (mem_cone_iff.mpr (Or.inr (Or.inl ⟨r, rfl⟩)))
  · exact Or.inl (mem_cone_iff.mpr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩))))
  · exact Or.inr (mem_cone_iff.mpr (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩))))

/-- Every nonzero point of `CycleConePoint n R` belongs to some `openStar i`. -/
theorem mem_openStar_of_ne_origin {p : CycleConePoint n R} (hp : p ≠ .origin) :
    ∃ i : ZMod n, p ∈ openStar i := by
  cases p with
  | origin => exact absurd rfl hp
  | ray i r => exact ⟨i, Or.inl ⟨r, rfl⟩⟩
  | interior i a b => exact ⟨i, Or.inr (Or.inr ⟨a, b, rfl⟩)⟩

/-- For `n ≥ 3`, adjacent open stars `openStar i` and `openStar (i + 1)` intersect in
`openCone i`. -/
theorem openStar_inter_succ (hn : 3 ≤ n) (i : ZMod n) :
    (openStar (R := R) i) ∩ openStar (i + 1) = openCone i := by
  have h1 : (1 : ZMod n) ≠ 0 := by have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero
  have h2 : (2 : ZMod n) ≠ 0 := fun h => by
    have hm := (ZMod.natCast_eq_natCast_iff' 2 0 n).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hm; omega
  have hi1 : i ≠ i + 1 := fun h => h1 (by simpa using add_eq_left.mp h.symm)
  have hi2 : i - 1 ≠ i + 1 := fun h => h2 (by
    calc (2 : ZMod n) = (i + 1) - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm)
  ext p
  constructor
  · rintro ⟨hp1, hp2⟩
    rcases hp1 with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rcases hp2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact absurd (CycleConePoint.ray.inj h).1 hi1
      · cases h
      · cases h
    · rcases hp2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h
      · simp only [add_sub_cancel_right] at h
        exact absurd (CycleConePoint.interior.inj h).1
          (fun hh => h1 (by simpa using sub_eq_self.mp hh))
      · exact absurd (CycleConePoint.interior.inj h).1 hi2
    · exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨Or.inr (Or.inr ⟨a, b, rfl⟩), Or.inr (Or.inl ⟨a, b, by simp⟩)⟩

/-- Non-adjacent open stars are disjoint. -/
theorem openStar_inter_eq_empty {i j : ZMod n}
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) :
    (openStar (R := R) i) ∩ openStar j = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp1 hp2
  rcases hp1 with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases hp2 with ⟨s, hs⟩ | ⟨c, d, hs⟩ | ⟨c, d, hs⟩ <;> try (cases hs; done)
  · exact h0.symm (CycleConePoint.ray.inj hs).1
  · exact h0.symm (sub_left_inj.mp (CycleConePoint.interior.inj hs).1)
  · exact h2.symm (CycleConePoint.interior.inj hs).1
  · exact h1.symm (eq_sub_iff_add_eq.mp (CycleConePoint.interior.inj hs).1)
  · exact h0.symm (CycleConePoint.interior.inj hs).1

section Topology

variable [TopologicalSpace R]

/-- Quotient topology on `CycleConePoint n R` glued from the closed cones `coneMkPair i`. -/
instance instTopologicalSpace : TopologicalSpace (CycleConePoint n R) :=
  ⨆ i : ZMod n, TopologicalSpace.coinduced (coneMkPair i) inferInstance

theorem isOpen_iff_coneMkPair {U : Set (CycleConePoint n R)} :
    IsOpen U ↔ ∀ i : ZMod n, IsOpen (coneMkPair i ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem continuous_coneMkPair (i : ZMod n) :
    Continuous (coneMkPair (n := n) (R := R) i) :=
  continuous_iff_coinduced_le.mpr
    (le_iSup (fun j : ZMod n => TopologicalSpace.coinduced (coneMkPair (R := R) j) inferInstance) i)

theorem continuous_iff_coneMkPair {Y : Type*} [TopologicalSpace Y]
    {f : CycleConePoint n R → Y} : Continuous f ↔ ∀ i : ZMod n, Continuous (f ∘ coneMkPair i) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

omit [TopologicalSpace R] in
private theorem preimage_coneMkPair_openStar (hn : 3 ≤ n) (i j : ZMod n) :
    coneMkPair j ⁻¹' (openStar (R := R) i) =
      if j = i - 1 then {x | 0 < x.2.val}
      else if j = i then {x | 0 < x.1.val}
      else ∅ := by
  have h1 : (1 : ZMod n) ≠ 0 := by have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero
  have h2 : (2 : ZMod n) ≠ 0 := fun h => by
    have hm := (ZMod.natCast_eq_natCast_iff' 2 0 n).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hm; omega
  have hi_ne : i - 1 ≠ i := fun h => h1 (by simpa using sub_eq_self.mp h)
  have hi_succ : i ≠ i + 1 := fun h => h1 (by simpa using add_eq_left.mp h.symm)
  have hi2 : i - 1 ≠ i + 1 := fun h => h2 (by
    calc (2 : ZMod n) = (i + 1) - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm)
  ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [Set.mem_preimage, coneMkPair_apply, mem_openStar_iff]
  split_ifs with hji1 hji
  · subst hji1
    rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
    · rw [coneMk_pos_pos _ ha0 hb0]; simp [hb0]
    · rw [coneMk_pos_zero _ ha0]; simp [hi_ne]
    · rw [coneMk_zero_pos _ hb0]; simp [sub_add_cancel, hb0]
    · rw [coneMk_zero_zero]; simp
  · subst hji
    rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
    · rw [coneMk_pos_pos _ ha0 hb0]; simp [ha0]
    · rw [coneMk_pos_zero _ ha0]; simp [ha0]
    · rw [coneMk_zero_pos _ hb0]; simp [hi_succ.symm]
    · rw [coneMk_zero_zero]; simp
  · simp only [Set.mem_empty_iff_false, iff_false]
    have hsucc_ne : j + 1 ≠ i := fun h => hji1 (eq_sub_iff_add_eq.mpr h)
    rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
    · rw [coneMk_pos_pos _ ha0 hb0]; simp [hji, hji1]
    · rw [coneMk_pos_zero _ ha0]; simp [hji]
    · rw [coneMk_zero_pos _ hb0]; simp [hsucc_ne]
    · rw [coneMk_zero_zero]; simp

/-- For `n ≥ 3`, each open star `openStar i` is open in the glued cone complex topology. -/
theorem isOpen_openStar [OrderClosedTopology R] (hn : 3 ≤ n) (i : ZMod n) :
    IsOpen (openStar (R := R) i) := by
  rw [isOpen_iff_coneMkPair]
  intro j
  rw [preimage_coneMkPair_openStar hn i j]
  split_ifs
  · exact isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)
  · exact isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)
  · exact isOpen_empty

end Topology

end Order

end CycleConePoint

end ConeComplex

section Matrices

/-- Chart transition matrix `[[-k, 1], [-1, 0]] ∈ SL(2, ℤ)` from chart `i` to chart `i + 1`. -/
def transitionMatrix (k : ℤ) : SL(2, ℤ) := .mk !![-k, 1; -1, 0] (by simp [det_fin_two_of])

/-- Developing step matrix `[[0, -1], [1, -k]] ∈ SL(2, ℤ)` (the inverse of `transitionMatrix k`). -/
def stepMatrix (k : ℤ) : SL(2, ℤ) := .mk !![0, -1; 1, -k] (by simp [det_fin_two_of])

/-- Monodromy shear matrix `[[1, 0], [-1, 1]] ∈ SL(2, ℤ)` of an interior blow-up. -/
def shearMatrix : SL(2, ℤ) := .mk !![1, 0; -1, 1] (by simp [det_fin_two_of])

/-- Lower triangular corner-blowup transition matrix `[[1, 0], [1, 1]] ∈ SL(2, ℤ)`. -/
def cornerLowerMatrix : SL(2, ℤ) := .mk !![1, 0; 1, 1] (by simp [det_fin_two_of])

/-- Effective affine weight at index `i`: `d i` for `n ≠ 1`, and `d i - 2` for a one-component
nodal rational curve (`n = 1`). -/
def affineWeight {n : ℕ} (d : ZMod n → ℤ) (i : ZMod n) : ℤ :=
  if n = 1 then d i - 2 else d i

@[simp] theorem affineWeight_of_ne_one {n : ℕ} (hn : n ≠ 1) (d : ZMod n → ℤ) (i : ZMod n) :
    affineWeight d i = d i := by simp [affineWeight, hn]
@[simp] theorem affineWeight_one (d : ZMod 1 → ℤ) (i : ZMod 1) :
    affineWeight d i = d i - 2 := by simp [affineWeight]

@[simp] theorem coe_transitionMatrix (k : ℤ) :
    (transitionMatrix k : Matrix (Fin 2) (Fin 2) ℤ) = !![-k, 1; -1, 0] := (rfl)
@[simp] theorem coe_stepMatrix (k : ℤ) :
    (stepMatrix k : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -k] := (rfl)
@[simp] theorem coe_shearMatrix :
    (shearMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := (rfl)
@[simp] theorem coe_cornerLowerMatrix :
    (cornerLowerMatrix : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := (rfl)

@[simp] theorem transitionMatrix_mul_stepMatrix (k : ℤ) :
    transitionMatrix k * stepMatrix k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
@[simp] theorem stepMatrix_mul_transitionMatrix (k : ℤ) :
    stepMatrix k * transitionMatrix k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem stepMatrix_eq_inv (k : ℤ) : stepMatrix k = (transitionMatrix k)⁻¹ :=
  eq_inv_of_mul_eq_one_right (transitionMatrix_mul_stepMatrix k)
theorem transitionMatrix_eq_inv (k : ℤ) : transitionMatrix k = (stepMatrix k)⁻¹ :=
  eq_inv_of_mul_eq_one_right (stepMatrix_mul_transitionMatrix k)

/-- Corner blow-up factorisation for `stepMatrix`: splitting `(a, b)` into `(a - 1, -1, b - 1)`
preserves the developing product. -/
theorem stepMatrix_sub_one_mul_stepMatrix_neg_one_mul_stepMatrix_sub_one (a b : ℤ) :
    stepMatrix (a - 1) * stepMatrix (-1) * stepMatrix (b - 1) = stepMatrix a * stepMatrix b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Lowering `k` by `1` multiplies `stepMatrix k` on the left by `shearMatrix`. -/
theorem stepMatrix_sub_one (k : ℤ) : stepMatrix (k - 1) = shearMatrix * stepMatrix k := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

@[simp] theorem cornerLowerMatrix_mul_shearMatrix : cornerLowerMatrix * shearMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem cornerLowerMatrix_inv : cornerLowerMatrix⁻¹ = shearMatrix :=
  inv_eq_of_mul_eq_one_right cornerLowerMatrix_mul_shearMatrix

/-- Corner blow-up of a self-nodal curve (`n = 1`): blowing up the node replaces `a - 2` by
`(a - 4, -1)`, whose developing product is conjugate to `stepMatrix (a - 2)`. -/
theorem cornerLowerMatrix_mul_stepMatrix_sub_four_mul_stepMatrix_neg_one (a : ℤ) :
    cornerLowerMatrix * (stepMatrix (a - 4) * stepMatrix (-1)) * cornerLowerMatrix⁻¹ =
      stepMatrix (a - 2) := by
  rw [cornerLowerMatrix_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Action of `shearMatrix` on column vectors. -/
theorem shearMatrix_mulVec {R : Type*} [CommRing R] (m : Fin 2 → R) :
    ((shearMatrix : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ m = ![m 0, m 1 - m 0] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- `shearMatrix` is nontrivial. -/
theorem shearMatrix_ne_one : shearMatrix ≠ 1 := by
  intro h; have := congrArg (fun M : SL(2, ℤ) => M 1 0) h; simp at this

end Matrices

section Charts

/-- The integral affine chart `ψ_i : chartDomain i → R^2` associated to self-intersections
`d : ZMod n → ℤ`. -/
noncomputable def chart {n : ℕ} {R : Type*} [CommRing R] [LT R]
    (d : ZMod n → ℤ) (i : ZMod n) : CycleConePoint n R → (Fin 2 → R)
  | .origin => 0
  | .ray j r =>
    if j = i - 1 then ![r.val, 0]
    else if j = i then ![0, r.val]
    else if j = i + 1 then ![-r.val, -(d i : R) * r.val]
    else 0
  | .interior j a b =>
    if j = i - 1 then ![a.val, b.val]
    else if j = i then ![-b.val, a.val - (d i : R) * b.val]
    else 0

/-- The open image of `openStar i` under `chart d i` in `R^2`. -/
def chartImage {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (d : ZMod n → ℤ) (i : ZMod n) : Set (Fin 2 → R) :=
  {v | (d i : R) * min 0 (v 0) < v 1}

section ChartEval

variable {n : ℕ} {R : Type*} [CommRing R] [LT R]

@[simp] theorem chart_origin (d : ZMod n → ℤ) (i : ZMod n) : chart (R := R) d i .origin = 0 := (rfl)
@[simp] theorem chart_ray_pred (d : ZMod n → ℤ) (i : ZMod n) (r : {x : R // 0 < x}) :
    chart d i (.ray (i - 1) r) = ![r.val, 0] := by simp [chart]

@[simp] theorem chart_ray_self (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (r : {x : R // 0 < x}) : chart d i (.ray i r) = ![0, r.val] := by
  have h1 : (1 : ZMod n) ≠ 0 := by have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero
  have hne : i ≠ i - 1 := fun h => h1 (by simpa using sub_eq_self.mp h.symm)
  simp [chart, hne]

@[simp] theorem chart_ray_succ (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (r : {x : R // 0 < x}) : chart d i (.ray (i + 1) r) = ![-r.val, -(d i : R) * r.val] := by
  have h1 : (1 : ZMod n) ≠ 0 := by have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero
  have h2 : (2 : ZMod n) ≠ 0 := fun h => by
    have hm := (ZMod.natCast_eq_natCast_iff' 2 0 n).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hm; omega
  have hne1 : i + 1 ≠ i - 1 := fun h => h2 (by
    calc (2 : ZMod n) = (i + 1) - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h)
  have hne2 : i + 1 ≠ i := fun h => h1 (by simpa using add_eq_left.mp h)
  simp [chart, hne1, hne2]

@[simp] theorem chart_interior_pred (d : ZMod n → ℤ) (i : ZMod n) (a b : {x : R // 0 < x}) :
    chart d i (.interior (i - 1) a b) = ![a.val, b.val] := by simp [chart]

@[simp] theorem chart_interior_self (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (a b : {x : R // 0 < x}) :
    chart d i (.interior i a b) = ![-b.val, a.val - (d i : R) * b.val] := by
  have h1 : (1 : ZMod n) ≠ 0 := by have : Fact (1 < n) := ⟨by omega⟩; exact one_ne_zero
  have hne : i ≠ i - 1 := fun h => h1 (by simpa using sub_eq_self.mp h.symm)
  simp [chart, hne]

end ChartEval

section ChartProps

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
/-- Value of `chart d i` on the preceding cone `cone (i - 1)`. -/
theorem chart_coneMk_pred (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d i (CycleConePoint.coneMk (i - 1) a b ha hb) = ![a, b] := by
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0]
  · simp [CycleConePoint.coneMk_zero_pos _ hb0, sub_add_cancel, chart_ray_self hn]
  · ext t; fin_cases t <;> simp

omit [IsStrictOrderedRing R] in
/-- Value of `chart d (i + 1)` on `cone i`. -/
theorem chart_succ_coneMk (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d (i + 1) (CycleConePoint.coneMk i a b ha hb) = ![a, b] := by
  simpa only [add_sub_cancel_right] using chart_coneMk_pred hn d (i + 1) ha hb

omit [IsStrictOrderedRing R] in
/-- Value of `chart d i` on the cone `cone i`. -/
theorem chart_coneMk_self (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) {a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    chart d i (CycleConePoint.coneMk i a b ha hb) = ![-b, a - (d i : R) * b] := by
  rcases lt_or_eq_of_le ha with ha0 | rfl <;> rcases lt_or_eq_of_le hb with hb0 | rfl
  · simp [CycleConePoint.coneMk_pos_pos _ ha0 hb0, chart_interior_self hn]
  · simp [CycleConePoint.coneMk_pos_zero _ ha0, chart_ray_self hn]
  · simp [CycleConePoint.coneMk_zero_pos _ hb0, chart_ray_succ hn]
  · ext t; fin_cases t <;> simp

/-- The wall relation `v_{i-1} + v_{i+1} = -d_i v_i` in the chart `chart d i`. -/
theorem chart_ray_add_chart_ray (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    chart d i (CycleConePoint.ray (i - 1) ⟨1, one_pos⟩ : CycleConePoint n R) +
        chart d i (CycleConePoint.ray (i + 1) ⟨1, one_pos⟩ : CycleConePoint n R) =
      (-(d i : R)) • chart d i (CycleConePoint.ray i ⟨1, one_pos⟩ : CycleConePoint n R) := by
  rw [chart_ray_pred, chart_ray_succ hn, chart_ray_self hn]
  ext t; fin_cases t <;> simp

omit [IsStrictOrderedRing R] in
/-- On overlaps `cone i`, adjacent charts differ by `transitionMatrix (d i) ∈ SL(2, ℤ)`. -/
theorem transitionMatrix_mulVec_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∈ CycleConePoint.cone i) :
    ((transitionMatrix (d i) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p =
      chart d (i + 1) p := by
  rcases hp with ⟨a, b, ha, hb, rfl⟩
  rw [chart_coneMk_self hn d i ha hb, chart_succ_coneMk hn d i ha hb]
  ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit [IsStrictOrderedRing R] in
/-- On the open-star overlap `openStar i ∩ openStar (i + 1)`, adjacent charts differ by
`transitionMatrix (d i)`. -/
theorem transitionMatrix_mulVec_chart_of_mem_inter (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R}
    (hp : p ∈ CycleConePoint.openStar i ∩ CycleConePoint.openStar (i + 1)) :
    ((transitionMatrix (d i) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p =
      chart d (i + 1) p := by
  rw [CycleConePoint.openStar_inter_succ hn i] at hp
  exact transitionMatrix_mulVec_chart hn d i (CycleConePoint.openCone_subset_cone i hp)

omit [IsStrictOrderedRing R] in
/-- On the open-star overlap `openStar i ∩ openStar (i - 1)`, charts differ by
`stepMatrix (d (i - 1))`. -/
theorem stepMatrix_mulVec_chart_of_mem_inter (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R}
    (hp : p ∈ CycleConePoint.openStar i ∩ CycleConePoint.openStar (i - 1)) :
    ((stepMatrix (d (i - 1)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p =
      chart d (i - 1) p := by
  have hp' : p ∈ CycleConePoint.openStar (i - 1) ∩ CycleConePoint.openStar ((i - 1) + 1) := by
    simpa [sub_add_cancel] using hp.symm
  have htr := transitionMatrix_mulVec_chart_of_mem_inter hn d (i - 1) hp'
  simp only [sub_add_cancel] at htr
  calc ((stepMatrix (d (i - 1)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i p
      = ((stepMatrix (d (i - 1)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
          (((transitionMatrix (d (i - 1)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
            chart d (i - 1) p) := by rw [htr]
    _ = chart d (i - 1) p := by
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul,
          stepMatrix_mul_transitionMatrix, map_one, Matrix.SpecialLinearGroup.coe_one,
          Matrix.one_mulVec]

/-- Each chart `chart d i` is injective on the closed star `chartDomain i`. -/
theorem injOn_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    Set.InjOn (chart (R := R) d i) (CycleConePoint.chartDomain i) := by
  have hcross {a₁ b₁ a₂ b₂ : R} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
      (heq : chart d i (CycleConePoint.coneMk (i - 1) a₁ b₁ ha₁ hb₁) =
        chart d i (CycleConePoint.coneMk i a₂ b₂ ha₂ hb₂)) :
      CycleConePoint.coneMk (i - 1) a₁ b₁ ha₁ hb₁ = CycleConePoint.coneMk i a₂ b₂ ha₂ hb₂ := by
    rw [chart_coneMk_pred hn d i ha₁ hb₁, chart_coneMk_self hn d i ha₂ hb₂] at heq
    have h0 : a₁ = -b₂ := by simpa using congrFun heq 0
    have ha1 : a₁ = 0 := by linarith
    have hb2 : b₂ = 0 := by linarith
    have h1' : b₁ = a₂ := by simpa [ha1, hb2] using congrFun heq 1
    subst ha1 hb2 h1'
    exact (CycleConePoint.coneMk_zero_left (i - 1) hb₁).trans (by simp [sub_add_cancel])
  intro p hp q hq heq
  rcases hp with ⟨a₁, b₁, ha₁, hb₁, rfl⟩ | ⟨a₁, b₁, ha₁, hb₁, rfl⟩ <;>
    rcases hq with ⟨a₂, b₂, ha₂, hb₂, rfl⟩ | ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  · rw [chart_coneMk_pred hn d i ha₁ hb₁, chart_coneMk_pred hn d i ha₂ hb₂] at heq
    have ha : a₁ = a₂ := by simpa using congrFun heq 0
    have hb : b₁ = b₂ := by simpa using congrFun heq 1
    subst ha hb; rfl
  · exact hcross ha₁ hb₁ ha₂ hb₂ heq
  · exact (hcross ha₂ hb₂ ha₁ hb₁ heq.symm).symm
  · rw [chart_coneMk_self hn d i ha₁ hb₁, chart_coneMk_self hn d i ha₂ hb₂] at heq
    have hb : b₁ = b₂ := neg_inj.mp (by simpa using congrFun heq 0); subst hb
    have ha : a₁ = a₂ := by
      have h1' : a₁ - (d i : R) * b₁ = a₂ - (d i : R) * b₁ := by simpa using congrFun heq 1
      linarith
    subst ha; rfl

/-- `chart d i` maps `openStar i` into `chartImage d i`. -/
theorem chart_mem_chartImage (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∈ CycleConePoint.openStar i) :
    chart d i p ∈ chartImage d i := by
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · simp [chartImage, chart_ray_self hn, r.property]
  · simp [chartImage, min_eq_left a.property.le, b.property]
  · simp only [chartImage, chart_interior_self hn, Set.mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [min_eq_right (neg_nonpos.mpr b.property.le)]
    linarith [a.property]

section Topology

omit [IsStrictOrderedRing R] in
/-- The chart image `chartImage d i` is open in `R^2`. -/
theorem isOpen_chartImage [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]
    (d : ZMod n → ℤ) (i : ZMod n) :
    IsOpen (chartImage (R := R) d i) := by
  rw [show chartImage (R := R) d i = ({v : Fin 2 → R | 0 < v 0 ∧ 0 < v 1} ∪
      {v : Fin 2 → R | v 0 < 0 ∧ (d i : R) * v 0 < v 1}) ∪
      {v : Fin 2 → R | 0 < v 1 ∧ (d i : R) * v 0 < v 1} by
    ext v; simp only [chartImage, Set.mem_ofPred_eq, Set.mem_union]
    rcases lt_trichotomy (v 0) 0 with h0 | h0 | h0
    · rw [min_eq_right h0.le]; refine ⟨fun h => Or.inl (Or.inr ⟨h0, h⟩), fun h => ?_⟩
      rcases h with (⟨hp, _⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> first | exact absurd hp (lt_asymm h0) | exact h
    · simp only [h0, min_self, mul_zero]; refine ⟨fun h => Or.inr ⟨h, h⟩, fun h => ?_⟩
      rcases h with (⟨hp, _⟩ | ⟨hn, _⟩) | ⟨h, _⟩ <;>
        first | exact absurd hp (lt_irrefl 0) | exact absurd hn (lt_irrefl 0) | exact h
    · rw [min_eq_left h0.le, mul_zero]; refine ⟨fun h => Or.inl (Or.inl ⟨h0, h⟩), fun h => ?_⟩
      rcases h with (⟨_, h⟩ | ⟨hn, _⟩) | ⟨h, _⟩ <;> first | exact absurd hn (lt_asymm h0) | exact h]
  have h0 : Continuous (fun v : Fin 2 → R => v 0) := continuous_apply 0
  have h1 : Continuous (fun v : Fin 2 → R => v 1) := continuous_apply 1
  have hm : Continuous (fun v : Fin 2 → R => (d i : R) * v 0) := continuous_const.mul h0
  exact ((isOpen_lt continuous_const h0).inter (isOpen_lt continuous_const h1)).union
    ((isOpen_lt h0 continuous_const).inter (isOpen_lt hm h1)) |>.union
    ((isOpen_lt continuous_const h1).inter (isOpen_lt hm h1))

private noncomputable def chartInv {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (d : ZMod n → ℤ) (i : ZMod n) (v : chartImage (R := R) d i) :
    CycleConePoint n R :=
  if hpos : 0 < v.val 0 then
    have h1 : 0 < v.val 1 := by
      simpa [chartImage, min_eq_left hpos.le] using v.property
    .interior (i - 1) ⟨v.val 0, hpos⟩ ⟨v.val 1, h1⟩
  else if hz : v.val 0 = 0 then
    have h1 : 0 < v.val 1 := by simpa [chartImage, hz] using v.property
    .ray i ⟨v.val 1, h1⟩
  else
    have hneg : 0 < -v.val 0 := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hz)
    have h1 : 0 < v.val 1 - (d i : R) * v.val 0 := by
      have hv := v.property
      simp only [chartImage, Set.mem_ofPred_eq, min_eq_right (not_lt.mp hpos)] at hv
      exact sub_pos.mpr hv
    .interior i ⟨v.val 1 - (d i : R) * v.val 0, h1⟩ ⟨-v.val 0, hneg⟩

private lemma chartInv_mem_openStar (d : ZMod n → ℤ) (i : ZMod n) (v : chartImage (R := R) d i) :
    chartInv d i v ∈ CycleConePoint.openStar i := by
  dsimp only [chartInv]; split_ifs
  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)

private lemma chart_chartInv (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (v : chartImage (R := R) d i) : chart d i (chartInv d i v) = v.val := by
  dsimp only [chartInv]; split_ifs with hpos hz
  · ext t; fin_cases t <;> simp
  · ext t; fin_cases t <;> simp [chart_ray_self hn, hz]
  · ext t; fin_cases t <;> simp [chart_interior_self hn]

private lemma chartInv_chart (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    {p : CycleConePoint n R} (hp : p ∈ CycleConePoint.openStar i) :
    chartInv d i ⟨chart d i p, chart_mem_chartImage hn d i hp⟩ = p :=
  injOn_chart hn d i (CycleConePoint.openStar_subset_chartDomain i (chartInv_mem_openStar d i _))
    (CycleConePoint.openStar_subset_chartDomain i hp) (chart_chartInv hn d i _)

private lemma chartInv_eq_ite (d : ZMod n → ℤ) (i : ZMod n) (v : chartImage (R := R) d i) :
    chartInv (R := R) d i v = if 0 ≤ v.val 0 then
      CycleConePoint.coneMkPair (i - 1)
        (⟨max (v.val 0) 0, le_max_right _ _⟩, ⟨max (v.val 1) 0, le_max_right _ _⟩)
    else
      CycleConePoint.coneMkPair i
        (⟨max (v.val 1 - (d i : R) * v.val 0) 0, le_max_right _ _⟩,
         ⟨max (-v.val 0) 0, le_max_right _ _⟩) := by
  dsimp only [chartInv, CycleConePoint.coneMkPair_apply]
  rcases lt_trichotomy (v.val 0) 0 with hneg | hz | hpos
  · have hv := v.property
    simp only [chartImage, Set.mem_ofPred_eq, min_eq_right hneg.le] at hv
    have h1 : 0 < v.val 1 - (d i : R) * v.val 0 := sub_pos.mpr hv
    simp only [not_lt.mpr hneg.le, ↓reduceDIte, hneg.ne, not_le.mpr hneg, ↓reduceIte,
      max_eq_left h1.le, max_eq_left (neg_pos.mpr hneg).le]
    exact (CycleConePoint.coneMk_pos_pos _ h1 (neg_pos.mpr hneg)).symm
  · have h1 : 0 < v.val 1 := by simpa [chartImage, hz] using v.property
    simp only [hz, lt_irrefl, ↓reduceDIte, le_refl, ↓reduceIte, max_self, max_eq_left h1.le,
      CycleConePoint.coneMkPair_apply]
    rw [CycleConePoint.coneMk_zero_pos _ h1, sub_add_cancel]
  · have h1 : 0 < v.val 1 := by simpa [chartImage, min_eq_left hpos.le] using v.property
    simp only [hpos, ↓reduceDIte, hpos.le, ↓reduceIte, max_eq_left hpos.le, max_eq_left h1.le]
    exact (CycleConePoint.coneMk_pos_pos _ hpos h1).symm

private lemma continuous_chartInv_val [TopologicalSpace R] [OrderClosedTopology R]
    [IsTopologicalRing R] (d : ZMod n → ℤ) (i : ZMod n) :
    Continuous (chartInv (R := R) d i) := by
  have h0 : Continuous (fun v : chartImage (R := R) d i => v.val 0) :=
    (continuous_apply 0).comp continuous_subtypeVal
  have h1 : Continuous (fun v : chartImage (R := R) d i => v.val 1) :=
    (continuous_apply 1).comp continuous_subtypeVal
  let f₁ : chartImage (R := R) d i → CycleConePoint n R := fun v => CycleConePoint.coneMkPair
    (i - 1) (⟨max (v.val 0) 0, le_max_right _ _⟩, ⟨max (v.val 1) 0, le_max_right _ _⟩)
  let f₂ : chartImage (R := R) d i → CycleConePoint n R := fun v => CycleConePoint.coneMkPair i
    (⟨max (v.val 1 - (d i : R) * v.val 0) 0, le_max_right _ _⟩,
     ⟨max (-v.val 0) 0, le_max_right _ _⟩)
  have hf₁ : Continuous f₁ := (CycleConePoint.continuous_coneMkPair (i - 1)).comp
    (Continuous.prodMk ((h0.max continuous_const).subtype_mk _)
      ((h1.max continuous_const).subtype_mk _))
  have hf₂ : Continuous f₂ := (CycleConePoint.continuous_coneMkPair i).comp
    (Continuous.prodMk (((h1.sub (continuous_const.mul h0)).max continuous_const).subtype_mk _)
      ((h0.neg.max continuous_const).subtype_mk _))
  rw [show chartInv (R := R) d i = fun v => if 0 ≤ v.val 0 then f₁ v else f₂ v from
    funext (chartInv_eq_ite d i)]
  refine continuous_if_le continuous_const h0 hf₁.continuousOn hf₂.continuousOn fun v hv => ?_
  have hp1 : 0 < v.val 1 := by simpa [chartImage, hv.symm] using v.property
  simp only [f₁, f₂, hv.symm, mul_zero, sub_zero, neg_zero, max_self, max_eq_left hp1.le,
    CycleConePoint.coneMkPair_apply]
  rw [CycleConePoint.coneMk_zero_pos _ hp1, sub_add_cancel, CycleConePoint.coneMk_pos_zero _ hp1]

omit [IsStrictOrderedRing R] in
private lemma preimage_coneMkPair_chart_preimage (hn : 3 ≤ n) (d : ZMod n → ℤ) (i j : ZMod n)
    (U' : Set (Fin 2 → R)) :
    CycleConePoint.coneMkPair j ⁻¹' (CycleConePoint.openStar i ∩ chart d i ⁻¹' U') =
      if j = i - 1 then
        {x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} | 0 < x.2.val ∧ ![x.1.val, x.2.val] ∈ U'}
      else if j = i then
        {x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} |
          0 < x.1.val ∧ ![-x.2.val, x.1.val - (d i : R) * x.2.val] ∈ U'}
      else ∅ := by
  ext x
  rw [Set.mem_preimage, Set.mem_inter_iff, ← Set.mem_preimage,
    CycleConePoint.preimage_coneMkPair_openStar hn i j]
  split_ifs with hji1 hji
  · simp [hji1, chart_coneMk_pred hn d i x.1.property x.2.property]
  · simp [hji, chart_coneMk_self hn d i x.1.property x.2.property]
  · simp

/-- On the open star `openStar i`, `chart d i` restricts to a homeomorphism onto the open subset
`chartImage d i ⊆ R^2`. -/
noncomputable def chartHomeomorph [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]
    (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n) :
    CycleConePoint.openStar (R := R) i ≃ₜ chartImage (R := R) d i where
  toFun p := ⟨chart d i p.val, chart_mem_chartImage hn d i p.property⟩
  invFun v := ⟨chartInv d i v, chartInv_mem_openStar d i v⟩
  left_inv p := Subtype.ext (chartInv_chart hn d i p.property)
  right_inv v := Subtype.ext (chart_chartInv hn d i v)
  continuous_toFun := by
    rw [continuous_def]; intro U hU
    rcases isOpen_induced_iff.mp hU with ⟨U', hU', rfl⟩
    have hOpen : IsOpen (CycleConePoint.openStar (R := R) i ∩ chart d i ⁻¹' U') := by
      rw [CycleConePoint.isOpen_iff_coneMkPair]; intro j
      rw [preimage_coneMkPair_chart_preimage hn d i j U']
      have hfst : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.1.val) :=
        continuous_subtypeVal.comp continuous_fst
      have hsnd : Continuous (fun x : {a : R // 0 ≤ a} × {b : R // 0 ≤ b} => x.2.val) :=
        continuous_subtypeVal.comp continuous_snd
      split_ifs
      · exact (isOpen_lt continuous_const hsnd).inter
          (hU'.preimage (continuous_pi fun t => by fin_cases t <;> [exact hfst; exact hsnd]))
      · exact (isOpen_lt continuous_const hfst).inter (hU'.preimage
          (continuous_pi fun t => by
            fin_cases t <;> [exact hsnd.neg; exact hfst.sub (continuous_const.mul hsnd)]))
      · exact isOpen_empty
    exact isOpen_induced_iff.mpr ⟨_, hOpen, by ext p; simp⟩
  continuous_invFun := Continuous.subtype_mk (continuous_chartInv_val d i) _

@[simp] theorem chartHomeomorph_apply [TopologicalSpace R] [OrderClosedTopology R]
    [IsTopologicalRing R] (hn : 3 ≤ n) (d : ZMod n → ℤ) (i : ZMod n)
    (p : CycleConePoint.openStar (R := R) i) : (chartHomeomorph hn d i p).val = chart d i p.val :=
  (rfl)

end Topology

end ChartProps

/-- Functoriality of `chart` under strictly increasing ring homomorphisms. -/
theorem chart_map {n : ℕ} {R S : Type*} [CommRing R] [LT R] [CommRing S] [LT S]
    (f : R →+* S) (hf : ∀ {a b : R}, a < b → f a < f b) (d : ZMod n → ℤ) (i : ZMod n)
    (p : CycleConePoint n R) :
    chart d i (p.map f (map_zero f) hf) = f ∘ chart d i p := by
  cases p with
  | origin => ext t; simp [CycleConePoint.map, chart]
  | ray j r =>
    ext t; dsimp only [CycleConePoint.map, chart, Function.comp_apply]
    split_ifs <;> fin_cases t <;> simp
  | interior j a b =>
    ext t; dsimp only [CycleConePoint.map, chart, Function.comp_apply]
    split_ifs <;> fin_cases t <;> simp

end Charts

end TauCeti.LogCalabiYau
