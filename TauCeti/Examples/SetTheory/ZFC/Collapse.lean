/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.ZFC.Class.Collapse
import TauCeti.SetTheory.Cardinal.Arithmetic
import TauCeti.SetTheory.ZFC.HereditarilyLT

/-!
# Examples: the transitive collapse

* The collapse of the order of the ordinals has the class of all ordinals as its range, so the
  collapse of a relation on a large type need not have a set as its range.
* Extensionality is needed for injectivity: the empty relation on `ℕ` is well-founded and set-like,
  and its collapse is constant.
* Well-foundedness is needed for existence: the relation on `ℕ` whose only predecessor of `x` is
  `x + 1` is extensional and set-like, and no map `g` to sets satisfies `g x = {g (x + 1)}`.
* For `X = {∅, {{∅}}}`, no element has a member in `X`, so membership on `X` is not extensional
  and its collapse is constant with value `∅`.
* For `X = {∅, {∅, {∅}}}`, membership on `X` is extensional, the collapse sends `{∅, {∅}}` to
  `{∅}`, and its range is the ordinal `2`.
* `card (H_ ℵ₁) = 2 ^ ℵ₀` and `card (H_ ℵ₀) = ℵ₀`.
-/

public section

universe u

open Cardinal
open scoped ZFSet

namespace TauCeti.Examples.Collapse

/-- The range of the collapse of the order of the ordinals is the class of all ordinals. -/
example : Set.range (WellFounded.collapse.{u} fun a b : Ordinal.{u} ↦ a < b) =
    {x : ZFSet.{u} | x.IsOrdinal} := by
  rw [WellFounded.collapse_lt_eq_toZFSet]
  exact Set.ext fun x ↦ ZFSet.isOrdinal_iff_mem_range_toZFSet.symm

/-- The empty relation on `ℕ` is well-founded. -/
local instance wellFounded_emptyRelation : WellFounded (emptyRelation : ℕ → ℕ → Prop) :=
  emptyWf.wf

/-- The collapse of the empty relation on `ℕ` is constant with value `∅`. -/
example (n : ℕ) : WellFounded.collapse.{u} (emptyRelation : ℕ → ℕ → Prop) n = ∅ := by
  simp [ZFSet.eq_empty, emptyRelation]

/-- The empty relation on `ℕ` is not extensional. -/
example : ¬∀ x y : ℕ, (∀ z, emptyRelation z x ↔ emptyRelation z y) → x = y :=
  fun h ↦ zero_ne_one (h 0 1 fun _ ↦ Iff.rfl)

/-- The relation `y = x + 1` on `ℕ` is extensional. -/
example (x y : ℕ) (h : ∀ z, z = x + 1 ↔ z = y + 1) : x = y := by
  simpa using h (x + 1)

/-- No map to sets collapses the relation `y = x + 1` on `ℕ`, which is not well-founded: its values
would form an infinite descending sequence for membership. -/
example : ¬∃ g : ℕ → ZFSet.{u}, ∀ x, g x = {g (x + 1)} := by
  rintro ⟨g, hg⟩
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := fun x y : ZFSet.{u} ↦ x ∈ y) g
  exact hn (by rw [hg n]; exact ZFSet.mem_singleton.2 rfl)

/-- For `X = {∅, {{∅}}}`, neither element has a member in `X`. -/
private theorem notMem_pair_empty_singleton_singleton {x y : ({∅, {{∅}}} : ZFClass.{u})} :
    (y : ZFSet.{u}) ∉ (x : ZFSet.{u}) := by
  intro h
  rcases x.property with hx | hx <;> rcases y.property with hy | hy
  · simp [hx] at h
  · simp [hx] at h
  · rw [hx, hy, ZFSet.mem_singleton] at h
    exact ZFSet.singleton_ne_empty ∅ h.symm
  · rw [hx, hy, ZFSet.mem_singleton] at h
    exact ZFSet.ne_singleton_self {∅} h.symm

/-- For `X = {∅, {{∅}}}`, membership on `X` is not extensional. -/
example :
    let X : ZFClass.{u} := {∅, {{∅}}}
    ¬∀ x y : X, (∀ z : X, (z : ZFSet.{u}) ∈ (x : ZFSet.{u}) ↔
      (z : ZFSet.{u}) ∈ (y : ZFSet.{u})) → x = y := by
  intro X h
  have heq := congrArg Subtype.val <|
    h ⟨∅, Or.inl rfl⟩ ⟨{{∅}}, Or.inr rfl⟩ fun z ↦
      ⟨fun hz ↦ (notMem_pair_empty_singleton_singleton hz).elim,
        fun hz ↦ (notMem_pair_empty_singleton_singleton hz).elim⟩
  exact ZFSet.singleton_ne_empty {∅} heq.symm

/-- For `X = {∅, {{∅}}}`, the collapsing map is constant with value `∅`. -/
example :
    let X : ZFClass.{u} := {∅, {{∅}}}
    ∀ x : X, X.collapse x = ∅ := by
  intro X x
  ext z
  rw [ZFClass.mem_collapse]
  simp only [ZFSet.notMem_empty, iff_false, not_exists, not_and]
  exact fun _ hyx _ ↦ notMem_pair_empty_singleton_singleton hyx

/-- For `X = {∅, {∅, {∅}}}`, membership on `X` is extensional, the collapse sends `{∅, {∅}}` to
`{∅}`, and its range is the von Neumann ordinal `2`. -/
example :
    let X : ZFClass.{u} := {∅, {∅, {∅}}}
    (∀ x y : X, (∀ z : X, (z : ZFSet.{u}) ∈ (x : ZFSet.{u}) ↔
      (z : ZFSet.{u}) ∈ (y : ZFSet.{u})) → x = y) ∧
    X.collapse ⟨{∅, {∅}}, Or.inr rfl⟩ = {∅} ∧
    Set.range X.collapse = ((2 : Ordinal.{u}).toZFSet : Set ZFSet.{u}) := by
  intro X
  have hmem0 : (∅ : ZFSet.{u}) ∈ ({∅, {∅}} : ZFSet.{u}) := by simp
  have hcol0 : X.collapse ⟨∅, Or.inl rfl⟩ = ∅ := by
    ext z
    simp [ZFClass.mem_collapse]
  have hcol1 : X.collapse ⟨{∅, {∅}}, Or.inr rfl⟩ = {∅} := by
    ext z
    rw [ZFClass.mem_collapse, ZFSet.mem_singleton]
    constructor
    · rintro ⟨⟨y, hyX⟩, hy, rfl⟩
      rcases hyX with rfl | rfl
      · exact hcol0
      · exact (ZFSet.mem_irrefl _ hy).elim
    · rintro rfl
      exact ⟨⟨∅, Or.inl rfl⟩, hmem0, hcol0⟩
  refine ⟨?_, hcol1, ?_⟩
  · intro x y hxy
    rcases x with ⟨x, hx | hx⟩ <;> rcases y with ⟨y, hy | hy⟩
    · exact Subtype.ext (hx.trans hy.symm)
    · exfalso
      have := (hxy ⟨∅, Or.inl rfl⟩).2 (by simp [Set.mem_singleton_iff.1 hy])
      simp [hx] at this
    · exfalso
      have := (hxy ⟨∅, Or.inl rfl⟩).1 (by simp [Set.mem_singleton_iff.1 hx])
      simp [hy] at this
    · exact Subtype.ext ((Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm)
  · have htwo : (2 : Ordinal.{u}).toZFSet = {∅, {∅}} := by
      have h : (2 : Ordinal.{u}) = (0 + 1) + 1 := by rw [zero_add, one_add_one_eq_two]
      rw [h, Ordinal.toZFSet_add_one, Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      ext z
      simp [or_comm]
    ext z
    rw [htwo]
    constructor
    · rintro ⟨⟨x, rfl | rfl⟩, rfl⟩
      · simp [hcol0]
      · simp [hcol1]
    · intro hz
      simp only [SetLike.mem_coe, ZFSet.mem_pair] at hz
      rcases hz with rfl | rfl
      · exact ⟨⟨∅, Or.inl rfl⟩, hcol0⟩
      · exact ⟨⟨{∅, {∅}}, Or.inr rfl⟩, hcol1⟩

/-- The cardinality of `H_ ℵ₁` is `2 ^ ℵ₀`. -/
example : ZFSet.card (H_ ℵ₁ : ZFSet.{u}) = 2 ^ ℵ₀ := by
  rw [← Cardinal.succ_aleph0, ZFSet.card_hereditarilyLT_succ le_rfl]

/-- The cardinality of `H_ ℵ₀` is `ℵ₀`. -/
example : ZFSet.card (H_ ℵ₀ : ZFSet.{u}) = ℵ₀ := by
  rw [ZFSet.card_hereditarilyLT le_rfl, Cardinal.powerlt_aleph0_of_two_le le_rfl,
    max_eq_right (Cardinal.ofNat_le_aleph0)]

end TauCeti.Examples.Collapse
