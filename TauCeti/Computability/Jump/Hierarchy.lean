/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Basic

/-!
# Columns, initial segments, and jump hierarchies

A set `J : Set ℕ` can encode a family of sets indexed by `ℕ` via Mathlib's pairing function
`Nat.pair`. This file defines the `a`-th column `col J a = {n | Nat.pair a n ∈ J}` and, for any
binary relation `lt` on `ℕ`, the strict initial segment `below lt J a = {p ∈ J | lt p.unpair.1 a}`,
together with the basic Turing reducibility of each column to `J`.

Given an oracle `Y : Set ℕ` and a strict order `lt` on a domain `D : Set ℕ`, a **jump hierarchy**
on `(D, lt)` relative to `Y` is a set `J : Set ℕ` supported on `D` (every `p ∈ J` has
`p.unpair.1 ∈ D`) whose `a`-th column `col J a` equals the Turing jump
`(Y.join (below lt J a)).jump` for every `a ∈ D`. Joining `Y` at every level is slightly different
from Montalbán's convention (Definition V.12 / Observation V.14), which injects `Y` only at the
first level; the two hierarchies are Turing equivalent level by level.

Along any well-founded relation on `D`, there is a unique jump hierarchy, constructed by
well-founded recursion and proved unique by well-founded induction.

## Main definitions

* `TauCeti.JumpHierarchy.col`: the `a`-th column `{n | Nat.pair a n ∈ J}` of a coded hierarchy.
* `TauCeti.JumpHierarchy.below`: the part `{p ∈ J | lt p.unpair.1 a}` in columns strictly below
  `a`.
* `TauCeti.JumpHierarchy.IsJumpHierarchy`: jump hierarchy on an arbitrary `(D, lt)` relative to
  `Y`.

## Main results

* `TauCeti.JumpHierarchy.mem_col`, `TauCeti.JumpHierarchy.mem_below`: membership
  characterizations.
* `TauCeti.JumpHierarchy.col_turingReducible`: every column of a set reduces to the set.
* `TauCeti.JumpHierarchy.IsJumpHierarchy.turingReducible_col`,
  `TauCeti.JumpHierarchy.IsJumpHierarchy.turingReducible_jump_col_of_lt`: each column `a ∈ D`
  computes `Y` and the jump of every strictly earlier column.
* `TauCeti.JumpHierarchy.IsJumpHierarchy.unique`,
  `TauCeti.JumpHierarchy.exists_isJumpHierarchy`,
  `TauCeti.JumpHierarchy.existsUnique_isJumpHierarchy`: existence and uniqueness along any
  well-founded relation on `D`.
* `TauCeti.JumpHierarchy.isJumpHierarchy_singleton_iff`,
  `TauCeti.JumpHierarchy.isJumpHierarchy_empty_singleton_iff`: on a singleton order relative to `Y`
  (or `∅`), the unique jump hierarchy places `(Y.join ∅).jump` (or `(∅ : Set ℕ).jump`) in that
  column.

## References

* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Definition V.12 and Observations V.13–V.14.
-/

public section

namespace TauCeti.JumpHierarchy

/-- The `a`-th column `{n | Nat.pair a n ∈ J}` of a coded hierarchy `J`. -/
def col (J : Set ℕ) (a : ℕ) : Set ℕ :=
  {n | Nat.pair a n ∈ J}

/-- Membership in column `a` of `J`. -/
@[simp]
theorem mem_col {J : Set ℕ} {a n : ℕ} : n ∈ col J a ↔ Nat.pair a n ∈ J :=
  Iff.rfl

/-- The part `{p ∈ J | lt p.unpair.1 a}` of `J` in columns strictly below `a`. -/
def below (lt : ℕ → ℕ → Prop) (J : Set ℕ) (a : ℕ) : Set ℕ :=
  {p | p ∈ J ∧ lt p.unpair.1 a}

/-- Membership in `below lt J a`. -/
@[simp]
theorem mem_below {lt : ℕ → ℕ → Prop} {J : Set ℕ} {a p : ℕ} :
    p ∈ below lt J a ↔ p ∈ J ∧ lt p.unpair.1 a :=
  Iff.rfl

/-- Every column `col J a` is Turing reducible to `J`. -/
theorem col_turingReducible (J : Set ℕ) (a : ℕ) :
    TuringReducible (col J a).oracle J.oracle :=
  J.oracle_preimage_turingReducible
    (Primrec₂.natPair.comp (Primrec.const a) Primrec.id).to_comp

/-! ### Jump hierarchies -/

/-- `J` is a **jump hierarchy** on `(D, lt)` relative to `Y` when every element of `J` lies in a
column in `D` and each column `a ∈ D` equals `(Y.join (below lt J a)).jump`. -/
def IsJumpHierarchy (Y D : Set ℕ) (lt : ℕ → ℕ → Prop) (J : Set ℕ) : Prop :=
  (∀ p ∈ J, p.unpair.1 ∈ D) ∧ ∀ a ∈ D, col J a = (Y.join (below lt J a)).jump

/-- Unfolding characterization of `IsJumpHierarchy`. -/
theorem isJumpHierarchy_iff {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ} :
    IsJumpHierarchy Y D lt J ↔
      (∀ p ∈ J, p.unpair.1 ∈ D) ∧ ∀ a ∈ D, col J a = (Y.join (below lt J a)).jump :=
  Iff.rfl

/-- Every element of a jump hierarchy lies in a column in the domain. -/
theorem IsJumpHierarchy.mem_domain {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ}
    (h : IsJumpHierarchy Y D lt J) {p : ℕ} (hp : p ∈ J) : p.unpair.1 ∈ D :=
  h.1 p hp

/-- If `Nat.pair a n` belongs to a jump hierarchy, then `a` belongs to the domain. -/
theorem IsJumpHierarchy.mem_domain_of_pair_mem {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ}
    (h : IsJumpHierarchy Y D lt J) {a n : ℕ} (hp : Nat.pair a n ∈ J) : a ∈ D := by
  simpa using h.1 (Nat.pair a n) hp

/-- The jump equation for column `a ∈ D`. -/
theorem IsJumpHierarchy.col_eq {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ}
    (h : IsJumpHierarchy Y D lt J) {a : ℕ} (ha : a ∈ D) :
    col J a = (Y.join (below lt J a)).jump :=
  h.2 a ha

/-- Columns outside the domain of a jump hierarchy are empty. -/
theorem IsJumpHierarchy.col_eq_empty_of_notMem {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ}
    (h : IsJumpHierarchy Y D lt J) {a : ℕ} (ha : a ∉ D) : col J a = ∅ := by
  ext n
  simp only [mem_col, Set.mem_empty_iff_false, iff_false]
  exact fun hp => ha (h.mem_domain_of_pair_mem hp)

/-- `IsJumpHierarchy` depends only on the domain and the restriction of `lt` to the domain. -/
theorem IsJumpHierarchy.congr {Y D₁ D₂ : Set ℕ} {lt₁ lt₂ : ℕ → ℕ → Prop} {J : Set ℕ}
    (hD : D₁ = D₂) (hlt : ∀ a ∈ D₁, ∀ b ∈ D₁, lt₁ a b ↔ lt₂ a b) :
    IsJumpHierarchy Y D₁ lt₁ J ↔ IsJumpHierarchy Y D₂ lt₂ J := by
  subst hD
  refine and_congr_right fun hsupp => forall₂_congr fun a ha => ?_
  have hbelow : below lt₁ J a = below lt₂ J a := by
    ext p
    simp only [mem_below]
    exact and_congr_right fun hp => hlt p.unpair.1 (hsupp p hp) a ha
  rw [hbelow]

/-- Every column `a ∈ D` of a jump hierarchy relative to `Y` computes `Y`. -/
theorem IsJumpHierarchy.turingReducible_col {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ}
    (h : IsJumpHierarchy Y D lt J) {a : ℕ} (ha : a ∈ D) :
    TuringReducible Y.oracle (col J a).oracle := by
  rw [h.col_eq ha]
  exact Set.turingReducible_join_left.trans (Set.turingReducible_jump _)

/-- Every column `a ∈ D` computes the jump of every strictly earlier column `b` with `lt b a`. -/
theorem IsJumpHierarchy.turingReducible_jump_col_of_lt {Y D : Set ℕ} {lt : ℕ → ℕ → Prop}
    {J : Set ℕ} (h : IsJumpHierarchy Y D lt J) {a b : ℕ} (ha : a ∈ D) (hba : lt b a) :
    TuringReducible (col J b).jump.oracle (col J a).oracle := by
  have heq : col J b = col (below lt J a) b := by
    ext n; simp [hba]
  rw [h.col_eq ha, heq]
  exact Set.turingReducible_jump_jump
    ((col_turingReducible (below lt J a) b).trans Set.turingReducible_join_right)

/-! ### Existence and uniqueness along well-founded orders -/

/-- Along a well-founded relation on `D`, there is at most one jump hierarchy relative to `Y`. -/
theorem IsJumpHierarchy.unique {Y D : Set ℕ} {lt : ℕ → ℕ → Prop}
    (hwf : WellFounded fun x y : D => lt x.val y.val) {J₁ J₂ : Set ℕ}
    (h₁ : IsJumpHierarchy Y D lt J₁) (h₂ : IsJumpHierarchy Y D lt J₂) : J₁ = J₂ := by
  have hmem : ∀ {p : ℕ}, (p.unpair.1 ∈ D → col J₁ p.unpair.1 = col J₂ p.unpair.1) →
      (p ∈ J₁ ↔ p ∈ J₂) := fun {p} hcol => by
    rw [← Nat.pair_unpair p, ← mem_col, ← mem_col]
    by_cases hp : p.unpair.1 ∈ D
    · rw [hcol hp]
    · rw [h₁.col_eq_empty_of_notMem hp, h₂.col_eq_empty_of_notMem hp]
  have hcol : ∀ a : D, col J₁ a.val = col J₂ a.val := fun a =>
    hwf.induction (C := fun x => col J₁ x.val = col J₂ x.val) a fun x ih => by
      rw [h₁.col_eq x.property, h₂.col_eq x.property]
      congr 2
      ext p
      simp only [mem_below]
      exact and_congr_left fun hlt => hmem fun hp => ih ⟨p.unpair.1, hp⟩ hlt
  exact Set.ext fun p => hmem fun hp => hcol ⟨p.unpair.1, hp⟩

/-- Along a well-founded relation on `D`, a jump hierarchy relative to `Y` exists. -/
theorem exists_isJumpHierarchy {Y D : Set ℕ} {lt : ℕ → ℕ → Prop}
    (hwf : WellFounded fun x y : D => lt x.val y.val) :
    ∃ J, IsJumpHierarchy Y D lt J := by
  let F : D → Set ℕ := hwf.fix fun a rec =>
    (Y.join {p | ∃ (b : D) (hb : lt b.val a.val), p.unpair.1 = b.val ∧ p.unpair.2 ∈ rec b hb}).jump
  let J : Set ℕ := {p | ∃ ha : p.unpair.1 ∈ D, p.unpair.2 ∈ F ⟨p.unpair.1, ha⟩}
  refine ⟨J, fun p ⟨ha, _⟩ => ha, fun a ha => ?_⟩
  have hcol : col J a = F ⟨a, ha⟩ := by
    ext n
    simp only [mem_col, J, Set.mem_ofPred_eq, Nat.unpair_pair, ha, exists_true_left]
  have hbelow : below lt J a =
      {p | ∃ (b : D) (_ : lt b.val a), p.unpair.1 = b.val ∧ p.unpair.2 ∈ F b} := by
    ext p
    simp only [mem_below, J, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hpD, hmem⟩, hlt⟩
      exact ⟨⟨p.unpair.1, hpD⟩, hlt, rfl, hmem⟩
    · rintro ⟨b, hlt, hpeq, hmem⟩
      exact ⟨⟨hpeq ▸ b.property, by
        have : (⟨p.unpair.1, hpeq ▸ b.property⟩ : D) = b := Subtype.ext hpeq
        rwa [this]⟩, hpeq ▸ hlt⟩
  rw [hcol, hbelow]
  exact WellFounded.fix_eq hwf
    (fun a rec =>
      (Y.join {p | ∃ (b : D) (hb : lt b.val a.val),
        p.unpair.1 = b.val ∧ p.unpair.2 ∈ rec b hb}).jump)
    ⟨a, ha⟩

/-- Along a well-founded relation on `D`, there is a unique jump hierarchy relative to `Y`. -/
theorem existsUnique_isJumpHierarchy {Y D : Set ℕ} {lt : ℕ → ℕ → Prop}
    (hwf : WellFounded fun x y : D => lt x.val y.val) :
    ∃! J, IsJumpHierarchy Y D lt J := by
  obtain ⟨J, hJ⟩ := exists_isJumpHierarchy (Y := Y) hwf
  exact ⟨J, hJ, fun J' hJ' => hJ'.unique hwf hJ⟩

/-- On a one-element order `{a}` relative to `Y`, the unique jump hierarchy places `(Y ⊕ ∅)'` in
column `a`. -/
theorem isJumpHierarchy_singleton_iff (Y : Set ℕ) (a : ℕ) (J : Set ℕ) :
    IsJumpHierarchy Y {a} (fun _ _ => False) J ↔ J = Nat.pair a '' (Y.join ∅).jump := by
  have hconcrete : IsJumpHierarchy Y {a} (fun _ _ => False) (Nat.pair a '' (Y.join ∅).jump) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, -, rfl⟩; simp
    · intro b hb
      obtain rfl : b = a := hb
      have hbelow : below (fun _ _ => False) (Nat.pair b '' (Y.join ∅).jump) b = ∅ := by
        ext p; simp
      ext n
      simp only [mem_col, Set.mem_image, Nat.pair_eq_pair, hbelow, true_and, exists_eq_right]
  exact ⟨fun h => h.unique emptyWf.wf hconcrete, fun h => h ▸ hconcrete⟩

/-- On a one-element order `{a}` relative to `∅`, the unique jump hierarchy is
`{Nat.pair a n | n ∈ ∅'}`. -/
theorem isJumpHierarchy_empty_singleton_iff (a : ℕ) (J : Set ℕ) :
    IsJumpHierarchy ∅ {a} (fun _ _ => False) J ↔ J = Nat.pair a '' (∅ : Set ℕ).jump := by
  have hempty : (∅ : Set ℕ).join ∅ = ∅ := by
    ext n
    simp [Set.mem_join]
  simpa [hempty] using isJumpHierarchy_singleton_iff ∅ a J

end TauCeti.JumpHierarchy
