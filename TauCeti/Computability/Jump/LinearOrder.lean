/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.LinearOrder
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search

/-!
# Jump hierarchies along computable linear orders

Given an oracle `Y : Set ℕ` and a strict order `lt` on a domain `D : Set ℕ`, a **jump hierarchy**
on `(D, lt)` relative to `Y` is a set `J : Set ℕ` supported on `D` (every `p ∈ J` has
`p.unpair.1 ∈ D`) whose `a`-th column `col J a = {n | Nat.pair a n ∈ J}` equals the Turing jump
`(Y.join (below lt J a)).jump` for every `a ∈ D`, where `below lt J a = {p ∈ J | lt p.unpair.1 a}`
collects the strictly earlier columns. Joining `Y` at every level is slightly different from
Montalbán's convention (Definition V.12 / Observation V.14), which injects `Y` only at the first
level; the two hierarchies are Turing equivalent level by level.

Along any well-founded relation on `D`, there is a unique jump hierarchy, constructed by
well-founded recursion and proved unique by well-founded induction. For the effectively enumerated
`Y`-computable linear orders `L_e^Y` of `TauCeti.ComputableLinearOrder`, a single oracle program
puts "`J` is a jump hierarchy on `L_e^Y` relative to `Y`" in uniform `Π⁰₂` normal form against
`Y.join J`. This uniformity is essential for analytical normal forms such as Spector–Gandy, where
the matrix program cannot depend on the oracles.

## Main definitions

* `TauCeti.JumpHierarchy.col`, `TauCeti.JumpHierarchy.below`: columns and strict initial segments
  of a coded hierarchy `J`.
* `TauCeti.JumpHierarchy.IsJumpHierarchy`: jump hierarchy on an arbitrary `(D, lt)` relative to
  `Y`.
* `TauCeti.JumpHierarchy.IsJumpHierarchyOn`: jump hierarchy on the indexed computable linear order
  `L_e^Y` relative to `Y`.

## Main results

* `TauCeti.JumpHierarchy.IsJumpHierarchy.turingReducible_col`,
  `TauCeti.JumpHierarchy.IsJumpHierarchy.turingReducible_jump_col_of_lt`: each column computes `Y`
  and the jump of every strictly earlier column.
* `TauCeti.JumpHierarchy.IsJumpHierarchy.unique`,
  `TauCeti.JumpHierarchy.exists_isJumpHierarchy`,
  `TauCeti.JumpHierarchy.existsUnique_isJumpHierarchy`: existence and uniqueness along any
  well-founded relation on `D`.
* `TauCeti.JumpHierarchy.isJumpHierarchy_empty_singleton_iff`: on a singleton order relative to
  `∅`, the unique jump hierarchy is the column carrying `(∅ : Set ℕ).jump`.
* `TauCeti.JumpHierarchy.exists_code_bool_isJumpHierarchyOn`,
  `TauCeti.JumpHierarchy.exists_code_isJumpHierarchyOn`: uniform `Π⁰₂` normal form for
  `IsJumpHierarchyOn Y e J` against `(Y.join J).oracle`.
* `TauCeti.JumpHierarchy.isPi_two_isJumpHierarchyOn`: per-oracle `Π⁰₂` corollary.

## References

* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Definition V.12 and Observations V.13–V.14.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.JumpHierarchy

/-! ### Columns, initial segments, and jump hierarchies -/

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

/-- Membership of a paired element in `below lt J a`. -/
theorem pair_mem_below {lt : ℕ → ℕ → Prop} {J : Set ℕ} {a b n : ℕ} :
    Nat.pair b n ∈ below lt J a ↔ Nat.pair b n ∈ J ∧ lt b a := by
  simp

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
theorem IsJumpHierarchy.pair_mem_domain {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ}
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
  exact fun hp => ha (h.pair_mem_domain hp)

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

/-- Every column of a jump hierarchy relative to `Y` computes `Y`. -/
theorem IsJumpHierarchy.turingReducible_col {Y D : Set ℕ} {lt : ℕ → ℕ → Prop} {J : Set ℕ}
    (h : IsJumpHierarchy Y D lt J) {a : ℕ} (ha : a ∈ D) :
    TuringReducible Y.oracle (col J a).oracle := by
  rw [h.col_eq ha]
  exact Set.turingReducible_join_left.trans (Set.turingReducible_jump _)

/-- Every column `a ∈ D` computes the jump of every strictly earlier column `b` with `lt b a`. -/
theorem IsJumpHierarchy.turingReducible_jump_col_of_lt {Y D : Set ℕ} {lt : ℕ → ℕ → Prop}
    {J : Set ℕ} (h : IsJumpHierarchy Y D lt J) {a b : ℕ} (ha : a ∈ D) (hba : lt b a) :
    TuringReducible (col J b).jump.oracle (col J a).oracle := by
  have hcol : OneOneReducible (· ∈ col J b) (· ∈ below lt J a) :=
    ⟨Nat.pair b, (Primrec₂.natPair.comp (Primrec.const b) Primrec.id).to_comp,
      fun _ _ hxy => (Nat.pair_eq_pair.1 hxy).2,
      fun n => by simp [hba]⟩
  have hred : TuringReducible (col J b).oracle (Y.join (below lt J a)).oracle :=
    hcol.to_many_one.turingReducible_oracle.trans Set.turingReducible_join_right
  rw [h.col_eq ha]
  exact Set.turingReducible_jump_jump hred

/-! ### Existence and uniqueness along well-founded orders -/

/-- Along a well-founded relation on `D`, there is at most one jump hierarchy relative to `Y`. -/
theorem IsJumpHierarchy.unique {Y D : Set ℕ} {lt : ℕ → ℕ → Prop}
    (hwf : WellFounded fun x y : D => lt x.val y.val) {J₁ J₂ : Set ℕ}
    (h₁ : IsJumpHierarchy Y D lt J₁) (h₂ : IsJumpHierarchy Y D lt J₂) : J₁ = J₂ := by
  have hcol : ∀ a : D, col J₁ a.val = col J₂ a.val := by
    intro a
    refine hwf.induction (C := fun x => col J₁ x.val = col J₂ x.val) a fun x ih => ?_
    rw [h₁.col_eq x.property, h₂.col_eq x.property]
    congr 2
    ext p
    simp only [mem_below]
    refine ⟨fun ⟨hp, hlt⟩ => ⟨?_, hlt⟩, fun ⟨hp, hlt⟩ => ⟨?_, hlt⟩⟩
    · have hx := ih ⟨p.unpair.1, h₁.mem_domain hp⟩ hlt
      rw [← Nat.pair_unpair p] at hp ⊢
      exact Set.ext_iff.1 hx p.unpair.2 |>.1 hp
    · have hx := ih ⟨p.unpair.1, h₂.mem_domain hp⟩ hlt
      rw [← Nat.pair_unpair p] at hp ⊢
      exact Set.ext_iff.1 hx p.unpair.2 |>.2 hp
  ext p
  rw [← Nat.pair_unpair p]
  constructor
  · intro hp
    exact Set.ext_iff.1 (hcol ⟨p.unpair.1, h₁.pair_mem_domain hp⟩) p.unpair.2 |>.1 hp
  · intro hp
    exact Set.ext_iff.1 (hcol ⟨p.unpair.1, h₂.pair_mem_domain hp⟩) p.unpair.2 |>.2 hp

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
  constructor
  · rintro ⟨hsupp, hcol⟩
    have ha := hcol a rfl
    simp only [below, and_false, Set.ofPred_false] at ha
    ext p
    constructor
    · intro hp
      have hp1 : p.unpair.1 = a := hsupp p hp
      refine ⟨p.unpair.2, ?_, by rw [← hp1, Nat.pair_unpair]⟩
      rw [← ha, mem_col, ← hp1, Nat.pair_unpair]
      exact hp
    · rintro ⟨n, hn, rfl⟩
      rw [← ha, mem_col] at hn
      exact hn
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, -, rfl⟩; simp
    · intro b hb
      obtain rfl : b = a := hb
      ext n
      simp only [mem_col, Set.mem_image, Nat.pair_eq_pair, below, and_false, Set.ofPred_false,
        true_and, exists_eq_right]

/-- On a one-element order `{a}` relative to `∅`, the unique jump hierarchy is
`{Nat.pair a n | n ∈ ∅'}`. -/
theorem isJumpHierarchy_empty_singleton_iff (a : ℕ) (J : Set ℕ) :
    IsJumpHierarchy ∅ {a} (fun _ _ => False) J ↔ J = Nat.pair a '' (∅ : Set ℕ).jump := by
  have hempty : (∅ : Set ℕ).join ∅ = ∅ := by
    ext n
    simp [Set.mem_join]
  simpa [hempty] using isJumpHierarchy_singleton_iff ∅ a J

/-! ### Jump hierarchies on indexed computable linear orders -/

/-- `J` is a jump hierarchy relative to `Y` on the indexed `Y`-computable linear order `L_e^Y`. -/
def IsJumpHierarchyOn (Y : Set ℕ) (e : ℕ) (J : Set ℕ) : Prop :=
  IsJumpHierarchy Y (ComputableLinearOrder.domain Y e) (ComputableLinearOrder.lt Y e) J

/-- Unfolding characterization of `IsJumpHierarchyOn`. -/
theorem isJumpHierarchyOn_iff {Y : Set ℕ} {e : ℕ} {J : Set ℕ} :
    IsJumpHierarchyOn Y e J ↔
      IsJumpHierarchy Y (ComputableLinearOrder.domain Y e) (ComputableLinearOrder.lt Y e) J :=
  Iff.rfl

/-- If `Elem Y e` is well-founded, there is a unique jump hierarchy relative to `Y` on `L_e^Y`. -/
theorem existsUnique_isJumpHierarchyOn {Y : Set ℕ} {e : ℕ}
    (hwf : WellFounded ((· < ·) :
      ComputableLinearOrder.Elem Y e → ComputableLinearOrder.Elem Y e → Prop)) :
    ∃! J, IsJumpHierarchyOn Y e J :=
  existsUnique_isJumpHierarchy (ComputableLinearOrder.Elem.wellFounded_lt_iff.1 hwf)

/-- Witness on a concrete one-element computable linear order: there exist `e` and `a` whose
unique jump hierarchy relative to `∅` is `Nat.pair a '' (∅ : Set ℕ).jump`. -/
theorem exists_index_isJumpHierarchyOn_empty_singleton :
    ∃ e a : ℕ, ∀ J : Set ℕ, IsJumpHierarchyOn ∅ e J ↔ J = Nat.pair a '' (∅ : Set ℕ).jump := by
  obtain ⟨e, a, hdom⟩ := ComputableLinearOrder.exists_index_singleton
  refine ⟨e, a, fun J => ?_⟩
  rw [isJumpHierarchyOn_iff,
    IsJumpHierarchy.congr (hdom ∅) (lt₂ := fun _ _ => False) fun x hx y hy => ?_]
  · exact isJumpHierarchy_empty_singleton_iff a J
  · rw [hdom ∅] at hx hy
    obtain rfl : x = a := hx
    obtain rfl : y = x := hy
    simp [ComputableLinearOrder.lt_iff_le_and_ne]

/-! ### Uniform `Π⁰₂` normal form -/

/-- Extract the prefix of `Y` of length `k` from a prefix `l` of `Y.join J`. -/
private def leftOraclePrefix (l : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun x => l.getD (2 * x) 0

private theorem primrec_leftOraclePrefix :
    Primrec₂ leftOraclePrefix :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 0)).to₂).to₂.of_eq fun _ _ => by
        simp [leftOraclePrefix, List.getD_eq_getElem?_getD]

private theorem leftOraclePrefix_range_map {Y J : Set ℕ} {k L : ℕ} (hL : 2 * k ≤ L) :
    leftOraclePrefix ((List.range L).map ((Y.join J).indicator (1 : ℕ → ℕ))) k =
      (List.range k).map (Y.indicator (1 : ℕ → ℕ)) := by
  refine List.ext_getElem (by simp [leftOraclePrefix]) fun x h1 h2 => ?_
  have hx : x < k := by simpa only [List.length_map, List.length_range] using h2
  have hxL : 2 * x < L := by omega
  simp only [leftOraclePrefix, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hxL,
    Option.map_some, Option.getD_some]
  by_cases hY : x ∈ Y
  · rw [Set.indicator_of_mem (Set.two_mul_mem_join.2 hY), Set.indicator_of_mem hY]; rfl
  · rw [Set.indicator_of_notMem (mt Set.two_mul_mem_join.1 hY), Set.indicator_of_notMem hY]

/-- Extract the prefix of `Y.join (below (lt Y e) J a)` of length `s` from a prefix `l` of
`Y.join J`. -/
private def belowOraclePrefix (l : List ℕ) (e a s : ℕ) : List ℕ :=
  (List.range s).map fun z =>
    if z % 2 = 0 then l.getD z 0
    else
      let b := (z / 2).unpair.1
      if l.getD z 0 = 1 && decide (b ≠ a) &&
        ComputableLinearOrder.leBool (leftOraclePrefix l (max b a)) e b a
      then 1 else 0

private theorem primrec_belowOraclePrefix :
    Primrec fun p : List ℕ × ℕ × ℕ × ℕ => belowOraclePrefix p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hl : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have he : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hz : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ => q.2 := Primrec.snd
  have hget : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.1.getD q.2 0 :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hl hz) (Primrec.const 0)).of_eq
      fun _ => by simp [List.getD_eq_getElem?_getD]
  have hb : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ => (q.2 / 2).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp hz (Primrec.const 2)))
  have hle := ComputableLinearOrder.primrec_leBool.comp
    ((primrec_leftOraclePrefix.comp hl (Primrec.nat_max.comp hb ha)).pair
      (he.pair (hb.pair ha)))
  have hcond : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (q.1.1.getD q.2 0 == 1) && decide ((q.2 / 2).unpair.1 ≠ q.1.2.2.1) &&
        ComputableLinearOrder.leBool (leftOraclePrefix q.1.1 (max (q.2 / 2).unpair.1 q.1.2.2.1))
          q.1.2.1 (q.2 / 2).unpair.1 q.1.2.2.1 :=
    Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp hget (Primrec.const 1))
      (Primrec.not.comp (Primrec.eq.decide.comp hb ha))) hle
      |>.of_eq fun q => by
        congr 1
  have hbody : Primrec fun q : (List ℕ × ℕ × ℕ × ℕ) × ℕ =>
      if q.2 % 2 = 0 then q.1.1.getD q.2 0
      else if (q.1.1.getD q.2 0 == 1) && decide ((q.2 / 2).unpair.1 ≠ q.1.2.2.1) &&
        ComputableLinearOrder.leBool (leftOraclePrefix q.1.1 (max (q.2 / 2).unpair.1 q.1.2.2.1))
          q.1.2.1 (q.2 / 2).unpair.1 q.1.2.2.1
      then 1 else 0 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp hz (Primrec.const 2)) (Primrec.const 0))
      hget
      (Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0))
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    hbody.to₂).of_eq fun _ => by simp [belowOraclePrefix]

private theorem belowOraclePrefix_odd_eq {Y J : Set ℕ} {e a s L z : ℕ}
    (hL : 2 * max s a + 1 ≤ L) (hz_lt : z < s) (hz : z % 2 = 1) :
    (if (Y.join J).indicator (1 : ℕ → ℕ) z = 1 && decide ((z / 2).unpair.1 ≠ a) &&
        ComputableLinearOrder.leBool
          (leftOraclePrefix ((List.range L).map ((Y.join J).indicator (1 : ℕ → ℕ)))
            (max (z / 2).unpair.1 a))
          e (z / 2).unpair.1 a then 1 else 0) =
      (Y.join (below (ComputableLinearOrder.lt Y e) J a)).indicator (1 : ℕ → ℕ) z := by
  have hble : (z / 2).unpair.1 ≤ z / 2 := Nat.unpair_left_le _
  rw [leftOraclePrefix_range_map (by omega : 2 * max (z / 2).unpair.1 a ≤ L)]
  have hlt_iff :
      (decide ((z / 2).unpair.1 ≠ a) &&
        ComputableLinearOrder.leBool ((List.range (max (z / 2).unpair.1 a)).map
          (Y.indicator (1 : ℕ → ℕ))) e (z / 2).unpair.1 a) = true ↔
        ComputableLinearOrder.lt Y e (z / 2).unpair.1 a := by
    simp [ComputableLinearOrder.lt_iff_le_and_ne, ComputableLinearOrder.leBool_range_map_iff le_rfl,
      and_comm]
  have hmemJ : z ∈ Y.join J ↔ z / 2 ∈ J := by simp [Set.mem_join, hz]
  have hmemB : z ∈ Y.join (below (ComputableLinearOrder.lt Y e) J a) ↔
      z / 2 ∈ J ∧ ComputableLinearOrder.lt Y e (z / 2).unpair.1 a := by
    simp [Set.mem_join, hz, mem_below]
  by_cases hJ : z / 2 ∈ J
  · rw [Set.indicator_of_mem (hmemJ.2 hJ)]
    by_cases hlt : ComputableLinearOrder.lt Y e (z / 2).unpair.1 a
    · rw [Set.indicator_of_mem (hmemB.2 ⟨hJ, hlt⟩)]
      have hcond := hlt_iff.2 hlt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [hcond]
    · rw [Set.indicator_of_notMem (mt hmemB.1 (fun h => hlt h.2))]
      have hcond := mt hlt_iff.1 hlt
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
      by_cases hne : (z / 2).unpair.1 = a <;> simp [hne, hcond]
  · rw [Set.indicator_of_notMem (mt hmemJ.1 hJ),
      Set.indicator_of_notMem (mt hmemB.1 (fun h => hJ h.1))]
    simp

private theorem belowOraclePrefix_range_map {Y J : Set ℕ} {e a s L : ℕ}
    (hL : 2 * max s a + 1 ≤ L) :
    belowOraclePrefix ((List.range L).map ((Y.join J).indicator (1 : ℕ → ℕ))) e a s =
      (List.range s).map ((Y.join (below (ComputableLinearOrder.lt Y e) J a)).indicator
        (1 : ℕ → ℕ)) := by
  refine List.ext_getElem (by simp [belowOraclePrefix]) fun z h1 h2 => ?_
  have hz_lt : z < s := by simpa only [List.length_map, List.length_range] using h2
  have hzL : z < L := by omega
  simp only [belowOraclePrefix, List.getElem_map, List.getElem_range]
  have hget : (((List.range L).map ((Y.join J).indicator (1 : ℕ → ℕ))).getD z 0) =
      (Y.join J).indicator (1 : ℕ → ℕ) z := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hzL]
  rw [hget]
  rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · simp only [hz, ↓reduceIte]
    have hmem : z ∈ Y.join J ↔ z ∈ Y.join (below (ComputableLinearOrder.lt Y e) J a) := by
      simp [Set.mem_join, hz]
    by_cases hY : z ∈ Y.join J
    · rw [Set.indicator_of_mem hY, Set.indicator_of_mem (hmem.1 hY)]
    · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem (mt hmem.2 hY)]
  · simp only [hz, one_ne_zero, ↓reduceIte]
    exact belowOraclePrefix_odd_eq hL hz_lt hz

/-- Bounded simulation step for membership of `n` in `(Y.join (below (lt Y e) J a)).jump`. -/
private def evalJumpStep (e a n s : ℕ) (l : List ℕ) : Bool :=
  (Code.evaln (fun z => (belowOraclePrefix l e a s)[z]?) s (ofNat Code n) n).isSome

private theorem primrec_evalJumpStep :
    Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      evalJumpStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 := by
  have he : Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × List ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × List ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × List ℕ => p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hs : Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × List ℕ => p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hpref := primrec_belowOraclePrefix.comp (Primrec.snd.pair (he.pair (ha.pair hs)))
  exact (Primrec.option_isSome.comp
    (Code.primrec_evaln_list.comp
      (hpref.pair (hs.pair (((Primrec.ofNat Code).comp hn).pair hn))))).of_eq fun _ => rfl

private theorem mem_jump_below_iff_exists_evalJumpStep {Y J : Set ℕ} {e a n : ℕ} :
    n ∈ (Y.join (below (ComputableLinearOrder.lt Y e) J a)).jump ↔
      ∃ s, evalJumpStep e a n s
        ((List.range (2 * max s a + 1)).map ((Y.join J).indicator 1)) = true := by
  rw [Set.mem_jump, Set.oracle_eq_indicator, Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨s, d, hd, -⟩ := Code.mem_eval_iff_exists_evaln_range_map.1 hy
    refine ⟨s, ?_⟩
    rw [evalJumpStep, belowOraclePrefix_range_map le_rfl, hd]
    rfl
  · rintro ⟨s, hs⟩
    rw [evalJumpStep, belowOraclePrefix_range_map le_rfl, Option.isSome_iff_exists] at hs
    obtain ⟨d, hd⟩ := hs
    exact ⟨d.output, Code.mem_eval_iff_exists_evaln_range_map.2 ⟨s, d, hd, rfl⟩⟩

private theorem evalJumpStep_range_map_iff {Y J : Set ℕ} {e a n s L : ℕ}
    (hL : 2 * max s a + 1 ≤ L) :
    evalJumpStep e a n s ((List.range L).map ((Y.join J).indicator 1)) = true ↔
      evalJumpStep e a n s
        ((List.range (2 * max s a + 1)).map ((Y.join J).indicator 1)) = true := by
  simp only [evalJumpStep, belowOraclePrefix_range_map hL, belowOraclePrefix_range_map le_rfl]

/-- Sufficient oracle-prefix length for `hierarchyCheck e m k`. -/
private def hierarchyBound (m k : ℕ) : ℕ :=
  let q := m / 3
  match m % 3 with
  | 0 => 2 * q + 2
  | 1 => max (2 * q + 2) (2 * max k q.unpair.1 + 1)
  | _ => max (2 * Nat.pair q.unpair.1 q.unpair.2.unpair.1 + 2)
      (2 * max q.unpair.2.unpair.2 q.unpair.1 + 1)

private theorem primrec_hierarchyBound : Primrec₂ hierarchyBound := by
  have hq : Primrec fun p : ℕ × ℕ => p.1 / 3 := Primrec.nat_div.comp Primrec.fst (Primrec.const 3)
  have hm : Primrec fun p : ℕ × ℕ => p.1 % 3 := Primrec.nat_mod.comp Primrec.fst (Primrec.const 3)
  have h0 : Primrec fun p : ℕ × ℕ => 2 * (p.1 / 3) + 2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) (Primrec.const 2)
  have ha : Primrec fun p : ℕ × ℕ => (p.1 / 3).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have h1 : Primrec fun p : ℕ × ℕ => max (2 * (p.1 / 3) + 2) (2 * max p.2 (p.1 / 3).unpair.1 + 1) :=
    Primrec.nat_max.comp h0
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_max.comp Primrec.snd ha))
        (Primrec.const 1))
  have hn2 : Primrec fun p : ℕ × ℕ => (p.1 / 3).unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hq)))
  have hs2 : Primrec fun p : ℕ × ℕ => (p.1 / 3).unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hq)))
  have h2 : Primrec fun p : ℕ × ℕ =>
      max (2 * Nat.pair (p.1 / 3).unpair.1 (p.1 / 3).unpair.2.unpair.1 + 2)
        (2 * max (p.1 / 3).unpair.2.unpair.2 (p.1 / 3).unpair.1 + 1) :=
    Primrec.nat_max.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp ha hn2))
        (Primrec.const 2))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_max.comp hs2 ha))
        (Primrec.const 1))
  exact (Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) h0
    (Primrec.ite (Primrec.eq.comp hm (Primrec.const 1)) h1 h2)).to₂.of_eq fun m k => by
      simp only [hierarchyBound]
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> simp [h]

/-- Decidable matrix for the three clauses of `IsJumpHierarchyOn Y e J`, reading a prefix `l` of
`Y.join J` of length at least `hierarchyBound m k`. -/
private def hierarchyCheck (e m k : ℕ) (l : List ℕ) : Bool :=
  let q := m / 3
  match m % 3 with
  | 0 => !(l.getD (2 * q + 1) 0 == 1) ||
      ComputableLinearOrder.memBool (leftOraclePrefix l q.unpair.1) e q.unpair.1
  | 1 =>
    let a := q.unpair.1
    let n := q.unpair.2
    !(ComputableLinearOrder.memBool (leftOraclePrefix l a) e a) ||
      !(l.getD (2 * q + 1) 0 == 1) || evalJumpStep e a n k l
  | _ =>
    let a := q.unpair.1
    let n := q.unpair.2.unpair.1
    let s := q.unpair.2.unpair.2
    !(ComputableLinearOrder.memBool (leftOraclePrefix l a) e a) ||
      !(evalJumpStep e a n s l) || (l.getD (2 * Nat.pair a n + 1) 0 == 1)

private theorem primrec_hierarchyCheck :
    Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => hierarchyCheck p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have he : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hm : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => p.1.2.1 % 3 :=
    Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 3)
  have hq : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => p.1.2.1 / 3 :=
    Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 3)
  have hk : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => (p.1.2.1 / 3).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hn1 : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => (p.1.2.1 / 3).unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hn2 : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => (p.1.2.1 / 3).unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hn1)
  have hs2 : Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => (p.1.2.1 / 3).unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hn1)
  have hmem := ComputableLinearOrder.primrec_memBool.comp
    ((primrec_leftOraclePrefix.comp Primrec.snd ha).pair (he.pair ha))
  have hbit (f : (ℕ × ℕ × ℕ) × List ℕ → ℕ) (hf : Primrec f) :
      Primrec fun p : (ℕ × ℕ × ℕ) × List ℕ => p.2.getD (2 * f p + 1) 0 == 1 :=
    (Primrec.eq.decide.comp
      ((Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hf) (Primrec.const 1)))
        (Primrec.const 0)).of_eq fun _ => List.getD_eq_getElem?_getD.symm)
      (Primrec.const 1)).of_eq fun _ => by
        simp only [List.getD_eq_getElem?_getD]
        exact Bool.eq_iff_iff.2 (by simp)
  have hc0 := Primrec.or.comp (Primrec.not.comp (hbit _ hq)) hmem
  have hc1 := Primrec.or.comp
    (Primrec.or.comp (Primrec.not.comp hmem) (Primrec.not.comp (hbit _ hq)))
    (primrec_evalJumpStep.comp ((he.pair (ha.pair (hn1.pair hk))).pair Primrec.snd))
  have hc2 := Primrec.or.comp
    (Primrec.or.comp (Primrec.not.comp hmem)
      (Primrec.not.comp (primrec_evalJumpStep.comp
        ((he.pair (ha.pair (hn2.pair hs2))).pair Primrec.snd))))
    (hbit _ (Primrec₂.natPair.comp ha hn2))
  exact (Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) hc0
    (Primrec.ite (Primrec.eq.comp hm (Primrec.const 1)) hc1 hc2)).of_eq fun p => by
      simp only [hierarchyCheck]
      rcases (by omega : p.1.2.1 % 3 = 0 ∨ p.1.2.1 % 3 = 1 ∨ p.1.2.1 % 3 = 2) with h | h | h
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, Nat.one_ne_zero]
      · simp only [h, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]

private theorem getD_range_map_odd_eq_one_iff {Y J : Set ℕ} {q L : ℕ} (hL : 2 * q + 1 < L) :
    (((List.range L).map ((Y.join J).indicator (1 : ℕ → ℕ))).getD (2 * q + 1) 0 == 1) = true ↔
      q ∈ J := by
  rw [beq_iff_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hL,
    Option.map_some, Option.getD_some]
  by_cases h : q ∈ J
  · rw [Set.indicator_of_mem (Set.two_mul_add_one_mem_join.2 h)]; simp [h]
  · rw [Set.indicator_of_notMem (mt Set.two_mul_add_one_mem_join.1 h)]; simp [h]

private theorem hierarchyCheck_zero_iff {Y J : Set ℕ} {e q k : ℕ} :
    hierarchyCheck e (3 * q) k
        ((List.range (hierarchyBound (3 * q) k)).map ((Y.join J).indicator 1)) = true ↔
      (q ∈ J → q.unpair.1 ∈ ComputableLinearOrder.domain Y e) := by
  have hmod : (3 * q) % 3 = 0 := by omega
  have hdiv : (3 * q) / 3 = q := by omega
  have hb : hierarchyBound (3 * q) k = 2 * q + 2 := by simp [hierarchyBound, hmod, hdiv]
  have hqL : 2 * q.unpair.1 ≤ hierarchyBound (3 * q) k := by
    have := Nat.unpair_left_le q; rw [hb]; omega
  have hodd : 2 * q + 1 < hierarchyBound (3 * q) k := by rw [hb]; omega
  simp only [hierarchyCheck, hmod, hdiv, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, getD_range_map_odd_eq_one_iff hodd,
    leftOraclePrefix_range_map hqL, ComputableLinearOrder.memBool_range_map_iff le_rfl,
    imp_iff_not_or]

private theorem hierarchyCheck_one_iff {Y J : Set ℕ} {e q k : ℕ} :
    hierarchyCheck e (3 * q + 1) k
        ((List.range (hierarchyBound (3 * q + 1) k)).map ((Y.join J).indicator 1)) = true ↔
      (q.unpair.1 ∈ ComputableLinearOrder.domain Y e → q ∈ J →
        evalJumpStep e q.unpair.1 q.unpair.2 k
          ((List.range (2 * max k q.unpair.1 + 1)).map ((Y.join J).indicator 1)) = true) := by
  have hmod : (3 * q + 1) % 3 = 1 := by omega
  have hdiv : (3 * q + 1) / 3 = q := by omega
  have hb : hierarchyBound (3 * q + 1) k = max (2 * q + 2) (2 * max k q.unpair.1 + 1) := by
    simp [hierarchyBound, hmod, hdiv]
  have hqL : 2 * q.unpair.1 ≤ hierarchyBound (3 * q + 1) k := by
    have := Nat.unpair_left_le q; rw [hb]; omega
  have hodd : 2 * q + 1 < hierarchyBound (3 * q + 1) k := by rw [hb]; omega
  have hstep : 2 * max k q.unpair.1 + 1 ≤ hierarchyBound (3 * q + 1) k := by rw [hb]; omega
  simp only [hierarchyCheck, hmod, hdiv, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, getD_range_map_odd_eq_one_iff hodd,
    leftOraclePrefix_range_map hqL, ComputableLinearOrder.memBool_range_map_iff le_rfl,
    evalJumpStep_range_map_iff hstep]
  by_cases ha : q.unpair.1 ∈ ComputableLinearOrder.domain Y e <;>
    by_cases hq : q ∈ J <;> simp [ha, hq]

private theorem hierarchyCheck_two_iff {Y J : Set ℕ} {e q k : ℕ} :
    hierarchyCheck e (3 * q + 2) k
        ((List.range (hierarchyBound (3 * q + 2) k)).map ((Y.join J).indicator 1)) = true ↔
      (q.unpair.1 ∈ ComputableLinearOrder.domain Y e →
        evalJumpStep e q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2
          ((List.range (2 * max q.unpair.2.unpair.2 q.unpair.1 + 1)).map
            ((Y.join J).indicator 1)) = true →
        Nat.pair q.unpair.1 q.unpair.2.unpair.1 ∈ J) := by
  have hmod : (3 * q + 2) % 3 = 2 := by omega
  have hdiv : (3 * q + 2) / 3 = q := by omega
  set a := q.unpair.1
  set n := q.unpair.2.unpair.1
  set s := q.unpair.2.unpair.2
  have hb : hierarchyBound (3 * q + 2) k =
      max (2 * Nat.pair a n + 2) (2 * max s a + 1) := by
    simp [hierarchyBound, hmod, hdiv, a, n, s]
  have haL : 2 * a ≤ hierarchyBound (3 * q + 2) k := by
    have := Nat.left_le_pair a n; rw [hb]; omega
  have hodd : 2 * Nat.pair a n + 1 < hierarchyBound (3 * q + 2) k := by rw [hb]; omega
  have hstep : 2 * max s a + 1 ≤ hierarchyBound (3 * q + 2) k := by rw [hb]; omega
  have hget := getD_range_map_odd_eq_one_iff (Y := Y) (J := J) hodd
  have hleft := leftOraclePrefix_range_map (Y := Y) (J := J) haL
  have hmem := ComputableLinearOrder.memBool_range_map_iff
    (Y := Y) (e := e) (k := a) (s := a) le_rfl
  have hev := evalJumpStep_range_map_iff (Y := Y) (J := J) (e := e) (a := a) (n := n) (s := s) hstep
  simp only [hierarchyCheck, hmod, hdiv]
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    a, n, s] at hget hleft hmem hev ⊢
  rw [hget, hleft, hmem, hev]
  by_cases ha : q.unpair.1 ∈ ComputableLinearOrder.domain Y e <;>
    by_cases hs : evalJumpStep e q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2
      ((List.range (2 * max q.unpair.2.unpair.2 q.unpair.1 + 1)).map
        ((Y.join J).indicator 1)) = true <;>
    simp [ha, hs]

private theorem isJumpHierarchyOn_iff_forall_exists_hierarchyCheck {Y J : Set ℕ} {e : ℕ} :
    IsJumpHierarchyOn Y e J ↔
      ∀ m, ∃ k, hierarchyCheck e m k
        ((List.range (hierarchyBound m k)).map ((Y.join J).indicator 1)) = true := by
  rw [isJumpHierarchyOn_iff, isJumpHierarchy_iff]
  constructor
  · rintro ⟨hsupp, hcol⟩ m
    set q := m / 3
    have hsplit : m = 3 * q ∨ m = 3 * q + 1 ∨ m = 3 * q + 2 := by omega
    rcases hsplit with hm | hm | hm
    · exact ⟨0, hm ▸ hierarchyCheck_zero_iff.2 (hsupp q)⟩
    · rw [hm]
      by_cases ha : q.unpair.1 ∈ ComputableLinearOrder.domain Y e
      · by_cases hq : q ∈ J
        · have hj : q.unpair.2 ∈
              (Y.join (below (ComputableLinearOrder.lt Y e) J q.unpair.1)).jump := by
            rw [← hcol q.unpair.1 ha, mem_col, Nat.pair_unpair]; exact hq
          obtain ⟨k, hk⟩ := mem_jump_below_iff_exists_evalJumpStep.1 hj
          exact ⟨k, hierarchyCheck_one_iff.2 fun _ _ => hk⟩
        · exact ⟨0, hierarchyCheck_one_iff.2 fun _ h => (hq h).elim⟩
      · exact ⟨0, hierarchyCheck_one_iff.2 fun h _ => (ha h).elim⟩
    · refine ⟨0, hm ▸ hierarchyCheck_two_iff.2 fun ha hs => ?_⟩
      have hj := mem_jump_below_iff_exists_evalJumpStep.2 ⟨q.unpair.2.unpair.2, hs⟩
      rwa [← hcol q.unpair.1 ha, mem_col] at hj
  · intro h
    refine ⟨fun p hp => ?_, fun a ha => Set.ext fun n => ?_⟩
    · obtain ⟨k, hk⟩ := h (3 * p)
      exact hierarchyCheck_zero_iff.1 hk hp
    · constructor
      · intro hn
        obtain ⟨k, hk⟩ := h (3 * Nat.pair a n + 1)
        exact mem_jump_below_iff_exists_evalJumpStep.2
          ⟨k, by simpa using hierarchyCheck_one_iff.1 hk (by simpa using ha) hn⟩
      · intro hn
        obtain ⟨s, hs⟩ := mem_jump_below_iff_exists_evalJumpStep.1 hn
        obtain ⟨k, hk⟩ := h (3 * Nat.pair a (Nat.pair n s) + 2)
        simpa using hierarchyCheck_two_iff.1 hk (by simpa using ha) (by simpa using hs)

/-- **Uniform Boolean `Π⁰₂` normal form** for jump hierarchies on indexed computable linear orders:
one oracle program `c` evaluates to a Boolean on every input `(e, m, k)` relative to `Y.join J`
and puts `IsJumpHierarchyOn Y e J` in `∀ m, ∃ k, 1 ∈ eval (Y.join J) c ⟨e, ⟨m, k⟩⟩` form for
every `Y`, `J`, and `e`. -/
theorem exists_code_bool_isJumpHierarchyOn :
    ∃ c : Code, ∀ (Y J : Set ℕ) (e : ℕ),
      (∀ m k, ∃ b : Bool,
        encode b ∈ Code.eval (Y.join J).oracle c (Nat.pair e (Nat.pair m k))) ∧
      (IsJumpHierarchyOn Y e J ↔
        ∀ m, ∃ k, 1 ∈ Code.eval (Y.join J).oracle c (Nat.pair e (Nat.pair m k))) := by
  let g : ℕ × ℕ × List ℕ → ℕ := fun p =>
    encode (hierarchyCheck p.1.unpair.1 p.1.unpair.2.unpair.1 p.1.unpair.2.unpair.2 p.2.2)
  have harg : Primrec fun p : ℕ × ℕ × List ℕ => p.1.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have hg : Primrec g :=
    Primrec.encode.comp <| primrec_hierarchyCheck.comp <|
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair
        ((Primrec.fst.comp harg).pair (Primrec.snd.comp harg))).pair
        (Primrec.snd.comp Primrec.snd)
  obtain ⟨d, hd⟩ := Code.exists_code_answers_apply hg
  obtain ⟨pad, hpad⟩ := Code.exists_code_of_computable
    (g := fun n : ℕ => Nat.pair n (hierarchyBound n.unpair.2.unpair.1 n.unpair.2.unpair.2))
    (Primrec₂.natPair.comp Primrec.id
      (primrec_hierarchyBound.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))).to_comp
  refine ⟨Code.comp d pad, fun Y J e => ?_⟩
  have hev : ∀ m k,
      Code.eval (Y.join J).oracle (Code.comp d pad) (Nat.pair e (Nat.pair m k)) =
        Part.some (encode (hierarchyCheck e m k
          ((List.range (hierarchyBound m k)).map ((Y.join J).indicator 1)))) := by
    intro m k
    rw [(Y.join J).oracle_eq_indicator, Code.eval_comp, hpad]
    exact (Part.bind_some _ _).trans (by simp [hd, g])
  refine ⟨fun m k => ⟨_, by rw [hev]; exact Part.mem_some _⟩, ?_⟩
  rw [isJumpHierarchyOn_iff_forall_exists_hierarchyCheck]
  refine forall_congr' fun m => exists_congr fun k => ?_
  rw [hev, Part.mem_some_iff, ← encode_true, encode_inj, eq_comm]

/-- **Uniform `Π⁰₂` normal form** (domain form) for jump hierarchies on indexed computable linear
orders: one oracle program `c` characterizes `IsJumpHierarchyOn Y e J` as
`∀ m, ∃ k, (eval (Y.join J) c ⟨e, ⟨m, k⟩⟩).Dom`, simultaneously for every `Y`, `J`, and `e`. -/
theorem exists_code_isJumpHierarchyOn :
    ∃ c : Code, ∀ (Y J : Set ℕ) (e : ℕ),
      IsJumpHierarchyOn Y e J ↔
        ∀ m, ∃ k, (Code.eval (Y.join J).oracle c (Nat.pair e (Nat.pair m k))).Dom := by
  obtain ⟨cb, hcb⟩ := exists_code_bool_isJumpHierarchyOn
  have hg : Nat.Partrec fun n : ℕ => Part.assert (n = 1) fun _ => Part.some 0 :=
    (Partrec.nat_iff.1 (Computable.ofOption
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
        (Primrec.const (some 0)) (Primrec.const none)).to_comp)).of_eq fun n => by
      ext y; by_cases hn : n = 1 <;> simp [Part.assert, hn, eq_comm]
  obtain ⟨guard, hguard⟩ := Code.exists_forall_eval_eq_of_partrec hg
  refine ⟨Code.comp guard cb, fun Y J e => ?_⟩
  rw [(hcb Y J e).2]
  refine forall_congr' fun m => exists_congr fun k => ?_
  obtain ⟨b, hb⟩ := (hcb Y J e).1 m k
  rw [Code.eval_comp, Part.eq_some_iff.2 hb]
  have hbind : (Part.some (encode b) >>= Code.eval (Y.join J).oracle guard) =
      Code.eval (Y.join J).oracle guard (encode b) := Part.bind_some _ _
  rw [hbind, hguard]
  cases b <;> simp [Part.assert]

/-- Per-oracle corollary: for fixed `Y` and `J`, the set of indices `e` on which `J` is a jump
hierarchy relative to `Y` is `Π⁰₂` in `Y.join J`. -/
theorem isPi_two_isJumpHierarchyOn (Y J : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsPi (Y.join J) 2 fun e => IsJumpHierarchyOn Y e J := by
  obtain ⟨c, hc⟩ := exists_code_isJumpHierarchyOn
  have hdom : TauCeti.ArithmeticalHierarchy.IsSigma (Y.join J) 1
      (fun p : (ℕ × ℕ) × ℕ => (Code.eval (Y.join J).oracle c
        (Nat.pair p.1.1 (Nat.pair p.1.2 p.2))).Dom) :=
    (TauCeti.ArithmeticalHierarchy.isSigma_one_dom_eval (Z := Y.join J) c).preimage
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).computableIn
  exact TauCeti.ArithmeticalHierarchy.isPi_succ_iff.2
    ⟨_, hdom.exists_nat, fun e => hc Y J e⟩

end TauCeti.JumpHierarchy
