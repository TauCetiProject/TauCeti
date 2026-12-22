/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeightedResolution.Invariant
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Tactic.Positivity

/-!
# The values of the resolution invariant

The resolution invariant of Abramovich, Temkin and Włodarczyk at a point of a smooth variety of
dimension `n` is a sequence `(a₁, …, a_k)` with `1 ≤ k ≤ n` whose *orders* `b₁ = a₁` and
`bᵢ = aᵢ·∏_{j<i}(bⱼ − 1)!` are positive integers: `bᵢ` is the order of the `i`-th iterated
coefficient ideal. The set `Γ_n` of such sequences is `TauCeti.WeightedResolution.valueSet n`.
Together with `(0)`, the invariant of the unit ideal, and `()`, that of the zero ideal, it is
well-ordered by the invariant order. This is what makes the weighted resolution algorithm, which
strictly lowers the largest invariant at each blow-up, stop after finitely many steps.

## Main definitions

* `TauCeti.WeightedResolution.valueSet n`: the set `Γ_n`, defined by the recursion
  `Γ₀ = ∅` and `(b, t) ∈ Γ_{n+1}` when `b` is a positive integer and either `t = ()` or
  `(b − 1)!·t ∈ Γ_n`.
* `TauCeti.WeightedResolution.Invariant.denormalize`: the sequence of orders `(b₁, …, b_k)` of a
  sequence `(a₁, …, a_k)`, an order automorphism of the invariants
  (`Invariant.denormalizeOrderIso`).
* `TauCeti.WeightedResolution.positiveIntegerSeqs n`: the sequences of positive integers with
  between `1` and `n` entries.

## Main results

* `valueSet_succ`: `Γ_{n+1} = Γ₁ ∪ ⋃_{b ≥ 1} {(b, t/(b − 1)!) : t ∈ Γ_n}`, and `valueSet_mono`:
  `Γ_n ⊆ Γ_{n+1}`.
* `mem_valueSet_iff`: a sequence lies in `Γ_n` exactly when it has between `1` and `n` entries
  and its orders are positive integers.
* `Invariant.denormalize_lt_denormalize_iff` and `image_denormalize_valueSet`: passing to the
  orders is an isomorphism, for the invariant order, of `Γ_n` onto the set of sequences of
  positive integers with between `1` and `n` entries.
* `isWF_valueSet_union`: `Γ_n ∪ {(0), ()}` is well-founded for the invariant order, with least
  element `(0)` (`isLeast_valueSet_union`) and largest element `()`
  (`isGreatest_valueSet_union`).

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Functorial embedded resolution via weighted
  blowings up*, Algebra Number Theory 18 (2024), Theorem 1.2.2, Theorem 1.2.5 (3) and §5.1 after
  Remark 5.1.2, with the factorials `(bⱼ − 1)!` of the recursion after Definition 5.1.1.
-/

public section

open Nat

namespace TauCeti.WeightedResolution

open Invariant

/-- **The value sets `Γ_n`** of the resolution invariant (Abramovich–Temkin–Włodarczyk, §5.1).
`Γ₀` is empty, and `(b, t) ∈ Γ_{n+1}` when `b` is a positive integer and either `t` is empty or
`(b − 1)!·t ∈ Γ_n`. Equivalently (`mem_valueSet_iff`), `Γ_n` is the set of sequences
`(a₁, …, a_k)` with `1 ≤ k ≤ n` whose orders `b₁ = a₁` and `bᵢ = aᵢ·∏_{j<i}(bⱼ − 1)!` are positive
integers. -/
def valueSet : ℕ → Set Invariant
  | 0 => ∅
  | n + 1 => {s | ∃ b : ℕ, 1 ≤ b ∧ ∃ t : List ℚ, s = ofList ((b : ℚ) :: t) ∧
      (t = [] ∨ ((b - 1)! : ℚ) • ofList t ∈ valueSet n)}

@[simp]
theorem valueSet_zero : valueSet 0 = ∅ := (rfl)

theorem mem_valueSet_succ {n : ℕ} {s : Invariant} :
    s ∈ valueSet (n + 1) ↔ ∃ b : ℕ, 1 ≤ b ∧ ∃ t : List ℚ, s = ofList ((b : ℚ) :: t) ∧
      (t = [] ∨ ((b - 1)! : ℚ) • ofList t ∈ valueSet n) := (Iff.rfl)

theorem ofList_cons_mem_valueSet_succ_iff {n : ℕ} {a : ℚ} {t : List ℚ} :
    ofList (a :: t) ∈ valueSet (n + 1) ↔
      ∃ b : ℕ, 1 ≤ b ∧ a = b ∧ (t = [] ∨ ((b - 1)! : ℚ) • ofList t ∈ valueSet n) := by
  simp only [mem_valueSet_succ, ofList.injEq, List.cons.injEq]
  constructor
  · rintro ⟨b, hb, t, ⟨rfl, rfl⟩, ht⟩
    exact ⟨b, hb, rfl, ht⟩
  · rintro ⟨b, hb, rfl, ht⟩
    exact ⟨b, hb, t, ⟨rfl, rfl⟩, ht⟩

@[simp]
theorem top_notMem_valueSet (n : ℕ) : ⊤ ∉ valueSet n := by
  cases n with
  | zero => simp
  | succ n =>
    rintro ⟨b, -, t, h, -⟩
    exact absurd h.symm (by simp)

theorem valueSet_one : valueSet 1 = {s | ∃ b : ℕ, 1 ≤ b ∧ s = ofList [(b : ℚ)]} := by
  ext s
  simp only [mem_valueSet_succ, valueSet_zero, Set.mem_empty_iff_false, or_false,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, t, rfl, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, [], rfl, rfl⟩

/-- **The recursive description of the value sets**: `Γ_{n+1}` consists of the sequences `(b)`
with `b` a positive integer, which make up `Γ₁`, and the sequences `(b, t/(b − 1)!)` with `b` a
positive integer and `t ∈ Γ_n`. -/
theorem valueSet_succ (n : ℕ) : valueSet (n + 1) = valueSet 1 ∪
    ⋃ b : ℕ, ⋃ (_ : 1 ≤ b),
      (fun t : Invariant => ofList ((b : ℚ) :: (((b - 1)! : ℚ)⁻¹ • t).toList)) '' valueSet n := by
  ext s
  simp only [valueSet_one, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨b, hb, t, rfl, rfl | ht⟩
    · exact .inl ⟨b, hb, rfl⟩
    · refine .inr ⟨b, hb, _, ht, ?_⟩
      rw [inv_smul_smul₀ (by positivity), toList_ofList]
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, t, ht, rfl⟩)
    · exact ⟨b, hb, [], rfl, .inl rfl⟩
    · refine ⟨b, hb, _, rfl, .inr ?_⟩
      rwa [ofList_toList, smul_inv_smul₀ (by positivity)]

theorem valueSet_subset_valueSet_succ (n : ℕ) : valueSet n ⊆ valueSet (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro s ⟨b, hb, t, rfl, ht⟩
    exact ⟨b, hb, t, rfl, ht.imp_right (@ih _)⟩

/-- The value sets increase with the dimension: `Γ_n ⊆ Γ_m` for `n ≤ m`. -/
theorem valueSet_mono : Monotone valueSet :=
  monotone_nat_of_le_succ valueSet_subset_valueSet_succ

/-! ### The orders of a sequence -/

namespace Invariant

/-- **The orders of a sequence.** For a sequence `(a₁, …, a_k)` of rationals, the sequence
`(b₁, …, b_k)` with `b₁ = a₁` and `bᵢ = aᵢ·∏_{j<i}(⌊bⱼ⌋₊ − 1)!`. On `Γ_n` the `bⱼ` are positive
integers, so that `⌊bⱼ⌋₊ = bⱼ`, and they are the orders of the iterated coefficient ideals that
the invariant normalises: `aᵢ = bᵢ/∏_{j<i}(bⱼ − 1)!`. -/
def denormalize (s : Invariant) : Invariant :=
  match s with
  | ⟨[]⟩ => ⊤
  | ⟨a :: t⟩ => ofList (a :: (denormalize ((((⌊a⌋₊ - 1)! : ℕ) : ℚ) • ofList t)).toList)
termination_by s.toList.length
decreasing_by simp

@[simp]
theorem denormalize_top : denormalize ⊤ = ⊤ := by
  rw [top_def, denormalize]
  exact top_def

@[simp]
theorem denormalize_ofList_cons (a : ℚ) (t : List ℚ) :
    denormalize (ofList (a :: t)) =
      ofList (a :: (denormalize (((⌊a⌋₊ - 1)! : ℚ) • ofList t)).toList) := by
  rw [denormalize]

@[simp]
theorem denormalize_eq_top_iff {s : Invariant} : denormalize s = ⊤ ↔ s = ⊤ := by
  rcases s with ⟨_ | ⟨a, t⟩⟩
  · simp
  · simp

@[simp]
theorem length_toList_denormalize (s : Invariant) :
    (denormalize s).toList.length = s.toList.length := by
  induction hn : s.toList.length generalizing s with
  | zero =>
    rcases s with ⟨_ | ⟨a, t⟩⟩
    · simp
    · simp at hn
  | succ n ih =>
    rcases s with ⟨_ | ⟨a, t⟩⟩
    · simp at hn
    · simp only [List.length_cons, add_left_inj] at hn
      rw [denormalize_ofList_cons, toList_ofList, List.length_cons, toList_ofList,
        ih _ (by simpa using hn)]

/-- Passing to the orders preserves the invariant order, at every rescaling of the first
argument; `denormalize_lt_denormalize_iff` is the case `c = 1`. -/
private theorem denormalize_smul_lt_denormalize_iff (s : List ℚ) :
    ∀ c : ℚ, 0 < c → ∀ t : Invariant,
      denormalize (c • ofList s) < denormalize t ↔ c • ofList s < t := by
  induction s with
  | nil => simp
  | cons a s ih =>
    intro c hc t
    rcases t with ⟨_ | ⟨b, t⟩⟩
    · simp [smul_ofList_cons]
    simp only [smul_ofList_cons, denormalize_ofList_cons, ofList_cons_lt_ofList_cons_iff,
      ofList_toList]
    refine or_congr_right (and_congr_right fun hab => ?_)
    subst hab
    have hf : (0 : ℚ) < ((⌊c * a⌋₊ - 1)! : ℚ) := by positivity
    rw [smul_smul, ih _ (mul_pos hf hc), mul_smul, (strictMono_smul_left_of_pos hf).lt_iff_lt]

/-- **Passing to the orders preserves and reflects the invariant order**
(Abramovich–Temkin–Włodarczyk, §5.1). -/
@[simp]
theorem denormalize_lt_denormalize_iff {s t : Invariant} :
    denormalize s < denormalize t ↔ s < t := by
  -- On two sequences with the same first `i − 1` entries the factor `∏_{j<i}(bⱼ − 1)!` is the
  -- same positive number.
  simpa using denormalize_smul_lt_denormalize_iff s.toList 1 one_pos t

theorem strictMono_denormalize : StrictMono denormalize := fun _ _ h =>
  denormalize_lt_denormalize_iff.mpr h

/-- Every sequence is the sequence of orders of a sequence: for `(b₁, …, b_k)` take
`aᵢ = bᵢ/∏_{j<i}(⌊bⱼ⌋₊ − 1)!`. -/
theorem denormalize_surjective : Function.Surjective denormalize := by
  intro u
  induction hn : u.toList.length generalizing u with
  | zero => exact ⟨⊤, by simpa [eq_comm] using hn⟩
  | succ n ih =>
    rcases u with ⟨_ | ⟨b, u⟩⟩
    · simp at hn
    obtain ⟨s, hs⟩ := ih (ofList u) (by simpa using hn)
    have hf : ((⌊b⌋₊ - 1)! : ℚ) ≠ 0 := by positivity
    refine ⟨ofList (b :: (((⌊b⌋₊ - 1)! : ℚ)⁻¹ • s).toList), ?_⟩
    rw [denormalize_ofList_cons, ofList_toList, smul_inv_smul₀ hf, hs, toList_ofList]

/-- Passing to the orders, as an order automorphism of the invariants. -/
noncomputable def denormalizeOrderIso : Invariant ≃o Invariant :=
  strictMono_denormalize.orderIsoOfSurjective denormalize denormalize_surjective

@[simp]
theorem denormalizeOrderIso_apply (s : Invariant) : denormalizeOrderIso s = denormalize s := (rfl)

@[simp]
theorem denormalize_le_denormalize_iff {s t : Invariant} :
    denormalize s ≤ denormalize t ↔ s ≤ t :=
  denormalizeOrderIso.le_iff_le

theorem denormalize_injective : Function.Injective denormalize :=
  denormalizeOrderIso.injective

@[simp]
theorem denormalize_inj {s t : Invariant} : denormalize s = denormalize t ↔ s = t :=
  denormalize_injective.eq_iff

end Invariant

/-- The sequences of positive integers with between `1` and `n` entries. -/
def positiveIntegerSeqs (n : ℕ) : Set Invariant :=
  {u | u ≠ ⊤ ∧ u.toList.length ≤ n ∧ ∀ b ∈ u.toList, ∃ m : ℕ, 1 ≤ m ∧ b = m}

theorem mem_positiveIntegerSeqs {n : ℕ} {u : Invariant} :
    u ∈ positiveIntegerSeqs n ↔
      u ≠ ⊤ ∧ u.toList.length ≤ n ∧ ∀ b ∈ u.toList, ∃ m : ℕ, 1 ≤ m ∧ b = m := (Iff.rfl)

@[simp]
theorem positiveIntegerSeqs_zero : positiveIntegerSeqs 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u ⟨hu, hl, _⟩ => hu ?_
  rwa [Nat.le_zero, List.length_eq_zero_iff, toList_eq_nil_iff] at hl

@[simp]
theorem top_notMem_positiveIntegerSeqs (n : ℕ) : ⊤ ∉ positiveIntegerSeqs n := by
  simp [mem_positiveIntegerSeqs]

theorem ofList_cons_mem_positiveIntegerSeqs_succ_iff {n : ℕ} {a : ℚ} {u : List ℚ} :
    ofList (a :: u) ∈ positiveIntegerSeqs (n + 1) ↔
      (∃ m : ℕ, 1 ≤ m ∧ a = m) ∧ (u = [] ∨ ofList u ∈ positiveIntegerSeqs n) := by
  cases u <;> simp [mem_positiveIntegerSeqs, and_left_comm]

/-- **The closed form of the value sets** (Abramovich–Temkin–Włodarczyk, §5.1): a sequence lies
in `Γ_n` exactly when it has between `1` and `n` entries and its orders `b₁ = a₁` and
`bᵢ = aᵢ·∏_{j<i}(bⱼ − 1)!` are positive integers. In particular the denominator of each entry
divides a number determined by the entries before it. -/
theorem mem_valueSet_iff {n : ℕ} {s : Invariant} :
    s ∈ valueSet n ↔ denormalize s ∈ positiveIntegerSeqs n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rcases s with ⟨_ | ⟨a, t⟩⟩
    · simp
    rw [ofList_cons_mem_valueSet_succ_iff, denormalize_ofList_cons,
      ofList_cons_mem_positiveIntegerSeqs_succ_iff, ofList_toList, ← ih]
    simp only [toList_eq_nil_iff, denormalize_eq_top_iff, smul_eq_top_iff, ofList_eq_top_iff]
    constructor
    · rintro ⟨m, hm, rfl, ht⟩
      exact ⟨⟨m, hm, rfl⟩, by rwa [Nat.floor_natCast]⟩
    · rintro ⟨⟨m, hm, rfl⟩, ht⟩
      exact ⟨m, hm, rfl, by rwa [Nat.floor_natCast] at ht⟩

/-- **Passing to the orders maps `Γ_n` onto the sequences of positive integers** with between
`1` and `n` entries. With `denormalize_lt_denormalize_iff` this makes it an isomorphism, for the
invariant order, of `Γ_n` onto that set (Abramovich–Temkin–Włodarczyk, §5.1). -/
theorem image_denormalize_valueSet (n : ℕ) :
    denormalize '' valueSet n = positiveIntegerSeqs n := by
  ext u
  obtain ⟨s, rfl⟩ := denormalize_surjective u
  simp [denormalize_injective.mem_set_image, mem_valueSet_iff]

/-! ### Well-ordering -/

/-- The value sets `Γ_n` are well-founded for the invariant order. The bound on the length is
needed: `(1) > (1, 1) > (1, 1, 1) > ⋯` is an infinite descending chain in the union of all `Γ_n`.
-/
theorem isWF_valueSet (n : ℕ) : (valueSet n).IsWF := by
  -- By induction on `n`: the first entries are positive integers, and the tails after a first
  -- entry `b` are `()` and the sequences `t` with `(b − 1)!·t ∈ Γ_n`.
  induction n with
  | zero => simp
  | succ n ih =>
    refine isWF_of_forall_eq_ofList_cons (H := Set.range ((↑) : ℕ → ℚ))
      (T := fun a => insert ⊤ {t | ((⌊a⌋₊ - 1)! : ℚ) • t ∈ valueSet n}) ?_ (fun a _ => ?_) ?_
    · simpa [Set.image_univ] using
        ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone
          Nat.mono_cast).isWF
    · have hf : (0 : ℚ) < ((⌊a⌋₊ - 1)! : ℚ) := by positivity
      refine Set.isWF_insert.mpr ?_
      have h : ((((⌊a⌋₊ - 1)! : ℚ) • ·) '' {t | ((⌊a⌋₊ - 1)! : ℚ) • t ∈ valueSet n}).IsWF :=
        ih.mono (by rintro _ ⟨t, ht, rfl⟩; exact ht)
      exact (Set.wellFoundedOn_image.mp h).mono' fun s _ t _ hst => smul_lt_smul_of_pos_left hst hf
    · rintro s ⟨b, -, t, rfl, ht⟩
      refine ⟨b, ⟨b, rfl⟩, ofList t, ?_, rfl⟩
      rcases ht with rfl | ht
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (by simpa using ht)

/-- **The values of the invariant are well-ordered** (Abramovich–Temkin–Włodarczyk, §5.1 and
Theorem 1.2.2). The set `Γ_n ∪ {(0), ()}` is well-founded for the invariant order: every
strictly decreasing sequence in `Γ_n ∪ {(0), ()}` is finite. The same holds for the invariants of
ideals in dimension `n` once they are shown to lie in this set, as in Theorem 1.2.2 there. -/
theorem isWF_valueSet_union (n : ℕ) : (valueSet n ∪ {ofList [0], ⊤}).IsWF :=
  (isWF_valueSet n).union (Set.toFinite _).isWF

/-- `(0)`, the invariant of the unit ideal, lies below every element of `Γ_n`. -/
theorem ofList_singleton_zero_lt_of_mem_valueSet {n : ℕ} {s : Invariant} (hs : s ∈ valueSet n) :
    ofList [0] < s := by
  cases n with
  | zero => simp at hs
  | succ n =>
    obtain ⟨b, hb, t, rfl, -⟩ := hs
    exact ofList_singleton_zero_lt_ofList_cons (by exact_mod_cast hb) t

/-- `(0)`, the invariant of the unit ideal, is the least element of `Γ_n ∪ {(0), ()}`. -/
theorem isLeast_valueSet_union (n : ℕ) :
    IsLeast (valueSet n ∪ {ofList [0], ⊤}) (ofList [0]) := by
  refine ⟨.inr (.inl rfl), ?_⟩
  rintro s (hs | rfl | rfl)
  · exact (ofList_singleton_zero_lt_of_mem_valueSet hs).le
  · exact le_rfl
  · exact le_top

/-- `()`, the invariant of the zero ideal, is the largest element of `Γ_n ∪ {(0), ()}`. -/
theorem isGreatest_valueSet_union (n : ℕ) : IsGreatest (valueSet n ∪ {ofList [0], ⊤}) ⊤ :=
  ⟨.inr (.inr rfl), fun _ _ => le_top⟩

end TauCeti.WeightedResolution
