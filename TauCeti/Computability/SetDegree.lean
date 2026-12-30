/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Comparable
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.Computability.Jump.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Computability.FriedbergMuchnik.Basic
import TauCeti.Computability.RE

/-!
# The degrees of sets

Mathlib's `TuringDegree` is the quotient of the partial functions `ℕ →. ℕ` by Turing equivalence.
The **set degrees** `TauCeti.SetDegree` are the elements of `TuringDegree` represented by the oracle
`A.oracle` of a set `A : Set ℕ`, with the inherited order. This is the carrier `D` of the classical
theory of the Turing degrees. The degrees of partial functions are not a substitute for it: among
them no degree of a set covers the least degree (`Set.not_bot_covBy_toAntisymmetrization_oracle`),
so no set degree is minimal in `TuringDegree`, and minimal set degrees must be studied in the order
of `SetDegree`.

If `A` is a noncomputable set, one of `A` and `Aᶜ`, say `X`, is not c.e.; then
`PFun.res (fun _ => 0) X` is computable from `A`, is not partial computable, and does not compute
`A`, because the constant `0` extends it (`TuringReducible.computablePred_of_oracle_res`).
So its degree lies strictly between `⊥` and the degree of `A`. Taking for `X` the complement of the
halting set gives a degree above `⊥` that bounds no nonzero degree of a set.

The set degrees are closed under the join of `TuringDegree`, which is the degree of the parity
join of two sets, and contain its least element, the degree of the computable sets, so they form a
join-semilattice with a least element. The jump of a set induces the jump of set degrees, a
strictly inflationary monotone operation. There are continuum many set degrees, and below each
degree lie only countably many, because each set computable from a given oracle is computed by one
of countably many programs.

The degree `0′` of the halting set bounds every **c.e. degree**, the degree of a c.e. set. The
c.e. degrees contain `⊥` and `0′` and are closed under joins, and by the Friedberg–Muchnik theorem
they are not linearly ordered.

The degree-structure notions of the theory are stated in the set degrees. A **minimal degree** is
an atom (`IsAtom`, that is `⊥ ⋖ d`), the degree of a noncomputable set computing only computable
sets and sets of its own degree. Two degrees form a **minimal pair** when both are nonzero and
`⊥` is their only common lower bound, and two degrees form an **exact pair** for a sequence
`a₀, a₁, …` when the degrees below both are exactly the degrees below some `aₙ`. If a sequence
without a greatest term has an exact pair, the sequence has no least upper bound and the members
of the pair have no greatest lower bound.

## Main definitions

* `TauCeti.SetDegree`: the degrees of sets of naturals.
* `TauCeti.SetDegree.of`: the degree of a set.
* `TauCeti.SetDegree.toTuringDegree`: the order embedding of the set degrees into `TuringDegree`.
* `TauCeti.SetDegree.jump`: the jump of set degrees.
* `TauCeti.SetDegree.zeroJump`: the degree `0′` of the halting set.
* `TauCeti.SetDegree.IsCE`: the property of being the degree of a c.e. set.
* `TauCeti.SetDegree.IsExactPair`: two degrees form an exact pair for a sequence of degrees.
* `TauCeti.SetDegree.IsMinimalPair`: two nonzero degrees whose only common lower bound is `⊥`.

## Main results

* `TauCeti.SetDegree.of_le_of`, `TauCeti.SetDegree.of_eq_of`: the order and equality of set
  degrees are Turing reducibility and Turing equivalence of sets.
* `TauCeti.SetDegree.of_turingJoin`, `TauCeti.SetDegree.of_empty`,
  `TauCeti.SetDegree.of_eq_bot_iff`: the join, the least degree, and the computable sets.
* `TauCeti.SetDegree.jump_of`, `TauCeti.SetDegree.lt_jump`, `TauCeti.SetDegree.jump_mono`,
  `TauCeti.SetDegree.zeroJump_le_jump`, `TauCeti.SetDegree.jump_ne_bot`: the jump of the degree
  of a set is the degree of its jump; the jump is strictly inflationary and monotone, always lies
  above `0′`, and is never `⊥`.
* `TauCeti.SetDegree.countable_Iic`, `TauCeti.SetDegree.mk_eq_continuum`: every set degree has only
  countably many degrees below it, and there are continuum many set degrees.
* `TauCeti.SetDegree.IsCE.le_zeroJump`, `TauCeti.SetDegree.isCE_bot`,
  `TauCeti.SetDegree.isCE_zeroJump`, `TauCeti.SetDegree.IsCE.sup`: every c.e. degree lies below
  `0′`; `⊥` and `0′` are c.e. degrees; the c.e. degrees are closed under joins.
* `TauCeti.SetDegree.exists_isCE_incompRel`: two incomparable c.e. degrees.
* `TauCeti.SetDegree.isAtom_of_iff`, `TauCeti.SetDegree.isMinimalPair_of_iff`,
  `TauCeti.SetDegree.isExactPair_of_iff`: minimal degrees, minimal pairs and exact pairs read on
  sets.
* `TauCeti.SetDegree.IsExactPair.not_isLUB`, `TauCeti.SetDegree.IsExactPair.not_isGLB`: a
  sequence without a greatest term that has an exact pair has no least upper bound, and the
  members of the pair have no greatest lower bound; `TauCeti.SetDegree.isExactPair_iff_isGLB`:
  for a sequence with a greatest term `d`, the exact pairs are the pairs with meet `d`.
* `TauCeti.SetDegree.IsMinimalPair.not_le`: the members of a minimal pair are incomparable.
* `TauCeti.exists_toAntisymmetrization_mem_Ioo_oracle`,
  `Set.not_bot_covBy_toAntisymmetrization_oracle`: no degree of a set covers `⊥` among the degrees
  of partial functions.
* `TauCeti.exists_bot_lt_forall_toAntisymmetrization_oracle_eq_bot_of_le`: a degree of a partial
  function above `⊥` below which the only degree of a set is `⊥`.

## References

* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft of 2015, Chapter 3,
  Theorem 3.0.15, and Chapter 5, Theorems 5.2.9 and 5.2.14 (minimal pairs and exact pairs).
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapters III and V.
-/

public section

open scoped Computability

namespace TauCeti

/-- The **set degrees**: the Turing degrees of partial functions that contain the oracle of a set
of naturals. -/
@[expose] def SetDegree : Type :=
  {d : TuringDegree // ∃ A : Set ℕ, toAntisymmetrization TuringReducible A.oracle = d}

namespace SetDegree

/-- The set degrees are a join-semilattice: the join of the degrees of `A` and `B` is the degree of
their parity join. -/
instance : SemilatticeSup SetDegree :=
  Subtype.semilatticeSup fun _ _ ⟨A, hA⟩ ⟨B, hB⟩ =>
    ⟨A.turingJoin B, by
      rw [← hA, ← hB]
      exact TuringDegree.toAntisymmetrization_oracle_turingJoin A B⟩

/-- The least set degree is the degree of the computable sets. -/
noncomputable instance : OrderBot SetDegree :=
  Subtype.orderBot ⟨∅, toAntisymmetrization_oracle_empty⟩

/-- The degree of a set of naturals. -/
noncomputable def of (A : Set ℕ) : SetDegree :=
  ⟨toAntisymmetrization TuringReducible A.oracle, A, rfl⟩

/-- The set degrees, as degrees of partial functions. -/
def toTuringDegree : SetDegree ↪o TuringDegree :=
  OrderEmbedding.subtype _

/-- The degree of a set, as a degree of partial functions, is the degree of its oracle. -/
@[simp]
theorem toTuringDegree_of (A : Set ℕ) :
    toTuringDegree (of A) = toAntisymmetrization TuringReducible A.oracle :=
  (rfl)

/-- The join of set degrees is their join as degrees of partial functions. -/
@[simp]
theorem toTuringDegree_sup (d e : SetDegree) :
    toTuringDegree (d ⊔ e) = toTuringDegree d ⊔ toTuringDegree e :=
  (rfl)

/-- The least set degree is the least degree of partial functions. -/
@[simp]
theorem toTuringDegree_bot : toTuringDegree ⊥ = ⊥ :=
  (rfl)

/-- Every set degree is the degree of a set. -/
theorem of_surjective : Function.Surjective of := fun d => by
  obtain ⟨A, hA⟩ := d.property
  exact ⟨A, Subtype.ext hA⟩

/-- To prove a property of all set degrees, it suffices to prove it for the degree of every
set. -/
@[elab_as_elim]
theorem ind {motive : SetDegree → Prop} (h : ∀ A, motive (of A)) (d : SetDegree) : motive d := by
  obtain ⟨A, rfl⟩ := of_surjective d
  exact h A

variable {A B : Set ℕ}

/-- The order on the degrees of sets is Turing reducibility. -/
@[simp]
theorem of_le_of : of A ≤ of B ↔ A.oracle ≤ᵀ B.oracle := by
  rw [← toTuringDegree.le_iff_le, toTuringDegree_of, toTuringDegree_of, turingDegree_le_iff]

/-- Two sets have the same degree exactly when they are Turing equivalent. -/
@[simp]
theorem of_eq_of : of A = of B ↔ A.oracle ≡ᵀ B.oracle :=
  ⟨fun h => ⟨of_le_of.1 h.le, of_le_of.1 h.ge⟩,
    fun h => le_antisymm (of_le_of.2 h.1) (of_le_of.2 h.2)⟩

/-- The degree of the parity join of two sets is the join of their degrees. -/
@[simp]
theorem of_turingJoin (A B : Set ℕ) : of (A.turingJoin B) = of A ⊔ of B :=
  toTuringDegree.injective <| by
    simpa using TuringDegree.toAntisymmetrization_oracle_turingJoin A B

/-- The degree of the empty set is the least set degree. -/
@[simp]
theorem of_empty : of ∅ = ⊥ :=
  toTuringDegree.injective <| by simp

/-- The degree of a set is the least set degree exactly when the set is computable. -/
@[simp]
theorem of_eq_bot_iff : of A = ⊥ ↔ ComputablePred (· ∈ A) := by
  rw [← toTuringDegree.injective.eq_iff, toTuringDegree_of, toTuringDegree_bot,
    toAntisymmetrization_eq_bot_iff, Set.partrec_oracle_iff]

/-- A set and its complement have the same degree. -/
@[simp]
theorem of_compl (A : Set ℕ) : of Aᶜ = of A :=
  toTuringDegree.injective <| by simp

/-! ### The jump -/

/-- The **jump** of a set degree: the degree of the jump of any set of that degree. -/
noncomputable def jump (d : SetDegree) : SetDegree :=
  of (of_surjective d).choose.jump

/-- The jump of the degree of `A` is the degree of the jump of `A`. -/
@[simp]
theorem jump_of (A : Set ℕ) : jump (of A) = of A.jump :=
  of_eq_of.2 (Set.turingEquivalent_jump_jump (of_eq_of.1 (of_surjective (of A)).choose_spec))

/-- The jump is strictly inflationary. -/
theorem lt_jump (d : SetDegree) : d < jump d := by
  induction d using ind with | h A
  rw [jump_of, lt_iff_le_not_ge, of_le_of, of_le_of]
  exact ⟨Set.turingReducible_jump A, Set.not_jump_turingReducible A⟩

/-- The jump is monotone. -/
theorem jump_mono : Monotone jump := fun d e h => by
  induction d using ind with | h A
  induction e using ind with | h B
  rw [jump_of, jump_of, of_le_of]
  exact Set.turingReducible_jump_jump (of_le_of.1 h)

/-- The degree of the `n`-th jump of `A` is the `n`-th jump of the degree of `A`. -/
theorem of_iterate_jump (A : Set ℕ) (n : ℕ) : of (Set.jump^[n] A) = jump^[n] (of A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, jump_of]

/-- The iterated jumps of a set degree strictly increase. -/
theorem strictMono_iterate_jump (d : SetDegree) : StrictMono fun n => jump^[n] d :=
  strictMono_nat_of_lt_succ fun n => by
    simpa only [Function.iterate_succ_apply'] using lt_jump (jump^[n] d)

/-! ### Countability -/

/-- Below every set degree lie only countably many set degrees. -/
theorem countable_Iic (d : SetDegree) : (Set.Iic d).Countable := by
  induction d using ind with | h B
  refine (((PFun.countable_setOf_turingReducible B.oracle).preimage Set.oracle_injective).image
    of).mono fun d (hd : d ≤ of B) => ?_
  induction d using ind with | h A
  exact ⟨A, of_le_of.1 hd, rfl⟩

/-- There are **continuum many set degrees**. -/
theorem mk_eq_continuum : Cardinal.mk SetDegree = Cardinal.continuum := by
  refine le_antisymm (Cardinal.mk_set_nat ▸ Cardinal.mk_le_of_surjective of_surjective) ?_
  -- each degree contains only countably many sets, so `Set ℕ` has at most `#SetDegree * ℵ₀`
  -- elements
  have hfib (d : SetDegree) : Cardinal.mk (of ⁻¹' {d}) ≤ Cardinal.aleph0 := by
    refine Cardinal.le_aleph0_iff_set_countable.2 <|
      ((PFun.countable_setOf_turingReducible (of_surjective d).choose.oracle).preimage
        Set.oracle_injective).mono fun A (hA : of A = d) => ?_
    exact of_le_of.1 (hA.trans (of_surjective d).choose_spec.symm).le
  have h := (Cardinal.mk_set_nat ▸ Cardinal.mk_le_mk_mul_of_mk_preimage_le of hfib).trans
    (Cardinal.mul_le_max _ _)
  rw [max_assoc, max_self, le_max_iff] at h
  exact h.resolve_right Cardinal.aleph0_lt_continuum.not_ge

/-! ### The degree `0′` and the c.e. degrees -/

/-- The degree `0′` of the halting set `(∅ : Set ℕ).jump`. -/
noncomputable def zeroJump : SetDegree :=
  of (∅ : Set ℕ).jump

/-- `0′` is the degree of the halting set. -/
@[simp]
theorem of_jump_empty : of (∅ : Set ℕ).jump = zeroJump :=
  (rfl)

/-- `0′` is the jump of the least degree. -/
@[simp]
theorem jump_bot : jump ⊥ = zeroJump := by
  rw [← of_empty, jump_of, of_jump_empty]

/-- Every jump lies above `0′`. -/
theorem zeroJump_le_jump (b : SetDegree) : zeroJump ≤ jump b :=
  jump_bot.symm.trans_le (jump_mono bot_le)

/-- No jump is `⊥`. -/
theorem jump_ne_bot (b : SetDegree) : jump b ≠ ⊥ := by
  intro h
  have := (zeroJump_le_jump b).trans_eq h
  exact (jump_bot ▸ lt_jump (⊥ : SetDegree)).not_ge this

/-- A set degree is **c.e.** when it is the degree of a c.e. set. -/
def IsCE (d : SetDegree) : Prop :=
  ∃ A : Set ℕ, REPred (· ∈ A) ∧ of A = d

/-- A set degree is c.e. exactly when it is the degree of some c.e. set. -/
theorem isCE_iff {d : SetDegree} : IsCE d ↔ ∃ A : Set ℕ, REPred (· ∈ A) ∧ of A = d :=
  Iff.rfl

/-- The degree of a c.e. set is c.e. -/
theorem isCE_of (hA : REPred (· ∈ A)) : IsCE (of A) :=
  ⟨A, hA, rfl⟩

/-- Every c.e. degree lies below `0′`. -/
theorem IsCE.le_zeroJump {d : SetDegree} (hd : IsCE d) : d ≤ zeroJump := by
  obtain ⟨A, hA, rfl⟩ := hd
  exact of_le_of.2 (Set.turingReducible_jump_of_rePred ∅ hA)

/-- The least degree is c.e. -/
@[simp]
theorem isCE_bot : IsCE ⊥ :=
  of_empty ▸ isCE_of ((Set.turingReducible_empty_iff ∅).1 .rfl).to_re

/-- `0′` is c.e. -/
@[simp]
theorem isCE_zeroJump : IsCE zeroJump :=
  isCE_of Set.rePred_mem_jump_empty

/-- The c.e. degrees are closed under joins. -/
theorem IsCE.sup {d e : SetDegree} (hd : IsCE d) (he : IsCE e) : IsCE (d ⊔ e) := by
  obtain ⟨A, hA, rfl⟩ := hd
  obtain ⟨B, hB, rfl⟩ := he
  exact of_turingJoin A B ▸ isCE_of (Set.rePred_mem_turingJoin hA hB)

/-- **The c.e. degrees are not linearly ordered**: the Friedberg–Muchnik theorem gives two
incomparable c.e. degrees. -/
theorem exists_isCE_incompRel : ∃ d e : SetDegree, IsCE d ∧ IsCE e ∧ IncompRel (· ≤ ·) d e := by
  obtain ⟨A, B, hA, hB, hAB, hBA⟩ := friedberg_muchnik
  exact ⟨of A, of B, isCE_of hA, isCE_of hB, fun h => hAB (of_le_of.1 h),
    fun h => hBA (of_le_of.1 h)⟩

/-! ### Exact pairs, minimal degrees and minimal pairs

A **minimal degree** is a set degree `d` with `⊥ ⋖ d`; this is Mathlib's `IsAtom d`
(`bot_covBy_iff`), and `TauCeti.SetDegree.isAtom_of_iff` reads it on the degree of a set. -/

variable {C : Set ℕ} {a : ℕ → SetDegree} {b c d e x : SetDegree}

/-- The degree of `A` is **minimal** exactly when `A` is not computable and every set computable
from `A` is computable or computes `A`. -/
theorem isAtom_of_iff : IsAtom (of A) ↔ ¬ComputablePred (· ∈ A) ∧
    ∀ X : Set ℕ, X.oracle ≤ᵀ A.oracle → ComputablePred (· ∈ X) ∨ A.oracle ≤ᵀ X.oracle := by
  simp only [isAtom_iff_le_of_ge, ne_eq, of_eq_bot_iff, of_surjective.forall, of_le_of,
    or_iff_not_imp_left]
  exact and_congr_right fun _ => forall_congr' fun _ => Imp.swap

/-- The set degrees `b` and `c` form an **exact pair** for the sequence `a` when the degrees below
both `b` and `c` are exactly the degrees below some `a n`: the common lower bounds of `b` and `c`
form the ideal generated by the sequence. -/
def IsExactPair (a : ℕ → SetDegree) (b c : SetDegree) : Prop :=
  ∀ x, x ≤ b ∧ x ≤ c ↔ ∃ n, x ≤ a n

/-- Two set degrees `d` and `e` form a **minimal pair** when both are nonzero and `⊥` is their only
common lower bound. -/
def IsMinimalPair (d e : SetDegree) : Prop :=
  ⊥ < d ∧ ⊥ < e ∧ Disjoint d e

/-- The defining property of an exact pair. -/
theorem isExactPair_iff :
    IsExactPair a b c ↔ ∀ x, x ≤ b ∧ x ≤ c ↔ ∃ n, x ≤ a n :=
  Iff.rfl

/-- `b` and `c` form an exact pair for `a` exactly when both bound every `a n` and every common
lower bound of `b` and `c` lies below some `a n`. -/
theorem isExactPair_iff_forall_le : IsExactPair a b c ↔
    (∀ n, a n ≤ b ∧ a n ≤ c) ∧ ∀ x, x ≤ b → x ≤ c → ∃ n, x ≤ a n :=
  ⟨fun h => ⟨fun n => (h (a n)).2 ⟨n, le_rfl⟩, fun x hb hc => (h x).1 ⟨hb, hc⟩⟩,
    fun ⟨hle, h⟩ x => ⟨fun hx => h x hx.1 hx.2,
      fun ⟨n, hn⟩ => ⟨hn.trans (hle n).1, hn.trans (hle n).2⟩⟩⟩

/-- `b` and `c` form an exact pair for `a` exactly when the common lower bounds of `b` and `c` are
the degrees below some `a n`. -/
theorem isExactPair_iff_lowerBounds :
    IsExactPair a b c ↔ lowerBounds {b, c} = ⋃ n, Set.Iic (a n) := by
  simp [isExactPair_iff, Set.ext_iff, lowerBounds_insert]

namespace IsExactPair

/-- Every term of the sequence lies below the first member of an exact pair. -/
theorem le_left (h : IsExactPair a b c) (n : ℕ) : a n ≤ b :=
  ((isExactPair_iff_forall_le.1 h).1 n).1

/-- Every term of the sequence lies below the second member of an exact pair. -/
theorem le_right (h : IsExactPair a b c) (n : ℕ) : a n ≤ c :=
  ((isExactPair_iff_forall_le.1 h).1 n).2

/-- A common lower bound of an exact pair lies below some term of the sequence. -/
theorem exists_le (h : IsExactPair a b c) (hb : x ≤ b) (hc : x ≤ c) : ∃ n, x ≤ a n :=
  (h x).1 ⟨hb, hc⟩

/-- The members of an exact pair may be exchanged. -/
theorem symm (h : IsExactPair a b c) : IsExactPair a c b :=
  fun x => and_comm.trans (h x)

/-- If the terms of the sequence have no greatest one, they have no least upper bound in the set
degrees as soon as they have an exact pair. -/
theorem not_isLUB (h : IsExactPair a b c) (ha : ∀ d, ¬IsGreatest (Set.range a) d) (u : SetDegree) :
    ¬IsLUB (Set.range a) u := fun hu => by
  obtain ⟨n, hn⟩ := h.exists_le (hu.2 fun _ ⟨m, hm⟩ => hm ▸ h.le_left m)
    (hu.2 fun _ ⟨m, hm⟩ => hm ▸ h.le_right m)
  exact ha (a n) ⟨⟨n, rfl⟩, fun _ hy => (hu.1 hy).trans hn⟩

/-- If the terms of the sequence have no greatest one, the members of an exact pair have no
greatest lower bound in the set degrees. -/
theorem not_isGLB (h : IsExactPair a b c) (ha : ∀ d, ¬IsGreatest (Set.range a) d) (g : SetDegree) :
    ¬IsGLB {b, c} g := fun hg => by
  obtain ⟨n, hn⟩ := h.exists_le (hg.1 (Set.mem_insert b {c})) (hg.1 (Set.mem_insert_of_mem b rfl))
  refine ha (a n) ⟨⟨n, rfl⟩, ?_⟩
  rintro _ ⟨m, rfl⟩
  refine (hg.2 ?_).trans hn
  simp [lowerBounds_insert, h.le_left m, h.le_right m]

end IsExactPair

/-- `b` and `c` form an exact pair for `a` exactly when `c` and `b` do. -/
theorem isExactPair_comm : IsExactPair a b c ↔ IsExactPair a c b :=
  ⟨IsExactPair.symm, IsExactPair.symm⟩

/-- If the terms of the sequence have a greatest one `d`, the exact pairs for the sequence are the
pairs whose greatest lower bound is `d`. -/
theorem isExactPair_iff_isGLB (hd : IsGreatest (Set.range a) d) :
    IsExactPair a b c ↔ IsGLB {b, c} d := by
  obtain ⟨⟨m, rfl⟩, hm⟩ := hd
  rw [isExactPair_iff_lowerBounds]
  refine ⟨fun h => ⟨h ▸ Set.mem_iUnion.2 ⟨m, Set.mem_Iic.2 le_rfl⟩, fun x hx => ?_⟩, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (h ▸ hx)
    exact hn.trans (hm ⟨n, rfl⟩)
  · refine (Set.ext fun x => ⟨fun hx => Set.mem_iUnion.2 ⟨m, h.2 hx⟩, fun hx => ?_⟩)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact fun y hy => (hn.trans (hm ⟨n, rfl⟩)).trans (h.1 hy)

/-- An exact pair for a sequence of degrees of sets, read on sets: the sets computable from both
`B` and `C` are exactly the sets computable from some `A n`. -/
theorem isExactPair_of_iff {A : ℕ → Set ℕ} :
    IsExactPair (fun n => of (A n)) (of B) (of C) ↔
      ∀ X : Set ℕ, X.oracle ≤ᵀ B.oracle ∧ X.oracle ≤ᵀ C.oracle ↔ ∃ n, X.oracle ≤ᵀ (A n).oracle := by
  simp [isExactPair_iff, of_surjective.forall]

/-- The defining property of a minimal pair. -/
theorem isMinimalPair_iff : IsMinimalPair d e ↔ ⊥ < d ∧ ⊥ < e ∧ Disjoint d e :=
  Iff.rfl

namespace IsMinimalPair

/-- The first member of a minimal pair is nonzero. -/
theorem bot_lt_left (h : IsMinimalPair d e) : ⊥ < d :=
  h.1

/-- The second member of a minimal pair is nonzero. -/
theorem bot_lt_right (h : IsMinimalPair d e) : ⊥ < e :=
  h.2.1

/-- The only common lower bound of a minimal pair is `⊥`. -/
protected theorem disjoint (h : IsMinimalPair d e) : Disjoint d e :=
  h.2.2

/-- The members of a minimal pair may be exchanged. -/
theorem symm (h : IsMinimalPair d e) : IsMinimalPair e d :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- **Comparable degrees never form a minimal pair**: the smaller one would be a nonzero common
lower bound. -/
theorem not_le (h : IsMinimalPair d e) : ¬d ≤ e := fun hde =>
  h.1.ne' (h.2.2.eq_bot_of_le hde)

/-- The second member of a minimal pair does not lie below the first. -/
theorem not_ge (h : IsMinimalPair d e) : ¬e ≤ d :=
  h.symm.not_le

/-- A nonzero degree below a member of a minimal pair forms a minimal pair with the other
member. -/
theorem mono_left (h : IsMinimalPair d e) (hx : ⊥ < x) (hxd : x ≤ d) : IsMinimalPair x e :=
  ⟨hx, h.2.1, h.2.2.mono_left hxd⟩

/-- A nonzero degree below a member of a minimal pair forms a minimal pair with the other
member. -/
theorem mono_right (h : IsMinimalPair d e) (hx : ⊥ < x) (hxe : x ≤ e) : IsMinimalPair d x :=
  (h.symm.mono_left hx hxe).symm

end IsMinimalPair

/-- `d` and `e` form a minimal pair exactly when `e` and `d` do. -/
theorem isMinimalPair_comm : IsMinimalPair d e ↔ IsMinimalPair e d :=
  ⟨IsMinimalPair.symm, IsMinimalPair.symm⟩

/-- The degrees of `A` and `B` form a **minimal pair** exactly when neither set is computable and
every set computable from both `A` and `B` is computable. -/
theorem isMinimalPair_of_iff : IsMinimalPair (of A) (of B) ↔
    ¬ComputablePred (· ∈ A) ∧ ¬ComputablePred (· ∈ B) ∧
      ∀ X : Set ℕ, X.oracle ≤ᵀ A.oracle → X.oracle ≤ᵀ B.oracle → ComputablePred (· ∈ X) := by
  simp only [isMinimalPair_iff, bot_lt_iff_ne_bot, ne_eq, of_eq_bot_iff, Disjoint,
    of_surjective.forall, of_le_of, le_bot_iff]

end SetDegree

/-! ### Set degrees among the degrees of partial functions -/

/-- Below the degree of a noncomputable set `A` lies the degree of a partial function, strictly
above `⊥`: the function `PFun.res (fun _ => 0) X` for some `X ∈ {A, Aᶜ}` that is not c.e. -/
theorem exists_toAntisymmetrization_mem_Ioo_oracle {A : Set ℕ}
    (hA : ¬ComputablePred (· ∈ A)) :
    ∃ f : ℕ →. ℕ, toAntisymmetrization TuringReducible f ∈
      Set.Ioo ⊥ (toAntisymmetrization TuringReducible A.oracle) := by
  classical
  -- a set whose complement is also c.e. is computable
  obtain ⟨X, hXA, hXre⟩ : ∃ X : Set ℕ, X.oracle ≤ᵀ A.oracle ∧ ¬REPred (· ∈ X) := by
    by_contra! h
    exact hA (ComputablePred.computable_iff_re_compl_re.2
      ⟨h A .rfl, h Aᶜ (Set.oracle_compl_turingReducible A)⟩)
  refine ⟨PFun.res (fun _ => 0) X, bot_lt_iff_ne_bot.2 fun h => hXre ?_, lt_of_le_of_ne
    (turingDegree_le_iff.2 ((PFun.res_const_turingReducible_oracle X 0).trans hXA))
    fun h => hA (TuringReducible.computablePred_of_oracle_res (Computable.const 0) (X := X) ?_)⟩
  · exact (Computable.partrec_res_iff (Computable.const 0)).1
      (toAntisymmetrization_eq_bot_iff.1 h)
  · exact turingDegree_le_iff.1 h.ge

/-- **A degree of a partial function above `⊥` bounds no nonzero degree of a set.** The function
`PFun.res (fun _ => 0) Kᶜ`, for `K` the halting set, is not partial computable, but every set
computable from it is computable. -/
theorem exists_bot_lt_forall_toAntisymmetrization_oracle_eq_bot_of_le :
    ∃ f : ℕ →. ℕ, ⊥ < toAntisymmetrization TuringReducible f ∧
      ∀ B : Set ℕ, toAntisymmetrization TuringReducible B.oracle ≤
        toAntisymmetrization TuringReducible f →
          toAntisymmetrization TuringReducible B.oracle = ⊥ := by
  classical
  refine ⟨PFun.res (fun _ => 0) (∅ : Set ℕ).jumpᶜ, bot_lt_iff_ne_bot.2 fun h => ?_,
    fun B hB => toAntisymmetrization_eq_bot_iff.2 ((Set.partrec_oracle_iff B).2
      (TuringReducible.computablePred_of_oracle_res (Computable.const 0)
        (turingDegree_le_iff.1 hB)))⟩
  -- otherwise the complement of the halting set would be c.e.
  exact Set.not_computablePred_mem_jump ∅ (ComputablePred.computable_iff_re_compl_re.2
    ⟨Set.rePred_mem_jump_empty, (Computable.partrec_res_iff (Computable.const 0)).1
      (toAntisymmetrization_eq_bot_iff.1 h)⟩)

end TauCeti

/-- **No degree of a set covers `⊥`** among the degrees of partial functions. -/
theorem Set.not_bot_covBy_toAntisymmetrization_oracle (A : Set ℕ) :
    ¬⊥ ⋖ toAntisymmetrization TuringReducible A.oracle := fun h => by
  have hA : ¬ComputablePred (· ∈ A) := fun hc =>
    h.1.ne' (TauCeti.toAntisymmetrization_eq_bot_iff.2 ((Set.partrec_oracle_iff A).2 hc))
  obtain ⟨f, h₁, h₂⟩ := TauCeti.exists_toAntisymmetrization_mem_Ioo_oracle hA
  exact h.2 h₁ h₂
