/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Balanced and well-poised parameter lists, and Lerch's sum

A generalized hypergeometric series `_{q+1}F_q` with upper parameters `[a₁, …, a_{q+1}]` and lower
parameters `[b₁, …, b_q]` is *well-poised* if `a₁ + b₁ = ⋯ = a_q + b_q = a_{q+1} + 1`, *very
well-poised* if moreover `a₁ = b₁ + 1`, and *`k`-balanced* if some `aⱼ` is a nonpositive integer
(so that the numerator vanishes past a finite cutoff) and
`a₁ + ⋯ + a_{q+1} + k = b₁ + ⋯ + b_q` (DLMF 16.4.1–16.4.2; Andrews–Askey–Roy,
Defs. 3.3.1–3.3.2). Both predicates on lists include the shape of `_{q+1}F_q`: one more upper
than lower parameter. Well-poisedness depends on the order of the two lists: the
last upper parameter is the unpaired one, as in DLMF 16.4.1, and the others are paired with the
lower parameters in order. A list written with the unpaired upper parameter first must have that
entry moved to the end before applying `List.IsWellPoised`. Over a commutative parameter type,
balance does not depend on the order (`List.Perm.isBalanced_iff`). Balance alone does not ensure
that the retained terms of the ordinary series are defined when lower parameters are singular.

Lerch's sum (DLMF 16.4.2_5) is the telescoping evaluation

`∑_{k ≤ n} (a)ₖ/(c)ₖ = (c − 1)/(c − a − 1) · (1 − (a)_{n+1}/(c − 1)_{n+1})`

for `c − a − 1 ≠ 0` and `(c − 1)_{n+1} ≠ 0`, with the limiting form
`∑_{k ≤ n} (a)ₖ/(a + 1)ₖ = a ∑_{k ≤ n} 1/(a + k)` for `(a)_{n+1} ≠ 0`. Over `ℂ`, the latter
is `a (ψ(a + n + 1) − ψ(a))` when `a ∉ {0, −1, −2, …}`.

## Main definitions

* `List.IsWellPoised a b`: the upper list `a` and the lower list `b` are well-poised.
* `List.IsVeryWellPoised a b`: they are very well-poised.
* `List.IsBalanced k a b`: they are `k`-balanced.

## Main results

* `List.isWellPoised_append_singleton_iff`, `List.isWellPoised_iff_exists_append`: well-poisedness
  pairs the entries of `a` other than the last one `u` with those of `b`, each pair summing to
  `u + 1`.
* `List.IsWellPoised.sum_add_sum`: for a well-poised pair `a ++ [u]`, `b`, the sum of the paired
  parameters is `|b| (u + 1)`; this sum is invariant under reordering while the unpaired entry `u`
  is fixed.
* `List.isWellPoised_singleton_iff`, `List.isWellPoised_cons_cons_iff`: simp rules reducing
  well-poisedness of explicit lists pair by pair.
* `List.isVeryWellPoised_cons_cons_iff`: very well-poisedness adds `x = y + 1` for the first
  entries `x` of `a` and `y` of `b`.
* `List.isBalanced_neg_natCast_cons_iff`: balance of upper parameters headed by `−n`.
* `List.Perm.isBalanced_iff`: `k`-balancedness is invariant under permutations of both lists,
  and `List.IsBalanced.eq_sub`: the lists determine `k = ∑ b − ∑ a`.
* `TauCeti.sub_sub_one_mul_sum_range_ascPochhammer_eval_div`: the identity
  `(c − a − 1) ∑_{k ≤ n} (a)ₖ/(c)ₖ = c − 1 − (a)_{n+1}/(c)ₙ` for `(c)ₙ ≠ 0`.
* `TauCeti.sum_range_ascPochhammer_eval_div_eq`: Lerch's sum, DLMF 16.4.2_5.
* `TauCeti.sum_range_ascPochhammer_eval_div_add_one`: the limiting form
  `∑_{k ≤ n} (a)ₖ/(a + 1)ₖ = a ∑_{k ≤ n} 1/(a + k)` for `(a)_{n+1} ≠ 0`.
* `Complex.sum_range_ascPochhammer_eval_div_add_one_eq_mul_digamma_sub`: its digamma form
  `a (ψ(a + n + 1) − ψ(a))` for `a ∉ {0, −1, −2, …}`.

## Implementation notes

The parameters live in any type with the operations the definitions use; the sums live in a field
(`ℚ`, `ℝ`, `ℂ`, or a field of positive characteristic); the limiting form holds in any division
ring. The Pochhammer symbol `(x)ₖ` is
`(ascPochhammer K k).eval x`. The proofs of Lerch's sum are adapted from
`generalizedHypergeometric_finite_ratio_sum`, `generalizedHypergeometric_finite_ratio_sum_closed`
and `generalizedHypergeometric_finite_ratio_sum_limit` in
`DLMF/GeneralizedHypergeometric/TerminatingUnitArgument.lean`, and the definitions from
`IsWellPoised`, `IsVeryWellPoised` and `IsKBalanced` in
`DLMF/GeneralizedHypergeometric/Basic/ParametersAndSeries.lean`, of B. Braams, `lean-DLMF`
<https://github.com/bjbraams/lean-DLMF> (Apache-2.0); there the parameters are indexed by `Fin`.

## References

* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications 71, Cambridge University Press, 1999, Defs. 3.3.1–3.3.2, p. 140.
* NIST *Digital Library of Mathematical Functions*, 16.4.1, 16.4.2 and 16.4.2_5,
  <https://dlmf.nist.gov/16.4>.
-/

public section

noncomputable section

open Finset Polynomial

namespace List

section WellPoised

variable {K : Type*} [Add K] [One K]

/-- The upper parameters `a = [a₁, …, a_{q+1}]` and the lower parameters `b = [b₁, …, b_q]` are
*well-poised* (DLMF 16.4.1) if `a` is nonempty with last entry `u = a_{q+1}`, the remaining entries
of `a` and those of `b` have the same number `q`, and `aᵢ + bᵢ = u + 1` for every `i ≤ q`. The
last upper parameter is the unpaired one, as in DLMF 16.4.1, so the property depends on the order
of the lists. If the unpaired upper parameter is written first, move it to the end before
applying this predicate. -/
def IsWellPoised (a b : List K) : Prop :=
  ∃ u, a.getLast? = some u ∧ Forall₂ (fun x y => x + y = u + 1) a.dropLast b

/-- The defining formula of `List.IsWellPoised`. -/
theorem isWellPoised_def (a b : List K) :
    IsWellPoised a b ↔
      ∃ u, a.getLast? = some u ∧ Forall₂ (fun x y => x + y = u + 1) a.dropLast b := Iff.rfl

/-- The lists `a ++ [u]` and `b` are well-poised exactly when the entries of `a` and `b`, paired in
order, all sum to `u + 1`. -/
@[simp]
theorem isWellPoised_append_singleton_iff (a b : List K) (u : K) :
    IsWellPoised (a ++ [u]) b ↔ Forall₂ (fun x y => x + y = u + 1) a b := by
  simp [isWellPoised_def]

/-- The lists `a` and `b` are well-poised exactly when `a = a' ++ [u]`, where the entries of `a'`
and `b`, paired in order, all sum to `u + 1`. -/
theorem isWellPoised_iff_exists_append (a b : List K) :
    IsWellPoised a b ↔ ∃ a' u, a = a' ++ [u] ∧ Forall₂ (fun x y => x + y = u + 1) a' b := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨a.dropLast, u, (dropLast_append_getLast? u hu).symm, h⟩
  · rintro ⟨a', u, rfl, h⟩
    exact (isWellPoised_append_singleton_iff a' b u).2 h

/-- The empty list of upper parameters is never well-poised. -/
@[simp]
theorem not_isWellPoised_nil_left (b : List K) : ¬IsWellPoised [] b := by
  simp [isWellPoised_def]

/-- A single upper parameter is well-poised exactly with the empty list of lower parameters. -/
@[simp]
theorem isWellPoised_singleton_iff (u : K) (b : List K) : IsWellPoised [u] b ↔ b = [] := by
  simp [isWellPoised_def]

/-- With no lower parameters, a list is well-poised exactly when it is a singleton. -/
@[simp]
theorem isWellPoised_nil_right_iff (a : List K) : IsWellPoised a [] ↔ ∃ u, a = [u] := by
  simp [isWellPoised_iff_exists_append]

/-- Peeling off the first pair: for a nonempty `a`, the lists `x :: a` and `y :: b` are
well-poised exactly when `x + y = u + 1` for the last entry `u` of `a`, and `a` and `b` are
well-poised. -/
@[simp]
theorem isWellPoised_cons_cons_iff (x y : K) {a : List K} (ha : a ≠ []) (b : List K) :
    IsWellPoised (x :: a) (y :: b) ↔ x + y = a.getLast ha + 1 ∧ IsWellPoised a b := by
  obtain ⟨a', u, rfl⟩ := (eq_nil_or_concat' a).resolve_left ha
  rw [← cons_append, isWellPoised_append_singleton_iff, isWellPoised_append_singleton_iff,
    forall₂_cons, getLast_append_singleton]

/-- A well-poised pair has one more upper than lower parameter. -/
theorem IsWellPoised.length_eq {a b : List K} (h : IsWellPoised a b) :
    a.length = b.length + 1 := by
  obtain ⟨a', u, rfl, hf⟩ := (isWellPoised_iff_exists_append a b).1 h
  simp [Forall₂.length_eq hf]

/-- The upper parameters `a` and the lower parameters `b` are *very well-poised* if they are
well-poised and the first upper parameter exceeds the first lower parameter by `1`,
`a₁ = b₁ + 1`. This needs `b` nonempty. In first-unpaired notation `[u, v, …]`, move `u` to the
end: the extra condition becomes `v = b₁ + 1`. Over `ℂ`, well-poisedness gives `v + b₁ = u + 1`,
so this is equivalent to `v = u/2 + 1` (and `b₁ = u/2`). -/
def IsVeryWellPoised (a b : List K) : Prop :=
  IsWellPoised a b ∧ a.head? = b.head?.map (· + 1)

/-- The defining formula of `List.IsVeryWellPoised`. -/
theorem isVeryWellPoised_def (a b : List K) :
    IsVeryWellPoised a b ↔ IsWellPoised a b ∧ a.head? = b.head?.map (· + 1) := Iff.rfl

/-- The lists `x :: a` and `y :: b` are very well-poised exactly when they are well-poised and
`x = y + 1`. -/
@[simp]
theorem isVeryWellPoised_cons_cons_iff (x y : K) (a b : List K) :
    IsVeryWellPoised (x :: a) (y :: b) ↔ IsWellPoised (x :: a) (y :: b) ∧ x = y + 1 := by
  simp [isVeryWellPoised_def]

/-- A very well-poised pair is well-poised. -/
theorem IsVeryWellPoised.isWellPoised {a b : List K} (h : IsVeryWellPoised a b) :
    IsWellPoised a b :=
  h.1

/-- The empty list of upper parameters is never very well-poised. -/
@[simp]
theorem not_isVeryWellPoised_nil_left (b : List K) : ¬IsVeryWellPoised [] b :=
  fun h => not_isWellPoised_nil_left b h.isWellPoised

/-- The empty list of lower parameters is never very well-poised. -/
@[simp]
theorem not_isVeryWellPoised_nil_right (a : List K) : ¬IsVeryWellPoised a [] := by
  rintro ⟨h, h'⟩
  have := h.length_eq
  cases a with
  | nil => simp at this
  | cons x a => simp at h'

end WellPoised

section WellPoisedSum

variable {K : Type*} [AddCommMonoidWithOne K]

/-- The upper and lower parameters `a ++ [u]` and `b` of a well-poised pair satisfy
`a₁ + ⋯ + a_q + b₁ + ⋯ + b_q = q (u + 1)`. The left side is invariant under reordering with the
unpaired entry `u` fixed. The full upper sum `(a ++ [u]).sum` is invariant under any reordering;
the paired upper sum omits the chosen `u`. This gives a necessary condition for a reordering to
be well-poised. -/
theorem IsWellPoised.sum_add_sum {a b : List K} {u : K}
    (h : IsWellPoised (a ++ [u]) b) : a.sum + b.sum = b.length • (u + 1) := by
  rw [isWellPoised_append_singleton_iff] at h
  induction h with
  | nil => simp
  | cons hxy _ ih =>
    rw [sum_cons, sum_cons, length_cons, succ_nsmul', ← ih, ← hxy]
    abel

end WellPoisedSum

section Balanced

variable {K : Type*} [AddGroupWithOne K]

/-- The upper parameters `a` and the lower parameters `b` are *`k`-balanced* (DLMF 16.4.2) if
`a` has one more entry than `b` (the shape of a `_{q+1}F_q`), some upper parameter is a
nonpositive integer `−n`, and `∑ a + k = ∑ b`. When `K` is commutative, the property does not
depend on the order of the lists (`List.Perm.isBalanced_iff`). -/
def IsBalanced (k : K) (a b : List K) : Prop :=
  a.length = b.length + 1 ∧ (∃ n : ℕ, -(n : K) ∈ a) ∧ a.sum + k = b.sum

/-- The defining formula of `List.IsBalanced`. -/
theorem isBalanced_def (k : K) (a b : List K) :
    IsBalanced k a b ↔
      a.length = b.length + 1 ∧ (∃ n : ℕ, -(n : K) ∈ a) ∧ a.sum + k = b.sum := Iff.rfl

/-- A balanced pair has one more upper than lower parameter. -/
theorem IsBalanced.length_eq {k : K} {a b : List K} (h : IsBalanced k a b) :
    a.length = b.length + 1 :=
  h.1

/-- The upper sum plus the balance defect equals the lower sum. -/
theorem IsBalanced.sum_add_eq {k : K} {a b : List K} (h : IsBalanced k a b) :
    a.sum + k = b.sum :=
  h.2.2

/-- A balanced pair has a nonpositive integer among its upper parameters. -/
theorem IsBalanced.exists_neg_natCast_mem {k : K} {a b : List K} (h : IsBalanced k a b) :
    ∃ n : ℕ, -(n : K) ∈ a :=
  h.2.1

/-- The empty list of upper parameters is never balanced. -/
@[simp]
theorem not_isBalanced_nil_left (k : K) (b : List K) : ¬IsBalanced k [] b := by
  simp [isBalanced_def]

/-- Upper parameters headed by a nonpositive integer `−n` are `k`-balanced with `b` exactly when
the remaining upper parameters are as many as the lower ones and `−n + ∑ a + k = ∑ b`. -/
@[simp]
theorem isBalanced_neg_natCast_cons_iff (k : K) (n : ℕ) (a b : List K) :
    IsBalanced k (-(n : K) :: a) b ↔ a.length = b.length ∧ -(n : K) + a.sum + k = b.sum := by
  simp only [isBalanced_def, length_cons, sum_cons, Nat.add_right_cancel_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨n, mem_cons_self⟩, h.2⟩⟩

end Balanced

section BalancedComm

variable {K : Type*} [AddCommGroupWithOne K]

/-- `k`-balancedness is invariant under permutations of the upper and of the lower parameters. -/
theorem Perm.isBalanced_iff {k : K} {a a' b b' : List K}
    (ha : a.Perm a') (hb : b.Perm b') : IsBalanced k a b ↔ IsBalanced k a' b' := by
  simp only [isBalanced_def, ha.length_eq, hb.length_eq, ha.mem_iff, ha.sum_eq, hb.sum_eq]

/-- The defect `k` of a balanced pair is determined by the lists: `k = ∑ b − ∑ a`. -/
theorem IsBalanced.eq_sub {k : K} {a b : List K} (h : IsBalanced k a b) : k = b.sum - a.sum :=
  (sub_eq_of_eq_add' h.2.2.symm).symm

end BalancedComm

end List

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-- The telescoped form of Lerch's sum: if `(c)ₙ ≠ 0`, then
`(c − a − 1) ∑_{k ≤ n} (a)ₖ/(c)ₖ = c − 1 − (a)_{n+1}/(c)ₙ`. -/
theorem sub_sub_one_mul_sum_range_ascPochhammer_eval_div (a c : K) (n : ℕ)
    (hc : (ascPochhammer K n).eval c ≠ 0) :
    (c - a - 1) * ∑ k ∈ range (n + 1), (ascPochhammer K k).eval a / (ascPochhammer K k).eval c =
      c - 1 - (ascPochhammer K (n + 1)).eval a / (ascPochhammer K n).eval c := by
  -- for `k < n`, the summand of index `k + 1` times `c − a − 1` is `F (k + 1) − F k`,
  -- where `F k = −(a)ₖ₊₁/(c)ₖ`
  have hstep : ∀ k ∈ range n, (c - a - 1) *
      ((ascPochhammer K (k + 1)).eval a / (ascPochhammer K (k + 1)).eval c) =
        -((ascPochhammer K (k + 1 + 1)).eval a / (ascPochhammer K (k + 1)).eval c) -
          -((ascPochhammer K (k + 1)).eval a / (ascPochhammer K k).eval c) := by
    intro k hk
    have hk1 := ascPochhammer_eval_ne_zero_of_le (mem_range.1 hk) hc
    rw [ascPochhammer_succ_eval k c, mul_ne_zero_iff] at hk1
    rw [ascPochhammer_succ_eval k c, ascPochhammer_succ_eval (k + 1) a]
    field_simp [hk1.1, hk1.2]
    push_cast
    ring
  rw [sum_range_succ', mul_add, mul_sum, sum_congr rfl hstep,
    sum_range_sub (fun k => -((ascPochhammer K (k + 1)).eval a / (ascPochhammer K k).eval c))]
  simp only [ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, zero_add, div_one]
  ring

/-- **Lerch's sum** (DLMF 16.4.2_5): if `c − a − 1 ≠ 0` and `(c − 1)_{n+1} ≠ 0`, then
`∑_{k ≤ n} (a)ₖ/(c)ₖ = (c − 1)/(c − a − 1) · (1 − (a)_{n+1}/(c − 1)_{n+1})`. -/
theorem sum_range_ascPochhammer_eval_div_eq {a c : K} (n : ℕ) (hca : c - a - 1 ≠ 0)
    (hc : (ascPochhammer K (n + 1)).eval (c - 1) ≠ 0) :
    ∑ k ∈ range (n + 1), (ascPochhammer K k).eval a / (ascPochhammer K k).eval c =
      (c - 1) / (c - a - 1) *
        (1 - (ascPochhammer K (n + 1)).eval a / (ascPochhammer K (n + 1)).eval (c - 1)) := by
  -- `(c − 1)_{n+1} = (c − 1) (c)ₙ`
  have hsplit : (ascPochhammer K (n + 1)).eval (c - 1) =
      (c - 1) * (ascPochhammer K n).eval c := by
    rw [ascPochhammer_succ_eval_left, sub_add_cancel]
  rw [hsplit, mul_ne_zero_iff] at hc
  have h := sub_sub_one_mul_sum_range_ascPochhammer_eval_div a c n hc.2
  rw [hsplit]
  field_simp [hca, hc.1, hc.2] at h ⊢
  linear_combination h

end Field

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The limiting form of Lerch's sum (DLMF 16.4.2_5 at `c = a + 1`), in a division ring: if
`(a)_{n+1} ≠ 0`, that is, `a + k ≠ 0` for `k ≤ n`, then
`∑_{k ≤ n} (a)ₖ/(a + 1)ₖ = a ∑_{k ≤ n} 1/(a + k)`. -/
theorem sum_range_ascPochhammer_eval_div_add_one {a : K} {n : ℕ}
    (ha : (ascPochhammer K (n + 1)).eval a ≠ 0) :
    ∑ k ∈ range (n + 1), (ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1) =
      a * ∑ k ∈ range (n + 1), (a + k)⁻¹ := by
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  -- `(a)ₖ (a + k) = (a)_{k+1} = a (a + 1)ₖ`, and `(a)_{k+1}` divides `(a)_{n+1}`
  have key : (ascPochhammer K k).eval a * (a + k) = a * (ascPochhammer K k).eval (a + 1) :=
    (ascPochhammer_eval_succ k a).symm
  have hpoch : (ascPochhammer K (k + 1)).eval a ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_le (mem_range.1 hk) ha
  rw [ascPochhammer_succ_eval] at hpoch
  have hak : a + k ≠ 0 := right_ne_zero_of_mul hpoch
  have hk1 : (ascPochhammer K k).eval (a + 1) ≠ 0 := right_ne_zero_of_mul (key ▸ hpoch)
  -- `(a + 1)ₖ` is a polynomial in `a`, so it commutes with `a + k`
  have hc : Commute ((ascPochhammer K k).eval (a + 1)) (a + k) := by
    rw [← ascPochhammer_smeval_eq_eval]
    exact smeval_commute_left _ _
      (((Commute.refl a).add_left (Commute.one_left a)).add_right (Nat.cast_commute k _).symm)
  -- solve `key` for `(a)ₖ`, then move `(a + k)⁻¹` past `(a + 1)ₖ` and cancel `(a + 1)ₖ`
  calc (ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1)
      = a * (ascPochhammer K k).eval (a + 1) * (a + k)⁻¹ *
          ((ascPochhammer K k).eval (a + 1))⁻¹ := by
        rw [div_eq_mul_inv, (eq_mul_inv_iff_mul_eq₀ hak).2 key]
    _ = a * (a + k)⁻¹ * (ascPochhammer K k).eval (a + 1) *
          ((ascPochhammer K k).eval (a + 1))⁻¹ := by
        rw [mul_assoc a, hc.inv_right₀.eq, ← mul_assoc]
    _ = a * (a + k)⁻¹ := mul_inv_cancel_right₀ hk1 _

end DivisionRing

end TauCeti

namespace Complex

/-- The digamma form of the limiting Lerch sum (DLMF 16.4.2_5): for `a ∉ {0, −1, −2, …}`,
`∑_{k ≤ n} (a)ₖ/(a + 1)ₖ = a (ψ(a + n + 1) − ψ(a))`. Off the poles of `ψ` is needed: at
`a = −m` with `m > n` the left side is a finite nonzero sum, while `Complex.digamma` has the junk
value `0` at both arguments. -/
theorem sum_range_ascPochhammer_eval_div_add_one_eq_mul_digamma_sub {a : ℂ}
    (ha : ∀ m : ℕ, a ≠ -m) (n : ℕ) :
    ∑ k ∈ range (n + 1), (ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval (a + 1) =
      a * (digamma (a + n + 1) - digamma a) := by
  rw [TauCeti.sum_range_ascPochhammer_eval_div_add_one (TauCeti.ascPochhammer_eval_ne_zero ha _),
    add_assoc, ← Nat.cast_add_one, digamma_apply_add_nat ha, add_sub_cancel_left]

end Complex
