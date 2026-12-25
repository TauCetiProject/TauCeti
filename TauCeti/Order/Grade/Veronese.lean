/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade

/-!
# Veronese subposets of a graded poset

For a poset `P` graded by `ℕ` and a natural number `k`, the *Veronese subposet* `P^(k)` consists of
the elements of `P` whose grade is divisible by `k`. It is graded by the grade of `P` divided by
`k`, and its minimal elements have grade `0` if those of `P` do. This is the analogue for posets of
the Veronese subrings of a graded ring. For `k ≠ 0`, the Veronese subposet `P^(k)` of a binomial
poset is again binomial.

## Main definitions

* `TauCeti.VeroneseSubposet P k`: the elements of `P` whose grade is divisible by `k`.
* `TauCeti.VeroneseSubposet.instGradeOrder`, `TauCeti.VeroneseSubposet.instGradeMinOrder`: its
  grading by `ℕ`.

## Main results

* `TauCeti.VeroneseSubposet.mul_grade`, `TauCeti.VeroneseSubposet.mul_grade_sub_grade`: grades, and
  lengths of intervals, in `P` are `k` times those in `P^(k)`.
* `TauCeti.VeroneseSubposet.covBy_iff`: for `k ≠ 0`, the covers in `P^(k)` are the pairs `s ≤ t`
  whose grades in `P` differ by `k`.
* `TauCeti.VeroneseSubposet.nonempty_nat_orderEmbedding`: for `k ≠ 0`, if `P` contains an infinite
  ascending chain, then so does `P^(k)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18, Example 3.18.3(f).
* `TauCeti.VeroneseSubposet` is adapted from `EnumerativeCombinatorics.Veronese` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin
  Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The covering relation, the
  lengths of intervals and the infinite chain correspond to `covBy_veronese_iff`,
  `intervalLength_val_veronese` and `exists_infinite_chain_veronese`, all in the namespace
  `EnumerativeCombinatorics.IsBinomialPoset`, in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of the same repository, where they
  are stated for binomial posets.
-/

public section

namespace TauCeti

/-- The *Veronese subposet* `P^(k)` of an `ℕ`-graded poset `P`: the elements whose grade is
divisible by `k`, with the order of `P`. -/
abbrev VeroneseSubposet (P : Type*) [Preorder P] [GradeOrder ℕ P] (k : ℕ) : Type _ :=
  {t : P // k ∣ grade ℕ t}

namespace VeroneseSubposet

variable {P : Type*} [PartialOrder P] {k : ℕ}

section GradeOrder

variable [GradeOrder ℕ P]

/-- The grading of `P^(k)` by the grade of `P` divided by `k`. -/
instance instGradeOrder : GradeOrder ℕ (VeroneseSubposet P k) where
  grade t := grade ℕ (t : P) / k
  grade_strictMono s t hst := Nat.div_lt_div_of_lt_of_dvd t.property (grade_strictMono hst)
  covBy_grade s t hst := by
    -- `[s, t]` contains an element of grade `grade ℕ s + k`, which is `t` because `s ⋖ t`.
    have hlt := grade_strictMono (𝕆 := ℕ) (Subtype.coe_lt_coe.2 hst.lt)
    have hk : 0 < k := Nat.pos_of_dvd_of_pos t.property (Nat.zero_lt_of_lt hlt)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub t.property s.property)
    obtain ⟨u, ⟨hsu, hut⟩, hu⟩ := (Subtype.coe_le_coe.2 hst.le).exists_mem_Icc_grade_eq
      (Nat.le_add_right _ k) (by lia)
    let v : VeroneseSubposet P k := ⟨u, hu ▸ (Nat.dvd_add_right s.property).2 dvd_rfl⟩
    have hsv : s < v := Subtype.coe_lt_coe.1 (hsu.lt_of_ne (by rintro rfl; lia))
    have hvt : u = t := congrArg Subtype.val (eq_of_le_of_not_lt (a := v) hut (hst.2 hsv))
    rw [Nat.covBy_iff_add_one_eq, ← hvt, hu, Nat.add_div_right _ hk]

/-- The grade of an element of `P^(k)` is its grade in `P` divided by `k`. -/
theorem grade_eq (t : VeroneseSubposet P k) : grade ℕ t = grade ℕ (t : P) / k :=
  (rfl)

/-- The grade in `P` of an element of `P^(k)` is `k` times its grade in `P^(k)`. -/
@[simp]
theorem mul_grade (t : VeroneseSubposet P k) : k * grade ℕ t = grade ℕ (t : P) := by
  rw [grade_eq, Nat.mul_div_cancel' t.property]

/-- The length in `P` of an interval of `P^(k)` is `k` times its length in `P^(k)`. -/
theorem mul_grade_sub_grade (s t : VeroneseSubposet P k) :
    k * (grade ℕ t - grade ℕ s) = grade ℕ (t : P) - grade ℕ (s : P) := by
  rw [Nat.mul_sub, mul_grade, mul_grade]

/-- For `k ≠ 0`, an element `t ≥ s` of `P^(k)` covers `s` in `P^(k)` exactly when its grade in `P`
is `k` more than that of `s`. -/
theorem covBy_iff (hk : k ≠ 0) {s t : VeroneseSubposet P k} :
    s ⋖ t ↔ s ≤ t ∧ grade ℕ (t : P) = grade ℕ (s : P) + k := by
  refine (and_iff_right_of_imp CovBy.le).symm.trans (and_congr_right fun hst ↦ ?_)
  rw [hst.covBy_iff_grade_eq_add_one, ← mul_grade s, ← mul_grade t, ← Nat.mul_succ,
    Nat.mul_right_inj hk]

/-- If `P` contains an infinite ascending chain, then so does `P^(k)` for `k ≠ 0`. -/
theorem nonempty_nat_orderEmbedding (hk : k ≠ 0) (h : Nonempty (ℕ ↪o P)) :
    Nonempty (ℕ ↪o VeroneseSubposet P k) := by
  obtain ⟨e⟩ := h
  have he : StrictMono fun n ↦ grade ℕ (e n) := grade_strictMono.comp e.strictMono
  -- The interval from `e (k * n)` to `e (k * (n + 1))` has length at least `k`, so its half-open
  -- part above `e (k * n)` contains an element whose grade is a multiple of `k`.
  have key (n : ℕ) : ∃ u : VeroneseSubposet P k, e (k * n) < u ∧ (u : P) ≤ e (k * (n + 1)) := by
    have hle : k + grade ℕ (e (k * n)) ≤ grade ℕ (e (k * (n + 1))) := by
      rw [Nat.mul_succ, Nat.add_comm (k * n)]
      exact he.add_le_nat k (k * n)
    have hlt := Nat.lt_mul_div_succ (grade ℕ (e (k * n))) (Nat.pos_of_ne_zero hk)
    have hdiv := Nat.mul_div_le (grade ℕ (e (k * n))) k
    have hmono := e.monotone (Nat.mul_le_mul_left k n.le_succ)
    obtain ⟨u, ⟨hu, hu'⟩, huk⟩ :=
      hmono.exists_mem_Icc_grade_eq hlt.le (by rw [Nat.mul_succ]; lia)
    exact ⟨⟨u, huk ▸ dvd_mul_right _ _⟩, hu.lt_of_ne (by rintro rfl; exact hlt.ne huk), hu'⟩
  choose u hu hu' using key
  exact ⟨.ofStrictMono u (strictMono_nat_of_lt_succ fun n ↦ (hu' n).trans_lt (hu (n + 1)))⟩

end GradeOrder

section GradeMinOrder

variable [GradeMinOrder ℕ P]

/-- If `P` has a least element, then so does `P^(k)`: it is the least element of `P`, of
grade `0`. -/
instance instOrderBot [OrderBot P] : OrderBot (VeroneseSubposet P k) :=
  Subtype.orderBot (by simp)

/-- If the minimal elements of `P` have grade `0`, then so do those of `P^(k)`. -/
instance instGradeMinOrder : GradeMinOrder ℕ (VeroneseSubposet P k) where
  isMin_grade t ht := by
    obtain ⟨u, hut, hu⟩ := exists_le_grade_eq (Nat.zero_le (grade ℕ (t : P)))
    have htu : (t : P) ≤ u := ht (b := ⟨u, hu ▸ Nat.dvd_zero k⟩) hut
    exact isMin_iff_eq_bot.2 ((grade_eq t).trans (by simp [hut.antisymm' htu, hu]))

end GradeMinOrder

end VeroneseSubposet

end TauCeti
