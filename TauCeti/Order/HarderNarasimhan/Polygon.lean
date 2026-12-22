/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.HarderNarasimhan.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Fin

/-!
# The Harder–Narasimhan polygon bounds every degree

Let `D` be a rank and a degree on a lattice `L` (`TauCeti.RankDegree`), and let
`a = a₀ < a₁ < ⋯ < a_k = b` be a series whose steps `[aᵢ, aᵢ₊₁]` are semistable, with rank
differences `rᵢ` and slopes `μᵢ`. For every `c ∈ [a, b]` and every `x`,

`degree c - degree a - x * (rank c - rank a) ≤ ∑ᵢ rᵢ * max (μᵢ - x) 0`.

Equality holds at the term `a_j` of the series when the slopes of the steps before `a_j` are at
least `x` and the slopes of the steps after it are at most `x`. For a Harder–Narasimhan series such
a term exists for every `x`, so the right-hand side is the greatest value of the left-hand side on
`[a, b]`. This is the Legendre-transform form of the statement that the
Harder–Narasimhan polygon, through the points `(rank aᵢ, degree aᵢ)`, lies above every point
`(rank c, degree c)` (Shatz, Grayson); the polygon form itself is not stated here.

## Main results

* `TauCeti.RankDegree.Semistable.degree_inf_sub_le`: meeting with `c` does not raise the slope of
  a semistable interval; `TauCeti.RankDegree.Semistable.degree_inf_sub_sub_le` is the same bound
  with the parameter `x`.
* `TauCeti.RankDegree.degree_sub_sub_eq_sum_inf`: the left-hand side as a telescoping sum over the
  steps of the series.
* `TauCeti.RankDegree.degree_sub_sub_le_sum`: the bound, for a series with semistable steps.
* `TauCeti.RankDegree.degree_sub_sub_eq_sum`: equality at a term of the series.
* `TauCeti.RankDegree.IsHNSeries.isGreatest_degree_sub_sub`: for a Harder–Narasimhan series, the
  right-hand side is the greatest value of the left-hand side.

## References

* S. S. Shatz, *The decomposition and specialization of algebraic families of vector bundles*,
  Compositio Math. 35 (1977), §§1–3.
* D. R. Grayson, *Reduction theory using semistability*, Comment. Math. Helv. 59 (1984), §1.
-/

public section

namespace TauCeti

namespace RankDegree

open Finset

variable {L 𝕜 : Type*} [Lattice L] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {D : RankDegree L 𝕜} {a b c : L}

/-- Meeting with `c` does not raise the slope of a semistable interval: if `a ≤ b` and `[a, b]` is
semistable, the degree of `c ⊓ b` over `c ⊓ a` is at most the slope of `[a, b]` times the rank of
`c ⊓ b` over `c ⊓ a`. -/
theorem Semistable.degree_inf_sub_le (h : D.Semistable a b) (hab : a ≤ b) (c : L) :
    D.degree (c ⊓ b) - D.degree (c ⊓ a) ≤ D.slope a b * (D.rank (c ⊓ b) - D.rank (c ⊓ a)) := by
  -- `c ⊓ b` and `a` meet in `c ⊓ a`, and their join lies in `[a, b]`.
  have hmeet : c ⊓ b ⊓ a = c ⊓ a := by rw [inf_assoc, inf_eq_right.2 hab]
  have hdeg := D.degree_add_degree_le (c ⊓ b) a
  have hrank := D.cast_rank_sup_add_cast_rank_inf (c ⊓ b) a
  rw [hmeet] at hdeg hrank
  have hstep := h.degree_sub_le (c := c ⊓ b ⊔ a) le_sup_right (sup_le inf_le_right hab)
  have hμ : D.slope a b * (D.rank (c ⊓ b ⊔ a) - D.rank a) =
      D.slope a b * (D.rank (c ⊓ b) - D.rank (c ⊓ a)) := by
    congr 1
    linarith
  linarith

/-- The step bound with a parameter `x`: if `a ≤ b` and `[a, b]` is semistable, then for every
`c`, the degree of `c ⊓ b` over `c ⊓ a` minus `x` times the rank of `c ⊓ b` over `c ⊓ a` is at
most the rank of `b` over `a` times `max (slope a b - x) 0`. -/
theorem Semistable.degree_inf_sub_sub_le (h : D.Semistable a b) (hab : a ≤ b) (c : L) (x : 𝕜) :
    D.degree (c ⊓ b) - D.degree (c ⊓ a) - x * (D.rank (c ⊓ b) - D.rank (c ⊓ a)) ≤
      (D.rank b - D.rank a) * max (D.slope a b - x) 0 := by
  have hs0 := D.cast_rank_sub_cast_rank_nonneg (inf_le_inf_left c hab)
  have hsr : (D.rank (c ⊓ b) : 𝕜) - D.rank (c ⊓ a) ≤ D.rank b - D.rank a := by
    have hrank := D.cast_rank_sup_add_cast_rank_inf (c ⊓ b) a
    rw [inf_assoc, inf_eq_right.2 hab] at hrank
    have hle : (D.rank (c ⊓ b ⊔ a) : 𝕜) ≤ D.rank b :=
      Nat.cast_le.2 (D.rank_le_rank (sup_le inf_le_right hab))
    linarith
  calc D.degree (c ⊓ b) - D.degree (c ⊓ a) - x * (D.rank (c ⊓ b) - D.rank (c ⊓ a))
      ≤ (D.slope a b - x) * (D.rank (c ⊓ b) - D.rank (c ⊓ a)) := by
        rw [sub_mul]
        linarith [h.degree_inf_sub_le hab c]
    _ ≤ max (D.slope a b - x) 0 * (D.rank (c ⊓ b) - D.rank (c ⊓ a)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
    _ ≤ max (D.slope a b - x) 0 * (D.rank b - D.rank a) :=
        mul_le_mul_of_nonneg_left hsr (le_max_right _ _)
    _ = (D.rank b - D.rank a) * max (D.slope a b - x) 0 := mul_comm _ _

omit [IsStrictOrderedRing 𝕜] in
/-- Along a series `p`, the degree of `c ∈ [p.head, p.last]` over the head, minus `x` times its
rank over the head, is the sum over the steps of the same quantity for the meets of `c` with the
two ends of the step. -/
theorem degree_sub_sub_eq_sum_inf {p : LTSeries L} (hc : p.head ≤ c) (hc' : c ≤ p.last) (x : 𝕜) :
    D.degree c - D.degree p.head - x * (D.rank c - D.rank p.head) =
      ∑ i : Fin p.length, (D.degree (c ⊓ p i.succ) - D.degree (c ⊓ p i.castSucc) -
        x * (D.rank (c ⊓ p i.succ) - D.rank (c ⊓ p i.castSucc))) := by
  set f : Fin (p.length + 1) → 𝕜 := fun j ↦ D.degree (c ⊓ p j) - x * D.rank (c ⊓ p j)
  have hlast : c ⊓ p (Fin.last _) = c := inf_eq_left.2 hc'
  have hhead : c ⊓ p 0 = p.head := inf_eq_right.2 hc
  calc D.degree c - D.degree p.head - x * (D.rank c - D.rank p.head)
      = f (Fin.last _) - f 0 := by
        simp only [f, hlast, hhead]
        ring
    _ = _ := by
        rw [← Fin.sum_univ_succ_sub_castSucc f]
        exact sum_congr rfl fun i _ ↦ by simp only [f]; ring

/-- **The Harder–Narasimhan polygon bound.** Let `p` be a series whose steps are semistable. For
every `c` between its ends and every `x`, the degree of `c` over the head minus `x` times the rank
of `c` over the head is at most `∑ᵢ rᵢ * max (μᵢ - x) 0`, where `rᵢ` and `μᵢ` are the rank
difference and the slope of the `i`-th step. -/
theorem degree_sub_sub_le_sum {p : LTSeries L}
    (hp : ∀ i : Fin p.length, D.Semistable (p i.castSucc) (p i.succ)) (hc : p.head ≤ c)
    (hc' : c ≤ p.last) (x : 𝕜) :
    D.degree c - D.degree p.head - x * (D.rank c - D.rank p.head) ≤
      ∑ i : Fin p.length, (D.rank (p i.succ) - D.rank (p i.castSucc)) *
        max (D.slope (p i.castSucc) (p i.succ) - x) 0 := by
  rw [degree_sub_sub_eq_sum_inf hc hc' x]
  exact sum_le_sum fun i _ ↦
    (hp i).degree_inf_sub_sub_le (p.monotone (Fin.castSucc_le_succ i)) c x

/-- **Equality at a term of the series.** If the steps of `p` before the term `p j` have slope at
least `x` and the steps after it have slope at most `x`, then `p j` attains the bound of
`TauCeti.RankDegree.degree_sub_sub_le_sum`. -/
theorem degree_sub_sub_eq_sum {p : LTSeries L} (j : Fin (p.length + 1)) {x : 𝕜}
    (hbefore : ∀ i : Fin p.length, i.castSucc < j → x ≤ D.slope (p i.castSucc) (p i.succ))
    (hafter : ∀ i : Fin p.length, j ≤ i.castSucc → D.slope (p i.castSucc) (p i.succ) ≤ x) :
    D.degree (p j) - D.degree p.head - x * (D.rank (p j) - D.rank p.head) =
      ∑ i : Fin p.length, (D.rank (p i.succ) - D.rank (p i.castSucc)) *
        max (D.slope (p i.castSucc) (p i.succ) - x) 0 := by
  rw [degree_sub_sub_eq_sum_inf (p.monotone (Fin.zero_le j)) (p.monotone (Fin.le_last j)) x]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i.castSucc < j
  · -- Below `p j`, the step is not cut, and its slope is at least `x`.
    have hsucc : i.succ ≤ j := Fin.castSucc_lt_iff_succ_le.1 hij
    rw [inf_eq_right.2 (p.monotone hsucc), inf_eq_right.2 (p.monotone hij.le),
      max_eq_left (sub_nonneg.2 (hbefore i hij)),
      D.degree_sub_degree_eq_slope_mul (p.monotone (Fin.castSucc_le_succ i))]
    ring
  · -- Above `p j`, the step is cut to the point `p j`, and its slope is at most `x`.
    have hji : j ≤ i.castSucc := not_lt.1 hij
    rw [inf_eq_left.2 (p.monotone (hji.trans (Fin.castSucc_le_succ i))),
      inf_eq_left.2 (p.monotone hji), max_eq_right (sub_nonpos.2 (hafter i hji))]
    ring

/-- **The Harder–Narasimhan polygon is the upper bound.** For a Harder–Narasimhan series `p` and
every `x`, the value `∑ᵢ rᵢ * max (μᵢ - x) 0` is the greatest value of
`degree c - degree p.head - x * (rank c - rank p.head)` for `c ∈ [p.head, p.last]`. -/
theorem IsHNSeries.isGreatest_degree_sub_sub {p : LTSeries L} (hp : D.IsHNSeries p) (x : 𝕜) :
    IsGreatest ((fun c ↦ D.degree c - D.degree p.head - x * (D.rank c - D.rank p.head)) ''
        Set.Icc p.head p.last)
      (∑ i : Fin p.length, (D.rank (p i.succ) - D.rank (p i.castSucc)) *
        max (D.slope (p i.castSucc) (p i.succ) - x) 0) := by
  refine ⟨?_, ?_⟩
  · -- The term `p j` before the first step of slope at most `x` attains the value.
    obtain ⟨j, hbefore, hafter⟩ : ∃ j : Fin (p.length + 1),
        (∀ i : Fin p.length, i.castSucc < j → x ≤ D.slope (p i.castSucc) (p i.succ)) ∧
          ∀ i : Fin p.length, j ≤ i.castSucc → D.slope (p i.castSucc) (p i.succ) ≤ x := by
      let s : Finset (Fin p.length) := {i | D.slope (p i.castSucc) (p i.succ) ≤ x}
      have hmem {i : Fin p.length} : i ∈ s ↔ D.slope (p i.castSucc) (p i.succ) ≤ x := by simp [s]
      rcases s.eq_empty_or_nonempty with hs | hs
      · exact ⟨Fin.last _,
          fun i _ ↦ (not_le.1 fun h ↦ eq_empty_iff_forall_notMem.1 hs i (hmem.2 h)).le,
          fun i hi ↦ absurd hi (Fin.castSucc_lt_last i).not_ge⟩
      · exact ⟨(s.min' hs).castSucc,
          fun i hi ↦ (not_le.1 fun h ↦
            (Fin.castSucc_lt_castSucc_iff.1 hi).not_ge (s.min'_le i (hmem.2 h))).le,
          fun i hi ↦ (hp.strictAnti_slope.antitone (Fin.castSucc_le_castSucc_iff.1 hi)).trans
            (hmem.1 (s.min'_mem hs))⟩
    exact ⟨p j, ⟨p.monotone (Fin.zero_le j), p.monotone (Fin.le_last j)⟩,
      degree_sub_sub_eq_sum j hbefore hafter⟩
  · rintro _ ⟨c, ⟨hc, hc'⟩, rfl⟩
    exact degree_sub_sub_le_sum hp.semistable hc hc' x

end RankDegree

end TauCeti
