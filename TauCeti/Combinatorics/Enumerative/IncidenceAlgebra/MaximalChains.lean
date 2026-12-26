/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Indicator
import TauCeti.Data.Fin.FlagRange
import TauCeti.Order.Chain
import TauCeti.Order.Grade

/-!
# Counting maximal chains in the incidence algebra

Let `P` be a locally finite partial order, and let `κ` be the indicator of the covering relation
`⋖`, as an incidence function. The maximal chains of an interval `[a, b]` are the saturated chains
`a = x₀ ⋖ x₁ ⋖ ⋯ ⋖ xₖ = b`, so over a ring `(1 - κ)⁻¹(a, b)` is the number of maximal chains of
`[a, b]` for `a ≤ b`.

If `P` is graded by `ℕ` and `a ≤ b`, then all these chains have `k = grade ℕ b - grade ℕ a` steps,
so `κᵏ(a, b)` is the number of maximal chains of `[a, b]` for this `k`, and `κᵏ(a, b) = 0` for every
other `k`. A chain from `a` to `b` with `grade ℕ b - grade ℕ a` steps must rise by one grade at each
step, so the maximal chains of `[a, b]` are also the longest chains from `a` to `b`, counted by
`TauCeti.numChains`.

## Main results

In the first three items `a ≤ b`; otherwise the values of the incidence functions vanish.

* `IncidenceAlgebra.inverse_one_sub_indicator_covBy_apply_eq_natCard_flag`: `(1 - κ)⁻¹(a, b)` is the
  number of maximal chains of `[a, b]`.
* `IncidenceAlgebra.indicator_covBy_pow_apply_eq_natCard_flag`,
  `IncidenceAlgebra.indicator_covBy_pow_apply_eq_zero_of_grade_ne`: in an order graded by `ℕ`, the
  value `κᵏ(a, b)` is the number of maximal chains of `[a, b]` if `grade ℕ b = grade ℕ a + k`, and
  zero otherwise.
* `TauCeti.natCard_flag_Icc_eq_numChains`: in an order graded by `ℕ`, the number of maximal chains
  of `[a, b]` is the number of chains of length `grade ℕ b - grade ℕ a` from `a` to `b`.
* `IncidenceAlgebra.indicator_covBy_pow_apply_bot_top_eq_natCard_flag`,
  `TauCeti.natCard_flag_eq_numChains`: the number of maximal chains of a bounded order graded by
  `ℕ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §3.6, where `κ` is written `η`.
-/

public section

open Finset IncidenceAlgebra TauCeti
open scoped Ring

variable {R P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

namespace IncidenceAlgebra

variable [DecidableRel (α := P) (· ⋖ ·)] {a b : P}

/-- **Counting maximal chains**: over a ring, the inverse of `1 - κ` for the indicator `κ` of the
covering relation counts maximal chains. For `a ≤ b` its value at `(a, b)` is the number of maximal
chains of `[a, b]`. -/
theorem inverse_one_sub_indicator_covBy_apply_eq_natCard_flag [Ring R] (hab : a ≤ b) :
    (1 - indicator R (· ⋖ · : P → P → Prop) (fun _ _ => CovBy.lt))⁻¹ʳ a b =
      Nat.card (Flag (Set.Icc a b)) := by
  rw [inverse_one_sub_indicator_apply_eq_natCard_relSeries,
    natCard_flag_Icc_eq_natCard_relSeries hab]

variable [Semiring R] [GradeOrder ℕ P] {k : ℕ}

/-- In a partial order graded by `ℕ`, the `k`th power of the indicator of the covering relation
vanishes at `(a, b)` unless the grade of `b` exceeds that of `a` by `k`. -/
theorem indicator_covBy_pow_apply_eq_zero_of_grade_ne (h : grade ℕ b ≠ grade ℕ a + k) :
    (indicator R (· ⋖ · : P → P → Prop) (fun _ _ => CovBy.lt) ^ k) a b = 0 := by
  -- the grade rises by one at each step of a saturated chain; `x 0` and `x (Fin.last k)` are the
  -- head and the last entry of the series `⟨k, x, hx⟩` by definition
  have : IsEmpty {x : Fin (k + 1) → P //
      x 0 = a ∧ x (Fin.last k) = b ∧ ∀ i : Fin k, x i.castSucc ⋖ x i.succ} :=
    ⟨fun ⟨x, h0, hk, hx⟩ => h <| by
      rw [← h0, ← hk]
      exact RelSeries.grade_apply_of_covBy ⟨k, x, hx⟩ (Fin.last k)⟩
  rw [indicator_pow_apply, Nat.card_of_isEmpty, Nat.cast_zero]

/-- In a locally finite partial order graded by `ℕ`, if `a ≤ b` and the grade of `b` exceeds that of
`a` by `k`, then the value at `(a, b)` of the `k`th power of the indicator of the covering relation
is the number of maximal chains of `[a, b]`. -/
theorem indicator_covBy_pow_apply_eq_natCard_flag (hab : a ≤ b) (h : grade ℕ b = grade ℕ a + k) :
    (indicator R (· ⋖ · : P → P → Prop) (fun _ _ => CovBy.lt) ^ k) a b =
      Nat.card (Flag (Set.Icc a b)) := by
  rw [indicator_pow_apply, natCard_flag_Icc_eq_natCard_relSeries hab]
  -- every saturated chain from `a` to `b` has `k` steps
  refine congrArg _ <| Nat.card_eq_of_bijective
    (fun x => ⟨⟨k, x.val, x.property.2.2⟩, x.property.1, x.property.2.1⟩)
    ⟨fun x y hxy => Subtype.ext (by simpa using hxy), fun ⟨⟨n, x, hx⟩, h0, hn⟩ => ?_⟩
  obtain rfl : n = k := by
    have hlen := RelSeries.length_eq_grade_last_sub_grade_head ⟨n, x, hx⟩
    rw [h0, hn, h, Nat.add_sub_cancel_left] at hlen
    exact hlen
  exact ⟨⟨x, h0, hn, hx⟩, rfl⟩

/-- If the grade of `b` exceeds that of `a` by at most `k`, then the `k`th powers of the indicators
of `⋖` and of `<` agree at `(a, b)`. -/
private theorem indicator_covBy_pow_apply_of_grade_le [DecidableLT P]
    (h : grade ℕ b ≤ grade ℕ a + k) :
    (indicator R (· ⋖ · : P → P → Prop) (fun _ _ => CovBy.lt) ^ k) a b =
      (indicator R (· < · : P → P → Prop) (fun _ _ => id) ^ k) a b := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply, mul_apply]
    refine sum_congr rfl fun x _ => ?_
    by_cases hax : a ⋖ x
    · rw [ih (by have := hax.grade_eq_add_one; omega), indicator_apply, indicator_apply,
        ite_eq_left hax, ite_eq_left hax.lt]
    · rw [indicator_apply, indicator_apply, ite_eq_right hax, zero_mul]
      split_ifs with hlt
      · -- the first step raises the grade by at least two, so too few steps are left
        rw [pow_apply_eq_zero_of_rank_lt _ (grade ℕ) (indicator_apply_self R _) grade_strictMono,
          mul_zero]
        obtain ⟨c, hac, hcx⟩ := exists_lt_lt_of_not_covBy hlt hax
        have := grade_strictMono (𝕆 := ℕ) hac
        have := grade_strictMono (𝕆 := ℕ) hcx
        omega
      · rw [zero_mul]

end IncidenceAlgebra

namespace TauCeti

/-- In a locally finite partial order graded by `ℕ`, if `a ≤ b` and the grade of `b` exceeds that of
`a` by `k`, then there are as many maximal chains of `[a, b]` as chains of length `k` from `a` to
`b`. -/
theorem natCard_flag_Icc_eq_numChains [GradeOrder ℕ P] {a b : P} {k : ℕ} (hab : a ≤ b)
    (h : grade ℕ b = grade ℕ a + k) : Nat.card (Flag (Set.Icc a b)) = numChains k a b := by
  classical
  have hcount := (indicator_covBy_pow_apply_eq_natCard_flag (R := ℤ) hab h).symm
  rw [indicator_covBy_pow_apply_of_grade_le h.le, indicator_lt, zeta_sub_one_pow_apply] at hcount
  exact_mod_cast hcount

end TauCeti

section BoundedOrder

variable [BoundedOrder P] [GradeMinOrder ℕ P]

/-- In a bounded locally finite partial order graded by `ℕ` with `⊥` in grade zero, the value at
`(⊥, ⊤)` of the `n`th power of the indicator of the covering relation, where `n` is the grade of
`⊤`, is the number of maximal chains. -/
theorem IncidenceAlgebra.indicator_covBy_pow_apply_bot_top_eq_natCard_flag [Semiring R]
    [DecidableRel (α := P) (· ⋖ ·)] :
    (indicator R (· ⋖ · : P → P → Prop) (fun _ _ => CovBy.lt) ^ grade ℕ (⊤ : P)) ⊥ ⊤ =
      Nat.card (Flag P) := by
  rw [indicator_covBy_pow_apply_eq_natCard_flag bot_le (by simp), natCard_flag_Icc_bot_top]

/-- In a bounded locally finite partial order graded by `ℕ` with `⊥` in grade zero, there are as
many maximal chains as chains of length `grade ℕ ⊤` from `⊥` to `⊤`. -/
theorem TauCeti.natCard_flag_eq_numChains :
    Nat.card (Flag P) = numChains (grade ℕ (⊤ : P)) (⊥ : P) ⊤ := by
  rw [← natCard_flag_Icc_bot_top, natCard_flag_Icc_eq_numChains (k := grade ℕ (⊤ : P)) bot_le
    (by simp)]

end BoundedOrder
