/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder

/-!
# Nested evaluation of a continued fraction

A finite continued fraction `a₁/(b₁ + a₂/(b₂ + ⋯ + aₙ/bₙ))` can be evaluated from the inside
outwards, as a nested quotient, or as the quotient `Aₙ/Bₙ` of the continuants. For
`TauCeti.contFrac a b` these are `GenContFract.convs'` and `GenContFract.convs`. In a field where
`x/0 = 0` they agree if no *partial denominator* `bⱼ + aⱼ₊₁/(bⱼ₊₁ + ⋯ + aₙ/bₙ)`, `1 ≤ j ≤ n`,
vanishes, and they can differ otherwise. This file proves the agreement, and expresses the condition
by continuants: it says that for every `j < n` the tail `aⱼ₊₁/(bⱼ₊₁ + ⋯ + aₙ/bₙ)` has a nonzero
last continuant denominator. Mathlib's `GenContFract.convs_eq_convs'` is the case of positive
coefficients in a linearly ordered field.

The tail of `contFrac a b` after `k` levels is
`contFrac (fun i ↦ a (i + k)) (fun i ↦ b (i + k))`.

## Main results

* `TauCeti.IsRecurrenceSolution.comp_add`: a shifted solution solves the recurrence of the tail.
* `TauCeti.contFrac_nums_succ_eq_tail`, `TauCeti.contFrac_dens_succ_eq_tail`: the continuants of
  `contFrac a b` in terms of those of its first tail.
* `TauCeti.contFrac_convs'_succ`: the recursion of the nested quotients.
* `TauCeti.contFrac_partDen_ne_zero_iff`: the partial denominators of the finite fraction with `n`
  levels are nonzero if and only if the denominators `B` of its `n` tails are.
* `TauCeti.contFrac_convs'_eq_convs`: then the nested quotient equals the convergent.
-/

public section

namespace TauCeti

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The nested evaluation of `contFrac a b` with no level is `0`. -/
theorem contFrac_convs'_zero (a b : ℕ → K) : (contFrac a b).convs' 0 = 0 := by simp

/-- One more level on top of the nested evaluation: with `n + 1` levels, `contFrac a b` is
`a₁ / (b₁ + F)`, where `F` is the nested evaluation of the first tail with `n` levels. -/
theorem contFrac_convs'_succ (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).convs' (n + 1) =
      a 1 / (b 1 + (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).convs' n) := by
  have hhead : (contFrac a b).s.head = some ⟨a 1, b 1⟩ := contFrac_s_get? a b 0
  have htail : (contFrac a b).s.tail = (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).s := by
    refine Stream'.Seq.ext fun m ↦ ?_
    rw [Stream'.Seq.get?_tail, contFrac_s_get?, contFrac_s_get?]
  simp only [GenContFract.convs', contFrac_h, zero_add]
  rw [GenContFract.convs'Aux_succ_some hhead, htail]

end DivisionRing

/-- If `y` solves the three-term recurrence with coefficients `aₙ`, `bₙ`, the shifted sequence
`n ↦ y (n + k)` solves the one with coefficients `aₙ₊ₖ`, `bₙ₊ₖ`. -/
theorem IsRecurrenceSolution.comp_add {K : Type*} [Add K] [Mul K] {a b y : ℕ → K}
    (hy : IsRecurrenceSolution a b y) (k : ℕ) :
    IsRecurrenceSolution (fun i ↦ a (i + k)) (fun i ↦ b (i + k)) fun i ↦ y (i + k) := by
  refine isRecurrenceSolution_iff.2 fun n hn ↦ ?_
  have h := hy.eq (hn.trans (Nat.le_add_right n k))
  rwa [Nat.sub_add_comm hn, Nat.add_right_comm] at h

section Field

variable {K : Type*} [Field K]

/-- The numerator `Aₙ₊₁` of `contFrac a b` is `a₁` times the denominator `Bₙ` of the first tail. -/
theorem contFrac_nums_succ_eq_tail (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).nums (n + 1) =
      a 1 * (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).dens n := by
  have hA : IsRecurrenceSolution (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))
      fun n ↦ ((contFrac a b).contsAux (n + 1)).a :=
    (contFrac_contsAux_a_recurrence a b).comp_add 1
  have h := eq_contsAux_of_recurrence hA (n + 1)
  have h₂ := (contFrac_contsAux_a_recurrence a b).eq le_rfl
  simp only [Nat.sub_self, GenContFract.zeroth_contAux_eq_one_zero, zero_add,
    GenContFract.first_contAux_eq_h_one, contFrac_h, mul_zero, mul_one] at h h₂
  rw [contFrac_nums_eq, contFrac_dens_eq, h, h₂, mul_comm]

/-- The denominator `Bₙ₊₁` of `contFrac a b` is `b₁ Bₙ + Aₙ` with the continuants of the first
tail. -/
theorem contFrac_dens_succ_eq_tail (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).dens (n + 1) =
      b 1 * (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).dens n +
        (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).nums n := by
  have hB : IsRecurrenceSolution (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))
      fun n ↦ ((contFrac a b).contsAux (n + 1)).b :=
    (contFrac_contsAux_b_recurrence a b).comp_add 1
  have h := eq_contsAux_of_recurrence hB (n + 1)
  have h₂ := (contFrac_contsAux_b_recurrence a b).eq le_rfl
  simp only [Nat.sub_self, GenContFract.zeroth_contAux_eq_one_zero, zero_add,
    GenContFract.first_contAux_eq_h_one, mul_zero, mul_one, add_zero] at h h₂
  rw [contFrac_dens_eq, contFrac_dens_eq, contFrac_nums_eq, h, h₂]
  ring

/-- The two statements about nested evaluation, proved together by induction on the number of
levels. -/
private lemma partDen_ne_zero_iff_and_convs'_eq (n : ℕ) (a b : ℕ → K) :
    ((∀ j < n, b (j + 1) + (contFrac (fun i ↦ a (i + (j + 1)))
        fun i ↦ b (i + (j + 1))).convs' (n - (j + 1)) ≠ 0) ↔
      ∀ j < n, (contFrac (fun i ↦ a (i + j)) fun i ↦ b (i + j)).dens (n - j) ≠ 0) ∧
    ((∀ j < n, (contFrac (fun i ↦ a (i + j)) fun i ↦ b (i + j)).dens (n - j) ≠ 0) →
      (contFrac a b).convs' n = (contFrac a b).convs n) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)
    simp only [add_assoc, Nat.reduceAdd] at ih₁ ih₂
    -- The first tail has a nonzero denominator with `n` levels.
    have hD (h : ∀ j < n, (contFrac (fun i ↦ a (i + (j + 1)))
        fun i ↦ b (i + (j + 1))).dens (n - j) ≠ 0) :
        (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).dens n ≠ 0 := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · simpa using h 0 hn
    have hstep (h : ∀ j < n, (contFrac (fun i ↦ a (i + (j + 1)))
        fun i ↦ b (i + (j + 1))).dens (n - j) ≠ 0) :
        b 1 + (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).convs' n =
          (contFrac a b).dens (n + 1) /
            (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).dens n := by
      rw [ih₂ h, GenContFract.conv_eq_num_div_den, contFrac_dens_succ_eq_tail, add_div,
        mul_div_cancel_right₀ _ (hD h)]
    simp only [Nat.forall_lt_succ_left, Nat.add_sub_add_right, zero_add, Nat.sub_zero, add_zero]
    simp only [add_assoc, Nat.reduceAdd]
    change (_ ↔ (contFrac a b).dens (n + 1) ≠ 0 ∧ _) ∧ ((contFrac a b).dens (n + 1) ≠ 0 ∧ _ → _)
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [ih₁]
      refine and_congr_left fun h ↦ ?_
      rw [hstep h, ne_eq, div_eq_zero_iff, or_iff_left (hD h)]
    · rw [contFrac_convs'_succ, hstep h.2, GenContFract.conv_eq_num_div_den,
        contFrac_nums_succ_eq_tail, div_div_eq_mul_div]

/-- The partial denominators of the finite continued fraction `a₁/(b₁ + a₂/(b₂ + ⋯ + aₙ/bₙ))` are
all nonzero if and only if, for every `j < n`, the denominator `B` of its tail
`aⱼ₊₁/(bⱼ₊₁ + ⋯ + aₙ/bₙ)` is nonzero. -/
theorem contFrac_partDen_ne_zero_iff {a b : ℕ → K} {n : ℕ} :
    (∀ j < n, b (j + 1) + (contFrac (fun i ↦ a (i + (j + 1)))
        fun i ↦ b (i + (j + 1))).convs' (n - (j + 1)) ≠ 0) ↔
      ∀ j < n, (contFrac (fun i ↦ a (i + j)) fun i ↦ b (i + j)).dens (n - j) ≠ 0 :=
  (partDen_ne_zero_iff_and_convs'_eq n a b).1

/-- **The nested quotient equals the convergent** `Aₙ/Bₙ` if all partial denominators of the finite
continued fraction are nonzero. -/
theorem contFrac_convs'_eq_convs {a b : ℕ → K} {n : ℕ}
    (h : ∀ j < n, b (j + 1) + (contFrac (fun i ↦ a (i + (j + 1)))
        fun i ↦ b (i + (j + 1))).convs' (n - (j + 1)) ≠ 0) :
    (contFrac a b).convs' n = (contFrac a b).convs n :=
  (partDen_ne_zero_iff_and_convs'_eq n a b).2 (contFrac_partDen_ne_zero_iff.1 h)

end Field

end TauCeti
