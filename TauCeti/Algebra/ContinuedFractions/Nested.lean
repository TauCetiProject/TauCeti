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
`x/0 = 0` they agree if no *nested denominator* `bⱼ + aⱼ₊₁/(bⱼ₊₁ + ⋯ + aₙ/bₙ)`, `1 ≤ j ≤ n`,
vanishes, and they can differ otherwise. This file proves the agreement, and expresses the condition
by continuants: it says that for every `j < n` the tail `aⱼ₊₁/(bⱼ₊₁ + ⋯ + aₙ/bₙ)` has a nonzero
last continuant denominator. Mathlib's `GenContFract.convs_eq_convs'` is the case of positive
coefficients in a linearly ordered field.

The tail of `contFrac a b` after `k` levels is
`contFrac (fun i ↦ a (i + k)) (fun i ↦ b (i + k))`.

## Main results

* `TauCeti.contFrac_nums_succ_eq_tail`, `TauCeti.contFrac_dens_succ_eq_tail`: the continuants of
  `contFrac a b` in terms of those of its first tail.
* `TauCeti.contFrac_convs'_succ`: the recursion of the nested quotients.
* `TauCeti.contFrac_nestedDen_ne_zero_iff`: the nested denominators of the finite fraction with `n`
  levels are nonzero if and only if the denominators `B` of its `n` tails are.
* `TauCeti.contFrac_convs'_eq_convs`: then the nested quotient equals the convergent.
-/

public section

namespace TauCeti

section DivisionRing

variable {K : Type*} [DivisionRing K]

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

section Field

variable {K : Type*} [Field K]

/-- Evaluate a solution using the first tail, with initial values at indices one and two. -/
private lemma eq_tail_of_recurrence {a b f : ℕ → K} (hf : IsRecurrenceSolution a b f) (n : ℕ) :
    f (n + 2) = (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).nums n * f 1 +
      (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).dens n * f 2 :=
  eq_contsAux_of_recurrence (hf.comp_add 1) (n + 1)

/-- The numerator `Aₙ₊₁` of `contFrac a b` is `a₁` times the denominator `Bₙ` of the first tail. -/
theorem contFrac_nums_succ_eq_tail (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).nums (n + 1) =
      a 1 * (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).dens n := by
  have h := eq_tail_of_recurrence (contFrac_contsAux_a_recurrence a b) n
  rw [GenContFract.second_contAux_eq (contFrac_s_get? a b 0)] at h
  rw [contFrac_nums_eq]
  simpa [contFrac_h, mul_comm] using h

/-- The denominator `Bₙ₊₁` of `contFrac a b` is `b₁ Bₙ + Aₙ` with the continuants of the first
tail. -/
theorem contFrac_dens_succ_eq_tail (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).dens (n + 1) =
      b 1 * (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).dens n +
        (contFrac (fun i ↦ a (i + 1)) fun i ↦ b (i + 1)).nums n := by
  have h := eq_tail_of_recurrence (contFrac_contsAux_b_recurrence a b) n
  rw [GenContFract.second_contAux_eq (contFrac_s_get? a b 0)] at h
  rw [contFrac_dens_eq]
  simpa [contFrac_h, mul_comm, add_comm (G := K)] using h

/-- The two statements about nested evaluation, proved together by induction on the number of
levels. -/
private lemma nestedDen_ne_zero_iff_and_convs'_eq (n : ℕ) (a b : ℕ → K) :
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
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [ih₁]
      refine and_congr_left fun h ↦ ?_
      rw [hstep h, ne_eq, div_eq_zero_iff, or_iff_left (hD h)]
    · rw [contFrac_convs'_succ, hstep h.2, GenContFract.conv_eq_num_div_den,
        contFrac_nums_succ_eq_tail, div_div_eq_mul_div]

/-- The nested denominators of the finite continued fraction `a₁/(b₁ + a₂/(b₂ + ⋯ + aₙ/bₙ))` are
all nonzero if and only if, for every `j < n`, the denominator `B` of its tail
`aⱼ₊₁/(bⱼ₊₁ + ⋯ + aₙ/bₙ)` is nonzero. -/
theorem contFrac_nestedDen_ne_zero_iff {a b : ℕ → K} {n : ℕ} :
    (∀ j < n, b (j + 1) + (contFrac (fun i ↦ a (i + (j + 1)))
        fun i ↦ b (i + (j + 1))).convs' (n - (j + 1)) ≠ 0) ↔
      ∀ j < n, (contFrac (fun i ↦ a (i + j)) fun i ↦ b (i + j)).dens (n - j) ≠ 0 :=
  (nestedDen_ne_zero_iff_and_convs'_eq n a b).1

/-- **The nested quotient equals the convergent** `Aₙ/Bₙ` if all nested denominators of the finite
continued fraction are nonzero. -/
theorem contFrac_convs'_eq_convs {a b : ℕ → K} {n : ℕ}
    (h : ∀ j < n, b (j + 1) + (contFrac (fun i ↦ a (i + (j + 1)))
        fun i ↦ b (i + (j + 1))).convs' (n - (j + 1)) ≠ 0) :
    (contFrac a b).convs' n = (contFrac a b).convs n :=
  (nestedDen_ne_zero_iff_and_convs'_eq n a b).2 (contFrac_nestedDen_ne_zero_iff.1 h)

end Field

end TauCeti
