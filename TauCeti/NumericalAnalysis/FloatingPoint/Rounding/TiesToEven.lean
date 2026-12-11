/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
import Mathlib.Data.Set.Finite.Lemmas
import TauCeti.NumericalAnalysis.FloatingPoint.Spacing

/-!
# Rounding to nearest, ties to even

A round-to-nearest function breaks ties to even if, whenever another number of the format is as
close to the input as the rounded value, the rounded value has an even canonical integral
significand. There is exactly one such function.

The key fact is that two adjacent numbers of the format have integral significands of opposite
parity. Above zero, the successor of `x` is `x + quantum x`: either the significand grows by one
inside the binade, or `x` has significand `β ^ p - 1` and its successor is the power `β ^ (e + 1)`,
with significand `β ^ (p - 1)` in the next binade. Since `p ≥ 2`, exactly one of `β ^ p - 1` and
`β ^ (p - 1)` is even, for either parity of `β`. A tie is a midpoint of two adjacent numbers, so
exactly one of the two nearest numbers is admissible.

## Main definitions

* `TauCeti.FloatingPointFormat.IsTiesToEven`: rounding to nearest with ties broken to an even
  integral significand.

## Main results

* `TauCeti.FloatingPointFormat.even_integralSignificand_iff_of_adjacent`: adjacent numbers have
  integral significands of opposite parity.
* `TauCeti.FloatingPointFormat.IsTiesToEven.eq`: two round-to-nearest-even functions agree.
* `TauCeti.FloatingPointFormat.existsUnique_isTiesToEven`: there is exactly one
  round-to-nearest-even function.
* `TauCeti.FloatingPointFormat.IsTiesToEven.neg_apply`: it is odd, `RN (-x) = -RN x`.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., §2.2.1, p. 23.
* IEEE Std 754-2019, §4.3.1 (roundTiesToEven).
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable (F : FloatingPointFormat)

/-- Rounding to nearest, ties to even: a round-to-nearest function whose value has an even
integral significand whenever another number of the format is as close to the input. -/
def IsTiesToEven (rnd : ℝ → ℝ) : Prop :=
  F.IsRoundToNearest rnd ∧
    ∀ x, (∃ t ∈ F.numbers, t ≠ rnd x ∧ |t - x| = |rnd x - x|) →
      Even (F.integralSignificand (rnd x))

variable {F}

/-- The integral significand of the negative of a number is the negative of its integral
significand. -/
theorem integralSignificand_neg_of_mem {x : ℝ} (hx : x ∈ F.numbers) :
    F.integralSignificand (-x) = -F.integralSignificand x := by
  have h₁ := F.integralSignificand_mul_quantum (F.neg_mem_numbers_iff.2 hx)
  have h₂ := F.integralSignificand_mul_quantum hx
  rw [quantum_neg] at h₁
  have h : (F.integralSignificand (-x) : ℝ) = ((-F.integralSignificand x : ℤ) : ℝ) := by
    rw [Int.cast_neg, ← mul_right_cancel_iff_of_pos (F.quantum_pos x), h₁, neg_mul, h₂]
  exact_mod_cast h

/-- The spacing, the least positive number, has integral significand `1`. -/
theorem integralSignificand_spacing : F.integralSignificand F.spacing = 1 := by
  have h := F.integralSignificand_mul_quantum F.spacing_mem_numbers
  rw [F.quantum_eq_spacing_of_abs_lt_minNormal F.spacing_pos.ne'
    (by rw [abs_of_pos F.spacing_pos]; exact F.spacing_lt_minNormal),
    mul_eq_right₀ F.spacing_pos.ne'] at h
  exact_mod_cast h

/-- Inside a binade, the successor `l + quantum l` of a positive number `l` has integral
significand one more than that of `l`. -/
private theorem integralSignificand_add_quantum_of_lt {l : ℝ} (hl : l ∈ F.numbers)
    (hr : l + F.quantum l ∈ F.numbers) (hl0 : 0 < l)
    (hlt : F.integralSignificand l + 1 < (F.radix : ℤ) ^ F.precision) :
    F.integralSignificand (l + F.quantum l) = F.integralSignificand l + 1 := by
  set M := F.integralSignificand l
  have hq := F.quantum_pos l
  have hlM : (M : ℝ) * F.quantum l = l := F.integralSignificand_mul_quantum hl
  obtain ⟨-, hemin, -⟩ := F.valid_iff.1 (F.valid_integralSignificand hl hl0.ne')
  have hval : F.value (M + 1) (F.exponent l) = l + F.quantum l := by
    rw [value_exponent, Int.cast_add, Int.cast_one, add_mul, one_mul, hlM]
  have hM0 : 0 ≤ M := by
    have : (0 : ℝ) ≤ M * F.quantum l := by rw [hlM]; exact hl0.le
    exact_mod_cast nonneg_of_mul_nonneg_left this hq
  have hexp : F.exponent (l + F.quantum l) = F.exponent l := le_antisymm
    (hval ▸ F.exponent_value_le (abs_lt.2 ⟨by omega, hlt⟩) hemin (hval ▸ by positivity))
    (exponent_mono hl0.ne' (by rw [abs_of_pos hl0, abs_of_pos (by positivity)]; linarith))
  have hq' : F.quantum (l + F.quantum l) = F.quantum l := by
    rw [quantum_def F (l + F.quantum l), hexp, ← quantum_def]
  have h2 : (F.integralSignificand (l + F.quantum l) : ℝ) * F.quantum l =
      ((M + 1 : ℤ) : ℝ) * F.quantum l := by
    calc _ = (F.integralSignificand (l + F.quantum l) : ℝ) * F.quantum (l + F.quantum l) := by
          rw [hq']
      _ = l + F.quantum l := F.integralSignificand_mul_quantum hr
      _ = _ := by rw [← value_exponent, hval]
  exact_mod_cast mul_right_cancel₀ hq.ne' h2

/-- At the top of a binade, where `l` has integral significand `β ^ p - 1`, the successor
`l + quantum l` is `β ^ (e + 1)`, with integral significand `β ^ (p - 1)`. -/
private theorem integralSignificand_add_quantum_of_eq {l : ℝ} (hl : l ∈ F.numbers)
    (hr : l + F.quantum l ∈ F.numbers) (hl0 : 0 < l)
    (heq : F.integralSignificand l + 1 = (F.radix : ℤ) ^ F.precision) :
    F.integralSignificand (l + F.quantum l) = (F.radix : ℤ) ^ (F.precision - 1) := by
  have hp := F.two_le_precision
  have hlM : (F.integralSignificand l : ℝ) * F.quantum l = l :=
    F.integralSignificand_mul_quantum hl
  obtain ⟨-, hemin, -⟩ := F.valid_iff.1 (F.valid_integralSignificand hl hl0.ne')
  have hpow : (F.radix : ℝ) ^ F.precision * F.quantum l =
      (F.radix : ℝ) ^ (F.exponent l + 1) := by
    rw [quantum_def, ← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
    congr 1
    ring
  have hsum : l + F.quantum l = (F.radix : ℝ) ^ (F.exponent l + 1) := by
    have h1 : (F.integralSignificand l : ℝ) + 1 = (F.radix : ℝ) ^ F.precision := by
      exact_mod_cast heq
    rw [← hpow, ← h1, add_one_mul, hlM]
  have hexp : F.exponent (l + F.quantum l) = F.exponent l + 1 := by
    rw [hsum, exponent_def, abs_of_pos (zpow_pos F.radix_pos _),
      Int.log_zpow F.one_lt_radix_nat, max_eq_right (by omega)]
  have h2 : (F.integralSignificand (l + F.quantum l) : ℝ) * F.quantum (l + F.quantum l) =
      (((F.radix : ℤ) ^ (F.precision - 1) : ℤ) : ℝ) * F.quantum (l + F.quantum l) := by
    rw [F.integralSignificand_mul_quantum hr, quantum_def F (l + F.quantum l), hexp, hsum]
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ F.radix_pos.ne']
    congr 1
    omega
  exact_mod_cast mul_right_cancel₀ (F.quantum_pos _).ne' h2

/-- Adjacent numbers `l < r` with `0 ≤ l` have integral significands of opposite parity. -/
private theorem even_integralSignificand_iff_of_adjacent_of_nonneg {l r : ℝ}
    (hl : l ∈ F.numbers) (hr : r ∈ F.numbers) (hl0 : 0 ≤ l) (hlr : l < r)
    (hadj : ∀ z ∈ F.numbers, ¬ (l < z ∧ z < r)) :
    Even (F.integralSignificand l) ↔ ¬ Even (F.integralSignificand r) := by
  rcases hl0.eq_or_lt with rfl | hl0
  · -- The successor of `0` is the spacing, with integral significand `1`.
    obtain rfl : r = F.spacing := le_antisymm
      (not_lt.1 fun h ↦ hadj _ F.spacing_mem_numbers ⟨F.spacing_pos, h⟩)
      (F.isLeast_pos_numbers.2 ⟨hr, hlr⟩)
    simp [integralSignificand_spacing]
  obtain rfl := eq_add_quantum_of_adjacent hl hr hl0 hlr hadj
  rcases (F.integralSignificand_add_one_le l).lt_or_eq with hlt | heq
  · rw [integralSignificand_add_quantum_of_lt hl hr hl0 hlt, Int.even_add_one, not_not]
  · -- `β ^ p - 1` and `β ^ (p - 1)` have opposite parity since `p ≥ 2`.
    have hp := F.two_le_precision
    rw [integralSignificand_add_quantum_of_eq hl hr hl0 heq, eq_sub_of_add_eq heq,
      Int.even_sub_one, not_iff_not, Int.even_pow, Int.even_pow]
    exact ⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, by omega⟩⟩

/-- **Parity of adjacent numbers.** Two distinct numbers of the format with no number strictly
between them have integral significands of opposite parity. -/
theorem even_integralSignificand_iff_of_adjacent {a b : ℝ} (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hab : a ≠ b) (hadj : ∀ z ∈ F.numbers, ¬ (min a b < z ∧ z < max a b)) :
    Even (F.integralSignificand a) ↔ ¬ Even (F.integralSignificand b) := by
  -- The ordered case, reduced to `0 ≤ l` by negation.
  have key {l r : ℝ} (hl : l ∈ F.numbers) (hr : r ∈ F.numbers) (hlr : l < r)
      (hadj : ∀ z ∈ F.numbers, ¬ (l < z ∧ z < r)) :
      Even (F.integralSignificand l) ↔ ¬ Even (F.integralSignificand r) := by
    rcases le_or_gt 0 l with hl0 | hl0
    · exact even_integralSignificand_iff_of_adjacent_of_nonneg hl hr hl0 hlr hadj
    have hr0 : r ≤ 0 := not_lt.1 fun h ↦ hadj 0 F.zero_mem_numbers ⟨hl0, h⟩
    have h := even_integralSignificand_iff_of_adjacent_of_nonneg (F.neg_mem_numbers_iff.2 hr)
      (F.neg_mem_numbers_iff.2 hl) (neg_nonneg.2 hr0) (neg_lt_neg hlr) fun z hz hzb ↦
        hadj (-z) (F.neg_mem_numbers_iff.2 hz) ⟨by linarith [hzb.2], by linarith [hzb.1]⟩
    rw [integralSignificand_neg_of_mem hr, integralSignificand_neg_of_mem hl, even_neg,
      even_neg] at h
    tauto
  rcases hab.lt_or_gt with h | h
  · exact key ha hb h (by simpa only [min_eq_left h.le, max_eq_right h.le] using hadj)
  · have := key hb ha h (by simpa only [min_eq_right h.le, max_eq_left h.le] using hadj)
    tauto

/-- Two distinct numbers at the same least distance from `x` have no number strictly between
them. -/
theorem forall_notMem_between_of_abs_sub_eq {a b x : ℝ}
    (ha : ∀ t ∈ F.numbers, |a - x| ≤ |t - x|) (heq : |b - x| = |a - x|) :
    ∀ z ∈ F.numbers, ¬ (min a b < z ∧ z < max a b) := by
  intro z hz hzab
  refine (ha z hz).not_gt ?_
  -- `x` is the midpoint of `a` and `b`, so `z` is closer to `x` than `a`.
  have hx (hab : a ≠ b) : 2 * x = a + b := by
    rcases abs_eq_abs.1 heq with h | h
    · exact absurd (by linarith) hab
    · linarith
  rcases lt_trichotomy a b with hlt | rfl | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hzab
    have := hx hlt.ne
    rw [abs_of_neg (show a - x < 0 by linarith), abs_sub_lt_iff]
    constructor <;> linarith [hzab.1, hzab.2]
  · rw [min_self, max_self] at hzab
    exact absurd (hzab.1.trans hzab.2) (lt_irrefl a)
  · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hzab
    have := hx hlt.ne'
    rw [abs_of_pos (show 0 < a - x by linarith), abs_sub_lt_iff]
    constructor <;> linarith [hzab.1, hzab.2]

/-- Two round-to-nearest-even functions agree. -/
theorem IsTiesToEven.eq {r₁ r₂ : ℝ → ℝ} (h₁ : F.IsTiesToEven r₁) (h₂ : F.IsTiesToEven r₂) :
    r₁ = r₂ := by
  funext x
  by_contra hne
  have heq : |r₂ x - x| = |r₁ x - x| :=
    le_antisymm (h₂.1.abs_sub_le x (h₁.1.mem_numbers x)) (h₁.1.abs_sub_le x (h₂.1.mem_numbers x))
  have he₁ := h₁.2 x ⟨r₂ x, h₂.1.mem_numbers x, Ne.symm hne, heq⟩
  have he₂ := h₂.2 x ⟨r₁ x, h₁.1.mem_numbers x, hne, heq.symm⟩
  exact (even_integralSignificand_iff_of_adjacent (h₁.1.mem_numbers x) (h₂.1.mem_numbers x) hne
    (forall_notMem_between_of_abs_sub_eq (fun t ht ↦ h₁.1.abs_sub_le x ht) heq)).1 he₁ he₂

variable (F) in
/-- **Ties to even.** There is exactly one round-to-nearest function that breaks ties to an even
integral significand. -/
theorem existsUnique_isTiesToEven : ∃! rnd : ℝ → ℝ, F.IsTiesToEven rnd := by
  -- The nearest numbers to `x`.
  let N (x : ℝ) : Set ℝ := {t ∈ F.numbers | ∀ s ∈ F.numbers, |t - x| ≤ |s - x|}
  -- A nearest number that is even whenever some nearest number is even.
  have hchoose (x : ℝ) : ∃ t ∈ N x, (∃ s ∈ N x, Even (F.integralSignificand s)) →
      Even (F.integralSignificand t) := by
    by_cases h : ∃ s ∈ N x, Even (F.integralSignificand s)
    · obtain ⟨s, hs, he⟩ := h
      exact ⟨s, hs, fun _ ↦ he⟩
    · obtain ⟨t, ht, hmin⟩ := Set.exists_min_image F.numbers (fun t ↦ |t - x|)
        F.finite_numbers ⟨0, F.zero_mem_numbers⟩
      exact ⟨t, ⟨ht, hmin⟩, fun h' ↦ absurd h' h⟩
  choose rnd hrnd hev using hchoose
  have hte : F.IsTiesToEven rnd := by
    refine ⟨F.isRoundToNearest_iff.2 fun x ↦ hrnd x, fun x ⟨t, ht, hne, heq⟩ ↦ ?_⟩
    have hpar := even_integralSignificand_iff_of_adjacent (hrnd x).1 ht hne.symm
      (forall_notMem_between_of_abs_sub_eq (hrnd x).2 heq)
    by_contra he
    exact he (hev x ⟨t, ⟨ht, fun s hs ↦ heq ▸ (hrnd x).2 s hs⟩, not_not.1 (mt hpar.2 he)⟩)
  exact ⟨rnd, hte, fun r hr ↦ hr.eq hte⟩

/-- **Oddness.** The round-to-nearest-even function is odd: `RN (-x) = -RN x`. -/
theorem IsTiesToEven.neg_apply {rnd : ℝ → ℝ} (h : F.IsTiesToEven rnd) (x : ℝ) :
    rnd (-x) = -rnd x := by
  -- `x ↦ -rnd (-x)` is also a round-to-nearest-even function.
  have hneg : F.IsTiesToEven fun x ↦ -rnd (-x) := by
    have e₁ (y : ℝ) : -rnd (-y) - y = -(rnd (-y) - -y) := by ring
    have e₂ (t y : ℝ) : -t - -y = -(t - y) := by ring
    refine ⟨F.isRoundToNearest_iff.2 fun y ↦ ⟨F.neg_mem_numbers_iff.2 (h.1.mem_numbers _),
      fun t ht ↦ ?_⟩, fun y ⟨t, ht, hne, heq⟩ ↦ ?_⟩
    · have := h.1.abs_sub_le (-y) (F.neg_mem_numbers_iff.2 ht)
      rwa [e₂, abs_neg, ← abs_neg, ← e₁] at this
    · rw [integralSignificand_neg_of_mem (h.1.mem_numbers _), even_neg]
      refine h.2 (-y) ⟨-t, F.neg_mem_numbers_iff.2 ht, fun e ↦ hne (by simp [← e]), ?_⟩
      rw [e₂, abs_neg, heq, e₁, abs_neg]
  have := congrFun (h.eq hneg) (-x)
  simpa using this

end FloatingPointFormat

end TauCeti
