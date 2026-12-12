/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
import Mathlib.Data.Set.Finite.Lemmas
import TauCeti.Basic.Real.Nearest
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

* `TauCeti.FloatingPointFormat.IsTiesToEven.unique`: two round-to-nearest-even functions agree.
* `TauCeti.FloatingPointFormat.existsUnique_isTiesToEven`: there is exactly one
  round-to-nearest-even function.
* `TauCeti.FloatingPointFormat.IsTiesToEven.apply_neg`: it is odd, `RN (-x) = -RN x`.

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

/-- The defining properties of rounding to nearest with ties to even. -/
theorem isTiesToEven_iff {rnd : ℝ → ℝ} :
    F.IsTiesToEven rnd ↔ F.IsRoundToNearest rnd ∧
      ∀ x, (∃ t ∈ F.numbers, t ≠ rnd x ∧ |t - x| = |rnd x - x|) →
        Even (F.integralSignificand (rnd x)) :=
  Iff.rfl

/-- Rounding with ties to even is rounding to nearest. -/
theorem IsTiesToEven.isRoundToNearest {rnd : ℝ → ℝ} (h : F.IsTiesToEven rnd) :
    F.IsRoundToNearest rnd :=
  (isTiesToEven_iff.1 h).1

/-- At a tie, rounding with ties to even selects an even integral significand. -/
theorem IsTiesToEven.even_integralSignificand {rnd : ℝ → ℝ} (h : F.IsTiesToEven rnd) (x : ℝ)
    (htie : ∃ t ∈ F.numbers, t ≠ rnd x ∧ |t - x| = |rnd x - x|) :
    Even (F.integralSignificand (rnd x)) :=
  (isTiesToEven_iff.1 h).2 x htie

/-- Two round-to-nearest-even functions agree. -/
theorem IsTiesToEven.unique {r₁ r₂ : ℝ → ℝ} (h₁ : F.IsTiesToEven r₁) (h₂ : F.IsTiesToEven r₂) :
    r₁ = r₂ := by
  funext x
  by_contra hne
  have heq : |r₂ x - x| = |r₁ x - x| :=
    le_antisymm (h₂.isRoundToNearest.abs_sub_le x (h₁.isRoundToNearest.mem_numbers x))
      (h₁.isRoundToNearest.abs_sub_le x (h₂.isRoundToNearest.mem_numbers x))
  have he₁ := h₁.even_integralSignificand x
    ⟨r₂ x, h₂.isRoundToNearest.mem_numbers x, Ne.symm hne, heq⟩
  have he₂ := h₂.even_integralSignificand x ⟨r₁ x, h₁.isRoundToNearest.mem_numbers x, hne, heq.symm⟩
  exact (even_integralSignificand_iff_of_adjacent (h₁.isRoundToNearest.mem_numbers x)
    (h₂.isRoundToNearest.mem_numbers x) hne
    (forall_notMem_between_of_abs_sub_eq
      (fun t ht ↦ h₁.isRoundToNearest.abs_sub_le x ht) heq)).1 he₁ he₂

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
    refine isTiesToEven_iff.2
      ⟨F.isRoundToNearest_iff.2 fun x ↦ hrnd x, fun x ⟨t, ht, hne, heq⟩ ↦ ?_⟩
    have hpar := even_integralSignificand_iff_of_adjacent (hrnd x).1 ht hne.symm
      (forall_notMem_between_of_abs_sub_eq (hrnd x).2 heq)
    by_contra he
    exact he (hev x ⟨t, ⟨ht, fun s hs ↦ heq ▸ (hrnd x).2 s hs⟩, not_not.1 (mt hpar.2 he)⟩)
  exact ⟨rnd, hte, fun r hr ↦ hr.unique hte⟩

/-- **Oddness.** The round-to-nearest-even function is odd: `RN (-x) = -RN x`. -/
theorem IsTiesToEven.apply_neg {rnd : ℝ → ℝ} (h : F.IsTiesToEven rnd) (x : ℝ) :
    rnd (-x) = -rnd x := by
  -- `x ↦ -rnd (-x)` is also a round-to-nearest-even function.
  have hneg : F.IsTiesToEven fun x ↦ -rnd (-x) := by
    refine isTiesToEven_iff.2 ⟨F.isRoundToNearest_iff.2 fun y ↦
      ⟨F.neg_mem_numbers_iff.2 (h.isRoundToNearest.mem_numbers _), fun t ht ↦ ?_⟩,
      fun y ⟨t, ht, hne, heq⟩ ↦ ?_⟩
    · have hdist := h.isRoundToNearest.abs_sub_le (-y) (F.neg_mem_numbers_iff.2 ht)
      rw [neg_sub_neg, abs_sub_comm y t] at hdist
      rw [← abs_neg (-rnd (-y) - y), neg_sub]
      simpa only [sub_neg_eq_add, add_comm] using hdist
    · rw [integralSignificand_neg_of_mem (h.isRoundToNearest.mem_numbers _), even_neg]
      refine h.even_integralSignificand (-y)
        ⟨-t, F.neg_mem_numbers_iff.2 ht, fun e ↦ hne (by simp [← e]), ?_⟩
      rw [neg_sub_neg, abs_sub_comm y t]
      simpa only [sub_eq_add_neg, neg_neg, ← neg_add, abs_neg] using heq
  have := congrFun (h.unique hneg) (-x)
  simpa using this

end FloatingPointFormat

end TauCeti
