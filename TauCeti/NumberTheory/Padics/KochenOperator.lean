/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Valuation.PValuation.Kochen
import TauCeti.NumberTheory.Padics.PValuation
import TauCeti.NumberTheory.Padics.FermatLittle
import TauCeti.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.ValuationSubring
import TauCeti.RingTheory.Valuation.PValuation.FormallyPadic

/-!
# The Kochen operator on `ℚ_[p]`

The p-adic Kochen operator of type `(1, 1)`,
`γ(x) = p⁻¹ * ((x ^ p - x) - (x ^ p - x)⁻¹)⁻¹`, has no pole on `ℚ_[p]` and maps `ℚ_[p]` into
`ℤ_[p]`. This is the integrality criterion `Valuation.forall_kochenOperator_le_one_iff` for the
`p`-adic valuation: every `t` with `‖t‖ < 1` has `‖t‖ ≤ ‖p‖`, and every `p`-adic integer `x`
satisfies `x ^ p ≡ x` modulo `p`, by Fermat's little theorem `Padic.norm_pow_sub_self_le`.
Moreover `γ` maps `ℚ_[p]` onto `ℤ_[p]`: this is Prestel–Roquette's Theorem 6.15 for `p`-adic
fields, a case of `TauCeti.range_kochenOperator_eq`.

## Main results

* `Padic.pow_sub_self_sq_ne_one`: `(x ^ p - x) ^ 2 ≠ 1` for every `x : ℚ_[p]`.
* `Padic.norm_kochenOperator_le_one`: `‖γ(x)‖ ≤ 1` for every `x : ℚ_[p]`.
* `TauCeti.Padic.range_kochenOperator_eq`: `γ` maps `ℚ_[p]` onto `ℤ_[p]`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §6 (Lemma 6.1 and Theorem 6.15).
-/

public section

namespace Padic

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-- The Kochen operator of type `(1, 1)` has no pole on `ℚ_[p]` and is integral. -/
private theorem pow_sub_self_sq_ne_one_and_mulValuation_kochenOperator_le_one (x : ℚ_[p]) :
    (x ^ p - x) ^ 2 ≠ 1 ∧ mulValuation (kochenOperator (p : ℚ_[p]) 1 p x) ≤ 1 := by
  have hlt_one : ∀ y : ℚ_[p], mulValuation y < 1 ↔ ‖y‖ < 1 := fun y ↦ by
    simpa using (norm_lt_norm_iff_mulValuation_lt (y := (1 : ℚ_[p]))).symm
  refine ((mulValuation.forall_kochenOperator_le_one_iff hp.out.one_lt.ne'
    (Nat.cast_ne_zero.2 hp.out.ne_zero) ?_).2 ⟨fun t ht ↦ ?_, fun y hy ↦ ?_⟩) x
  · exact (hlt_one _).2 norm_p_lt_one
  · -- A `p`-adic number of norm less than `1` has norm at most `‖p‖ = p⁻¹`.
    rw [pow_one, ← norm_le_norm_iff_mulValuation_le, norm_p, ← zpow_neg_one,
      norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using (hlt_one t).1 ht
  · -- Fermat's little theorem: a `p`-adic integer `y` has `‖y ^ p - y‖ ≤ p⁻¹ < 1`.
    rw [mulValuation_le_one_iff] at hy
    rw [hlt_one]
    exact (norm_pow_sub_self_le hy).trans_lt (by simpa only [norm_p] using norm_p_lt_one (p := p))

/-- The p-adic Kochen operator of type `(1, 1)` has no pole on `ℚ_[p]`:
`(x ^ p - x) ^ 2 ≠ 1` for every `x`. -/
theorem pow_sub_self_sq_ne_one (x : ℚ_[p]) : (x ^ p - x) ^ 2 ≠ 1 :=
  (pow_sub_self_sq_ne_one_and_mulValuation_kochenOperator_le_one x).1

/-- The p-adic Kochen operator of type `(1, 1)` maps `ℚ_[p]` into `ℤ_[p]`:
`‖p⁻¹ * ((x ^ p - x) - (x ^ p - x)⁻¹)⁻¹‖ ≤ 1` for every `x`. -/
theorem norm_kochenOperator_le_one (x : ℚ_[p]) : ‖kochenOperator (p : ℚ_[p]) 1 p x‖ ≤ 1 := by
  rw [← mulValuation_le_one_iff]
  exact (pow_sub_self_sq_ne_one_and_mulValuation_kochenOperator_le_one x).2

end Padic

namespace TauCeti.Padic

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The `p`-adic Kochen operator maps `ℚ_[p]` onto `ℤ_[p]`** (Prestel–Roquette, Theorem 6.15).
The type-`(1, 1)` operator `γ(x) = p⁻¹ * ((x ^ p - x) - (x ^ p - x)⁻¹)⁻¹` takes every value in
`ℤ_[p]`, and only values in `ℤ_[p]`. -/
theorem range_kochenOperator_eq :
    Set.range (kochenOperator (p : ℚ_[p]) 1 p) = (PadicInt.subring p : Set ℚ_[p]) := by
  have h := TauCeti.range_kochenOperator_eq (p := p) (K := ℚ_[p]) (f := 1) one_pos
    (Padic.mulValuation (p := p)).valuationSubring
    (TauCeti.Padic.isPValuation_mulValuation_valuationSubring p).isPValuationOfType
  rw [pow_one] at h
  rw [h]
  exact congrArg (fun S : Subring ℚ_[p] => (S : Set ℚ_[p]))
    (Padic.mulValuation_valuationSubring_toSubring_eq_padicInt_subring p)

end TauCeti.Padic
