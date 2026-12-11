/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Valuation.PValuation.Kochen
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# The Kochen operator on `ℚ_[p]`

The p-adic Kochen operator of type `(1, 1)`,
`γ(x) = p⁻¹ * ((x ^ p - x) - (x ^ p - x)⁻¹)⁻¹`, has no pole on `ℚ_[p]` and maps `ℚ_[p]` into
`ℤ_[p]`. This is the integrality criterion `Valuation.forall_kochenOperator_le_one_iff` for the
`p`-adic valuation: every `t` with `‖t‖ < 1` has `‖t‖ ≤ ‖p‖`, and every `p`-adic integer `x`
satisfies `x ^ p ≡ x` modulo `p`, by Fermat's little theorem in the residue field `ZMod p`.

## Main results

* `Padic.pow_sub_self_sq_ne_one`: `(x ^ p - x) ^ 2 ≠ 1` for every `x : ℚ_[p]`.
* `Padic.norm_kochenOperator_le_one`: `‖γ(x)‖ ≤ 1` for every `x : ℚ_[p]`.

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
  · rw [hlt_one, norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
  · -- A `p`-adic number of norm less than `1` has norm at most `‖p‖ = p⁻¹`.
    rw [pow_one, ← norm_le_norm_iff_mulValuation_le, norm_p, ← zpow_neg_one,
      norm_le_pow_iff_norm_lt_pow_add_one]
    simpa using (hlt_one t).1 ht
  · -- A `p`-adic integer `z` has `z ^ p - z` in the maximal ideal, the kernel of `toZMod`.
    rw [mulValuation_le_one_iff] at hy
    let z : ℤ_[p] := ⟨y, hy⟩
    have hz : z ^ p - z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
    rw [hlt_one]
    exact PadicInt.mem_nonunits.1 hz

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
