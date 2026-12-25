/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.VeryGoodPrime

/-!
# Very good characteristic from the fundamental degrees: examples

`TauCeti.DynkinType.isVeryGoodPrime_of_forall_not_modEq_one` says that if `q` is coprime to `ℓ`
and `ℓ` divides none of the numbers `q ^ (n d) - 1`, for `d` a fundamental degree of a valid Dynkin
type `t`, then `ℓ` is very good for `t`. The examples below exercise it and its hypotheses.

* **`GL₂` over `𝔽₅` with `q = 2`, `n = 1`.** The degrees of the adjoint invariants of `GL₂` are `1`
  (the trace) and `2`, the degree of the root component `A₁`. The factors `2 - 1 = 1` and
  `2 ^ 2 - 1 = 3` are prime to `5`, and the criterion shows that `5` is very good for `A₁`.
* **`SL₂` in characteristic `2`.** For every odd `q` and every `n`, the factor `q ^ (2 n) - 1` of
  the degree `2` is even, so the criterion never applies at `ℓ = 2`; consistently, `2` is not very
  good for `A₁`.
* **The criterion is not an equivalence.** For `q = 2`, `ℓ = 3` divides `q ^ 2 - 1`, yet `3` is very
  good for `A₁`.
* **Coprimality cannot be dropped.** For `q = ℓ = 2` and `n = 1`, no factor `2 ^ d - 1` is even,
  while `2` is not very good for `B₂`.
* **The integral-domain hypothesis cannot be dropped.** In `ZMod 4`, the element `2` is nonzero and
  none of its powers `2 ^ d` with `d` a degree of `A₃` equals `1`, yet the characteristic `4`
  divides `3 + 1`, so it is not very good for `A₃`.
-/

public section

namespace TauCeti.Examples

open DynkinType

/-- **`5` is very good for `A₁`, by the degree criterion with `q = 2` and `n = 1`.** The only
fundamental degree of `A₁` is `2`, and `5` does not divide `2 ^ 2 - 1 = 3`. -/
theorem isVeryGoodPrime_A_one_five : (A 1).IsVeryGoodPrime 5 := by
  refine isVeryGoodPrime_of_forall_not_modEq_one (by simp) (q := 2) (by norm_num) 1 fun d hd ↦ ?_
  obtain ⟨e, he, rfl⟩ := mem_degrees_iff.mp hd
  rw [exponents_A, Coxeter.mem_aExponents] at he
  obtain rfl : e = 1 := by omega
  decide

/-- **The degree criterion never applies to `A₁` at `ℓ = 2`.** For odd `q`, the factor
`q ^ (2 n) - 1` of the degree `2` is even, and indeed `2` is not very good for `A₁`. -/
theorem modEq_one_two_and_not_isVeryGoodPrime_A_one_two {q : ℕ} (hq : Odd q) (n : ℕ) :
    q ^ (n * 2) ≡ 1 [MOD 2] ∧ ¬ (A 1).IsVeryGoodPrime 2 :=
  ⟨Nat.odd_iff.mp (hq.pow (n := n * 2)), by decide⟩

/-- **The degree criterion is not an equivalence.** For `q = 2`, the prime `3` divides `q ^ 2 - 1`,
although `3` is very good for `A₁`. -/
theorem modEq_one_three_and_isVeryGoodPrime_A_one_three :
    2 ^ (1 * 2) ≡ 1 [MOD 3] ∧ (A 1).IsVeryGoodPrime 3 := by
  decide

/-- **The degree criterion needs `q` coprime to `ℓ`.** For `q = ℓ = 2` and `n = 1`, no factor
`2 ^ d - 1` with `d` a degree of `B₂` is even, but `2` is not very good for `B₂`. -/
theorem not_modEq_one_two_and_not_isVeryGoodPrime_B_two :
    (∀ d ∈ (B 2).degrees, ¬ 2 ^ (1 * d) ≡ 1 [MOD 2]) ∧ ¬ (B 2).IsVeryGoodPrime 2 := by
  refine ⟨fun d hd ↦ ?_, by decide⟩
  have hd2 := two_le_of_mem_degrees (by simp) hd
  rw [Nat.ModEq, one_mul, Nat.pow_mod, Nat.mod_self, zero_pow (by omega)]
  decide

/-- **The degree criterion over a ring needs an integral domain.** In `ZMod 4`, the element `2` is
nonzero and no power `2 ^ d` with `d` a degree of `A₃` equals `1`, but the characteristic `4` is not
very good for `A₃`. -/
theorem zmod_four_two_pow_ne_one_and_not_isVeryGoodPrime_A_three :
    (2 : ZMod 4) ≠ 0 ∧ (∀ d ∈ (A 3).degrees, (2 : ZMod 4) ^ (1 * d) ≠ 1) ∧
      ¬ (A 3).IsVeryGoodPrime (ringChar (ZMod 4)) := by
  refine ⟨by decide, fun d hd ↦ ?_, by rw [ZMod.ringChar_zmod_n]; decide⟩
  have hd2 := two_le_of_mem_degrees (by simp) hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [one_mul, pow_add]
  have h4 : (2 : ZMod 4) ^ 2 = 0 := by decide
  rw [h4, mul_zero]
  decide

end TauCeti.Examples
