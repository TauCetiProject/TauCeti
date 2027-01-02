/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LucasSequence.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
import TauCeti.NumberTheory.LucasSequence.Divisibility
import TauCeti.NumberTheory.LucasSequence.Specializations

/-!
# Quantum integers as a Lucas sequence

The quantum integers `[n]` at a loop parameter `δ` are the Lucas sequence `Uₙ(δ, 1)`. Its strong
divisibility shows that the indices `n` with `[n] = 0` are closed under greatest common divisors,
and that `[k]` is a unit at every index `k` coprime to such an `n`. These facts hold over every
commutative ring.

## Main results

* `TauCeti.qInt_eq_lucasU`: the quantum integers are the Lucas sequence `Uₙ(δ, 1)`.
* `TauCeti.qInt_gcd_eq_zero`: if `[m] = 0` and `[n] = 0`, then `[gcd m n] = 0`.
* `TauCeti.isUnit_qInt_of_coprime`: if `[n] = 0` and `k` is coprime to `n`, then `[k]` is a unit.
* `TauCeti.qInt_eval_C_eq_zero_of_coprime`: for such `k` and `n`, also `[n] = 0` at `Cₖ(δ)`.
* `TauCeti.isUnit_qInt_of_sq_eq_add_one`: if `δ ^ 2 = δ + 1`, then `[1], …, [4]` are units.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The quantum integers at `δ` are the Lucas sequence `Uₙ(δ, 1)`. -/
theorem qInt_eq_lucasU (δ : R) (n : ℕ) : qInt R δ n = lucasU δ 1 n := by
  cases n with
  | zero => simp
  | succ n => rw [qInt_def, lucasU_one_right_succ_eq_chebyshev_S_eval, Nat.cast_add_one,
      add_sub_cancel_right]

/-- The vanishing indices of the quantum integers are closed under greatest common divisors. -/
theorem qInt_gcd_eq_zero {δ : R} {m n : ℕ} (hm : qInt R δ m = 0) (hn : qInt R δ n = 0) :
    qInt R δ (m.gcd n) = 0 := by
  rw [qInt_eq_lucasU] at hm hn ⊢
  rw [← Ideal.span_singleton_eq_bot,
    ← span_pair_lucasU (isCoprime_one_right : IsCoprime δ 1), hm, hn]
  simp

/-- If `[n] = 0` and `k` is coprime to `n`, then `[k]` is a unit. -/
theorem isUnit_qInt_of_coprime {δ : R} {k n : ℕ} (hkn : k.Coprime n) (hn : qInt R δ n = 0) :
    IsUnit (qInt R δ k) := by
  rw [qInt_eq_lucasU] at hn ⊢
  exact isCoprime_zero_right.1 (hn ▸ isCoprime_lucasU_of_coprime isCoprime_one_right hkn)

/-- If `[n] = 0` at `δ` and `k` is coprime to `n`, then `[n] = 0` at `Cₖ(δ)`, for the Chebyshev
polynomial `Cₖ` with `Cₖ(q + q⁻¹) = qᵏ + q⁻ᵏ`. -/
theorem qInt_eval_C_eq_zero_of_coprime {δ : R} {k n : ℕ} (hkn : k.Coprime n)
    (hn : qInt R δ n = 0) : qInt R ((Polynomial.Chebyshev.C R k).eval δ) n = 0 := by
  have h := qInt_mul δ k n
  rw [mul_comm k n, qInt_mul, hn, zero_mul, eq_comm] at h
  exact (isUnit_qInt_of_coprime hkn hn).mul_right_eq_zero.1 h

/-- If `δ ^ 2 = δ + 1`, as at the golden ratio, then `[1], …, [4]` are units. -/
theorem isUnit_qInt_of_sq_eq_add_one {δ : R} (h : δ ^ 2 = δ + 1) :
    ∀ k ∈ Finset.Icc 1 4, IsUnit (qInt R δ k) := by
  intro k hk
  obtain ⟨h1, h4⟩ := Finset.mem_Icc.1 hk
  exact isUnit_qInt_of_coprime
    (Nat.coprime_of_lt_prime (by lia) (by lia) Nat.prime_five).symm (qInt_five_of_sq_eq_add_one h)

end TauCeti
