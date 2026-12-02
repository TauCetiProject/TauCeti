/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Dirichlet inverses of multiplicative functions

If `f` is a multiplicative arithmetic function and `f * g = 1` for the Dirichlet convolution, then
`g` is multiplicative.

## Main results

* `ArithmeticFunction.IsMultiplicative.of_mul_eq_one`: a Dirichlet inverse of a multiplicative
  function is multiplicative.
-/

public section

namespace ArithmeticFunction

variable {R : Type*} [CommSemiring R] {f g : ArithmeticFunction R}

/-- **A Dirichlet inverse of a multiplicative function is multiplicative.** If `f` is
multiplicative and `f * g = 1`, then `g` is multiplicative. -/
theorem IsMultiplicative.of_mul_eq_one (hf : f.IsMultiplicative) (hfg : f * g = 1) :
    g.IsMultiplicative := by
  have hg1 : g 1 = 1 := by
    have h := congrArg (fun F : ArithmeticFunction R ↦ F 1) hfg
    simpa only [mul_apply_one, hf.map_one, one_mul, one_one] using h
  -- Let `h` be the multiplicative function with the values of `g` at the prime powers.
  obtain ⟨h, h_apply⟩ : ∃ h : ArithmeticFunction R,
      ∀ n ≠ 0, h n = n.factorization.prod fun p k ↦ g (p ^ k) :=
    ⟨⟨fun n ↦ if n = 0 then 0 else n.factorization.prod fun p k ↦ g (p ^ k), by simp⟩,
      fun n hn ↦ by simp [hn]⟩
  have hh : h.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.2 ⟨?_, fun {m n} hm hn hmn ↦ ?_⟩
    · rw [h_apply 1 one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]
    · rw [h_apply _ (mul_ne_zero hm hn), h_apply m hm, h_apply n hn,
        Nat.factorization_mul_of_coprime hmn, Finsupp.prod_add_index_of_disjoint]
      simpa only [Nat.support_factorization] using hmn.disjoint_primeFactors
  have h_pow {p k : ℕ} (hp : p.Prime) : h (p ^ k) = g (p ^ k) := by
    rw [h_apply _ (pow_ne_zero k hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
    rw [pow_zero, hg1]
  -- Then `f * h` and `1` are multiplicative and agree at the prime powers.
  have hfh : f * h = 1 := by
    rw [(hf.mul hh).eq_iff_eq_on_prime_powers _ _ isMultiplicative_one]
    intro p k hp
    rw [← hfg, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨j, -, hj⟩ :=
      (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ (Nat.mem_divisorsAntidiagonal.1 hx).1)
    rw [hj, h_pow hp]
  -- Inverses are unique.
  have hgh : g = h := by
    calc g = g * (f * h) := by rw [hfh, mul_one]
      _ = f * g * h := by rw [← mul_assoc, mul_comm g f]
      _ = h := by rw [hfg, one_mul]
  exact hgh ▸ hh

end ArithmeticFunction
