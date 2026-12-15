/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Combinatorics.Enumerative.ExponentialFormula

/-!
# Euler polynomials and their generating function

The Euler polynomials `Eₙ ∈ ℚ[X]` are defined by strong recursion,
`Eₙ = Xⁿ - ½ ∑_{k<n} (n choose k) Eₖ`. This is the recurrence
`∑_{k ≤ n} (n choose k) Eₖ + Eₙ = 2 Xⁿ` (DLMF 24.5.2), solved for `Eₙ`.

## Main definitions

* `Polynomial.euler n`: the `n`-th Euler polynomial `Eₙ`.

## Main statements

* `Polynomial.euler_def`: the recursion `Eₙ = Xⁿ - ½ ∑_{k<n} (n choose k) Eₖ`.
* `Polynomial.sum_range_choose_smul_euler_add`:
  `∑_{k ≤ n} (n choose k) Eₖ + Eₙ = 2 Xⁿ`.
* `Polynomial.euler_zero`, `Polynomial.euler_one`: `E₀ = 1` and `E₁ = X - 1/2`.
* `Polynomial.natDegree_euler`, `Polynomial.euler_monic`: `Eₙ` is monic of degree `n`.
* `Polynomial.euler_generating_function`: for a commutative `ℚ`-algebra `A` and `t ∈ A`,
  `(∑ Eₙ(t) Xⁿ / n!) * (e^X + 1) = 2 e^{tX}` in `A⟦X⟧` (DLMF 24.2.8).

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.2.8, p. 588, and 24.5.2, p. 591.
-/

public section

open Finset
open scoped Nat

namespace Polynomial

/-- The Euler polynomials, by the recursion `Eₙ = Xⁿ - ½ ∑_{k<n} (n choose k) Eₖ`. -/
noncomputable def euler (n : ℕ) : ℚ[X] :=
  X ^ n - C (1 / 2) * ∑ k : Fin n, ((n.choose k : ℚ) • euler k)
decreasing_by exact k.isLt

/-- The recursion of `euler` as a sum over `Fin n`. -/
theorem euler_def' (n : ℕ) :
    euler n = X ^ n - C (1 / 2) * ∑ k : Fin n, ((n.choose k : ℚ) • euler k) := by
  rw [euler]

/-- The recursion `Eₙ = Xⁿ - ½ ∑_{k<n} (n choose k) Eₖ`. -/
theorem euler_def (n : ℕ) :
    euler n = X ^ n - C (1 / 2) * ∑ k ∈ range n, ((n.choose k : ℚ) • euler k) := by
  rw [euler_def', Fin.sum_univ_eq_sum_range fun k => (n.choose k : ℚ) • euler k]

/-- `E₀ = 1`. -/
@[simp]
theorem euler_zero : euler 0 = 1 := by
  rw [euler_def]
  simp

/-- `E₁ = X - 1/2`. -/
@[simp]
theorem euler_one : euler 1 = X - C (1 / 2) := by
  rw [euler_def]
  simp

/-- The recurrence `∑_{k ≤ n} (n choose k) Eₖ + Eₙ = 2 Xⁿ` (DLMF 24.5.2). -/
theorem sum_range_choose_smul_euler_add (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) • euler k + euler n = 2 * X ^ n := by
  have h2 : C (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]
    norm_num
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_smul]
  linear_combination 2 * euler_def n - (∑ k ∈ range n, (n.choose k : ℚ) • euler k) * h2

/-- The sum in the recursion of `euler n` has degree less than `n`. -/
private theorem degree_C_mul_sum_lt (n : ℕ) (ih : ∀ k < n, (euler k).natDegree = k) :
    (C (1 / 2) * ∑ k ∈ range n, (n.choose k : ℚ) • euler k).degree < (X ^ n : ℚ[X]).degree := by
  rw [degree_X_pow, ← mem_degreeLT, C_mul']
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_)
  rw [mem_degreeLT]
  exact (degree_le_of_natDegree_le (ih k (mem_range.1 hk)).le).trans_lt
    (WithBot.coe_lt_coe.2 (mem_range.1 hk))

/-- `Eₙ` has degree `n`. -/
@[simp]
theorem natDegree_euler (n : ℕ) : (euler n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [euler_def, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt
      (degree_C_mul_sum_lt n ih)), natDegree_X_pow]

/-- `Eₙ` is monic of degree `n`. -/
theorem euler_monic (n : ℕ) : (euler n).Monic ∧ (euler n).natDegree = n := by
  refine ⟨?_, natDegree_euler n⟩
  rw [euler_def]
  exact (monic_X_pow n).sub_of_left (degree_C_mul_sum_lt n fun k _ => natDegree_euler k)

/-- The generating function of the Euler polynomials in product form,
`(∑ Eₙ(t) Xⁿ / n!) * (e^X + 1) = 2 e^{tX}`, over a commutative `ℚ`-algebra `A`
(DLMF 24.2.8). -/
theorem euler_generating_function {A : Type*} [CommRing A] [Algebra ℚ A] (t : A) :
    PowerSeries.mk (fun n => aeval t ((1 / n ! : ℚ) • euler n)) * (PowerSeries.exp A + 1) =
      2 * PowerSeries.rescale t (PowerSeries.exp A) := by
  set a : ℕ → A := fun n => aeval t (euler n)
  have hmk : PowerSeries.mk (fun n => aeval t ((1 / n ! : ℚ) • euler n)) = TauCeti.egf a := by
    ext n
    rw [PowerSeries.coeff_mk, TauCeti.coeff_egf, map_smul, Algebra.smul_def]
  have hexp := (TauCeti.egf_eq_egf_mul_exp_iff a
    fun n => ∑ k ∈ range (n + 1), n.choose k • a k).2 fun _ => rfl
  have hrhs : 2 * PowerSeries.rescale t (PowerSeries.exp A) = TauCeti.egf fun n => 2 * t ^ n := by
    ext n
    rw [two_mul, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, TauCeti.coeff_egf]
    ring
  rw [hmk, mul_add, mul_one, ← hexp, ← TauCeti.egf_add, hrhs, TauCeti.egf_inj]
  funext n
  simpa only [Pi.add_apply, a, map_add, map_sum, Nat.cast_smul_eq_nsmul, map_nsmul, map_mul,
    map_ofNat, aeval_X_pow] using congrArg (aeval t) (sum_range_choose_smul_euler_add n)

end Polynomial
