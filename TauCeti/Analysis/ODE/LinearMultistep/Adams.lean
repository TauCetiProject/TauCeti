/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.LinearMultistep.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.Integral

/-!
# Adams-Bashforth methods

The `k`-step Adams-Bashforth method `TauCeti.adamsBashforth k` has the state coefficients
`α k = 1`, `α (k - 1) = -1` and `α j = 0` otherwise, and the field coefficients
`β j = ∫_(k-1)^k ℓ_j` for `j < k` and `β k = 0`, where `ℓ_j` is the Lagrange basis polynomial of
the nodes `0, ..., k - 1`. The method integrates over the last step the polynomial that
interpolates the field values at the `k` nodes before it.

## Main definitions

* `TauCeti.adamsBashforth`: the `k`-step Adams-Bashforth method.

## Main statements

* `TauCeti.adamsBashforth_isExplicit`: the method is explicit.
* `TauCeti.sum_adamsBashforth_α_mul`: for `0 < k`, `∑ j, α j f(j) = f(k) - f(k - 1)`.
* `TauCeti.sum_adamsBashforth_β_mul`: `∑ j, β j f(j) = ∑ i < k, f(i) ∫_(k-1)^k ℓ_i`.
* `TauCeti.adamsBashforth_orderConditions`: for `0 < k`, the method satisfies the order
  conditions up to `k` and not up to `k + 1`, so its order is exactly `k`.
* `TauCeti.adamsBashforth_one`: the one-step method is the explicit Euler method.

The order `k` follows from the exactness of interpolatory quadrature on polynomials of degree
`< k`, `Lagrange.integral_eval_eq_sum_mul_integral_basis`. The order condition for `k + 1` fails
by `(k + 1) ∫_(k-1)^k ω`, where `ω = ∏ i < k, (X - i)` is the node polynomial, which is positive
on `(k - 1, k)`.

## References

* E. Süli, *Numerical solution of ordinary differential equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022,
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>, Section 3.1 with (40)-(42).
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959v1, 2024, Section 6.1.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The `k`-step Adams-Bashforth method: `α k = 1`, `α (k - 1) = -1`, the other state
coefficients are `0`, and `β j = ∫_(k-1)^k ℓ_j` for `j < k`, `β k = 0`, where `ℓ_j` is the
Lagrange basis polynomial of the nodes `0, ..., k - 1`. It is used for `0 < k`. -/
noncomputable def adamsBashforth (k : ℕ) : LinearMultistepMethod k where
  α j := if (j : ℕ) = k then 1 else if (j : ℕ) + 1 = k then -1 else 0
  β j := if (j : ℕ) < k then
      ∫ t in ((k : ℝ) - 1)..(k : ℝ),
        (Lagrange.basis (range k) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ)).eval t
    else 0

/-- The state coefficients of the Adams-Bashforth method. -/
@[simp] theorem adamsBashforth_α (k : ℕ) (j : Fin (k + 1)) :
    (adamsBashforth k).α j = if (j : ℕ) = k then 1 else if (j : ℕ) + 1 = k then -1 else 0 :=
  (rfl)

/-- The field coefficients of the Adams-Bashforth method. -/
@[simp] theorem adamsBashforth_β (k : ℕ) (j : Fin (k + 1)) :
    (adamsBashforth k).β j = if (j : ℕ) < k then
      ∫ t in ((k : ℝ) - 1)..(k : ℝ),
        (Lagrange.basis (range k) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ)).eval t
    else 0 :=
  (rfl)

/-- The newest field coefficient of the Adams-Bashforth method is `0`. -/
theorem adamsBashforth_β_last (k : ℕ) : (adamsBashforth k).β (Fin.last k) = 0 := by
  simp

/-- The Adams-Bashforth method is explicit. -/
theorem adamsBashforth_isExplicit (k : ℕ) : (adamsBashforth k).IsExplicit :=
  (LinearMultistepMethod.isExplicit_iff _).2 (adamsBashforth_β_last k)

/-- For `0 < k`, the state coefficients of the Adams-Bashforth method take the difference of
the last two values: `∑ j, α j f(j) = f(k) - f(k - 1)`. -/
theorem sum_adamsBashforth_α_mul {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ) :
    ∑ j : Fin (k + 1), (adamsBashforth k).α j * f ((j : ℕ) : ℝ) = f k - f (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, sum_eq_zero fun j _ ↦ ?_]
  · simp [neg_add_eq_sub]
  · have hj := j.isLt
    simp only [adamsBashforth_α, Fin.val_castSucc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]

/-- The field coefficients of the Adams-Bashforth method weight the values at the nodes
`0, ..., k - 1` with the integrals of the Lagrange basis polynomials over `[k - 1, k]`. -/
theorem sum_adamsBashforth_β_mul (k : ℕ) (f : ℝ → ℝ) :
    ∑ j : Fin (k + 1), (adamsBashforth k).β j * f ((j : ℕ) : ℝ) =
      ∑ i ∈ range k, f i * ∫ t in ((k : ℝ) - 1)..(k : ℝ),
        (Lagrange.basis (range k) (fun i : ℕ ↦ (i : ℝ)) i).eval t := by
  rw [Fin.sum_univ_castSucc, adamsBashforth_β_last, zero_mul, add_zero, sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [adamsBashforth_β, Fin.val_castSucc, ite_eq_left j.isLt, mul_comm]

/-- The Adams-Bashforth method satisfies the order conditions up to `k`. -/
private theorem adamsBashforth_orderConditions_self {k : ℕ} (hk : 0 < k) :
    (adamsBashforth k).OrderConditions k := by
  refine (LinearMultistepMethod.orderConditions_iff_forall_natDegree_le _).2 fun P hP ↦ ?_
  have hlt : (derivative P).natDegree < k := by
    have := natDegree_derivative_le P
    omega
  have hdeg : (derivative P).degree < #(range k) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hlt)
  rw [sum_adamsBashforth_α_mul hk (P.eval ·), sum_adamsBashforth_β_mul k ((derivative P).eval ·),
    ← Lagrange.integral_eval_eq_sum_mul_integral_basis Nat.cast_injective.injOn hdeg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Polynomial.hasDerivAt P x)
      ((Polynomial.continuous _).intervalIntegrable _ _)]

/-- The Adams-Bashforth method does not satisfy the order condition for `k + 1`. -/
private theorem not_adamsBashforth_orderConditions_succ {k : ℕ} (hk : 0 < k) :
    ¬ (adamsBashforth k).OrderConditions (k + 1) := by
  intro h
  have hq := (LinearMultistepMethod.orderConditions_iff _).1 h (k + 1) le_rfl
  rw [Nat.add_sub_cancel, sum_adamsBashforth_α_mul hk (· ^ (k + 1)),
    sum_adamsBashforth_β_mul k (· ^ k)] at hq
  set ω := Lagrange.nodal (range k) (fun i : ℕ ↦ (i : ℝ))
  -- `X ^ k - ω` has degree `< k` and takes the values `i ^ k` at the nodes
  have hR : ((X : ℝ[X]) ^ k - ω).degree < #(range k) := by
    have hdeg : (X ^ k : ℝ[X]).degree = ω.degree := by
      rw [degree_X_pow, Lagrange.degree_nodal, card_range]
    simpa [card_range, degree_X_pow] using degree_sub_lt_left hdeg (pow_ne_zero k X_ne_zero)
      (by rw [leadingCoeff_X_pow, Lagrange.nodal_monic.leadingCoeff])
  have hsum : ∑ i ∈ range k, (i : ℝ) ^ k * ∫ t in ((k : ℝ) - 1)..(k : ℝ),
      (Lagrange.basis (range k) (fun i : ℕ ↦ (i : ℝ)) i).eval t =
      (∫ x in ((k : ℝ) - 1)..(k : ℝ), x ^ k) - ∫ x in ((k : ℝ) - 1)..(k : ℝ), ω.eval x := by
    rw [← intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow k)
      ((Polynomial.continuous ω).intervalIntegrable _ _)]
    have hexact := Lagrange.integral_eval_eq_sum_mul_integral_basis Nat.cast_injective.injOn hR
      ((k : ℝ) - 1) k
    simp only [eval_sub, eval_pow, eval_X] at hexact
    rw [hexact]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Lagrange.eval_nodal_at_node hi, sub_zero]
  -- `ω` is nonnegative on `[k - 1, k]`, so its integral is positive
  have hpos : 0 < ∫ x in ((k : ℝ) - 1)..(k : ℝ), ω.eval x := by
    refine Polynomial.integral_eval_pos Lagrange.nodal_ne_zero (by linarith) fun x hx ↦ ?_
    rw [Lagrange.eval_nodal]
    refine prod_nonneg fun i hi ↦ sub_nonneg.2 ?_
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hi
    linarith [hx.1]
  rw [hsum, integral_pow] at hq
  push_cast at hq
  rw [mul_sub, mul_div_cancel₀ _ (by positivity)] at hq
  have : 0 < ((k : ℝ) + 1) * ∫ x in ((k : ℝ) - 1)..(k : ℝ), ω.eval x :=
    mul_pos (by positivity) hpos
  linarith

/-- **The order of the Adams-Bashforth method.** For `0 < k`, the `k`-step Adams-Bashforth method
satisfies the order conditions up to `k` and not up to `k + 1`: its order is exactly `k`. -/
theorem adamsBashforth_orderConditions {k : ℕ} (hk : 0 < k) :
    (adamsBashforth k).OrderConditions k ∧ ¬ (adamsBashforth k).OrderConditions (k + 1) :=
  ⟨adamsBashforth_orderConditions_self hk, not_adamsBashforth_orderConditions_succ hk⟩

/-- The one-step Adams-Bashforth method is the explicit Euler method: `α = (-1, 1)` and
`β = (1, 0)`. -/
theorem adamsBashforth_one : adamsBashforth 1 = ⟨![-1, 1], ![1, 0]⟩ := by
  ext j <;> fin_cases j <;> simp [Lagrange.basis_singleton]

end TauCeti
