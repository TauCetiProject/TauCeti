/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.LinearMultistep.Dahlquist
import TauCeti.Analysis.Polynomial.Integral
import TauCeti.LinearAlgebra.Lagrange

/-!
# Adams methods

The `k`-step Adams-Bashforth method `TauCeti.adamsBashforth k` has the state coefficients
`α k = 1`, `α (k - 1) = -1` and `α j = 0` otherwise, and the field coefficients
`β j = ∫_(k-1)^k ℓ_j` for `j < k` and `β k = 0`, where `ℓ_j` is the Lagrange basis polynomial of
the nodes `0, ..., k - 1`. The method integrates over the last step the polynomial that
interpolates the field values at the `k` nodes before it. The `k`-step Adams-Moulton method
`TauCeti.adamsMoulton k` has the same state coefficients and the field coefficients
`β j = ∫_(k-1)^k ℓ_j` for `j ≤ k`, with the Lagrange basis polynomials of the nodes `0, ..., k`.

## Main definitions

* `TauCeti.adamsBashforth`: the `k`-step Adams-Bashforth method.
* `TauCeti.adamsMoulton`: the `k`-step Adams-Moulton method.

## Main statements

* `TauCeti.adamsBashforth_isExplicit`: the Adams-Bashforth method is explicit.
* `TauCeti.sum_adamsBashforth_α_smul`: for `0 < k`, the state part of the recurrence is
  `∑ j, α j • y (n + j) = y (n + k) - y (n + k - 1)`.
* `TauCeti.sum_adamsBashforth_α_mul`: for `0 < k`, `∑ j, α j f(j) = f(k) - f(k - 1)`.
* `TauCeti.sum_adamsBashforth_β_mul`: `∑ j, β j f(j) = ∑ i < k, f(i) ∫_(k-1)^k ℓ_i`.
* `TauCeti.adamsBashforth_orderConditions`: for `0 < k`, the Adams-Bashforth method satisfies
  the order conditions up to `k` and not up to `k + 1`, so its order is exactly `k`.
* `TauCeti.adamsBashforth_one`: the one-step Adams-Bashforth method is the explicit Euler method.
* `TauCeti.adamsMoulton_orderConditions`: for `0 < k`, the Adams-Moulton method satisfies the
  order conditions up to `k + 1` and not up to `k + 2`, so its order is exactly `k + 1`.
* `TauCeti.rho_adamsBashforth`, `TauCeti.rho_adamsMoulton`: for `0 < k`, both methods have the
  first characteristic polynomial `ρ = X ^ k - X ^ (k - 1)`.
* `TauCeti.adamsBashforth_isZeroStableWith_one`, `TauCeti.adamsMoulton_isZeroStableWith_one`:
  both methods have the zero-stability constant `1`, so they satisfy the root condition
  (`TauCeti.adamsBashforth_rootCondition`, `TauCeti.adamsMoulton_rootCondition`).
* `TauCeti.adamsBashforth_isConvergent`, `TauCeti.adamsMoulton_isConvergent`: for `0 < k`, both
  methods are consistent and therefore, by Dahlquist's equivalence theorem, convergent.
* `TauCeti.adamsBashforth_isConvergentOfOrder_iff`, `TauCeti.adamsMoulton_isConvergentOfOrder_iff`:
  on a nontrivial real normed space, the Adams-Bashforth method converges with order `q` if and only
  if `q ≤ k`, and for `0 < k` the Adams-Moulton method if and only if `q ≤ k + 1`.

The orders follow from the exactness of interpolatory quadrature on polynomials of degree less
than the number of nodes, `Lagrange.sum_eval_derivative_mul_integral_basis`. The next order
condition fails by a nonzero multiple of `∫_(k-1)^k ω`, where `ω` is the node polynomial
(`Lagrange.sum_pow_card_mul_integral_basis`). On `(k - 1, k)` the node polynomial is positive
for the Adams-Bashforth method and negative for the Adams-Moulton method.

For `0 < k`, a solution of the homogeneous recurrence `y (n + k) = y (n + k - 1)` is constant
from the index `k - 1` on, so every value is one of the starting values; this gives the
zero-stability constant `1` without locating the roots of `ρ`. For `k = 0` the only solution
is `0`.

## References

* E. Süli, *Numerical solution of ordinary differential equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022,
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>, Section 3.1 with (40)-(42).
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959v1, 2024, Sections 6.1
  and 6.2.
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

/-- For `0 < k`, the state part of the Adams-Bashforth recurrence is the difference of the last
two values: `∑ j, α j • y (n + j) = y (n + k) - y (n + k - 1)`. -/
theorem sum_adamsBashforth_α_smul {k : ℕ} (hk : 0 < k) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (y : ℕ → E) (n : ℕ) :
    ∑ j : Fin (k + 1), (adamsBashforth k).α j • y (n + j) = y (n + k) - y (n + k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, sum_eq_zero fun j _ ↦ ?_]
  · simp [neg_add_eq_sub, ← add_assoc]
  · have hj := j.isLt
    simp only [adamsBashforth_α, Fin.val_castSucc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]

/-- For `0 < k`, the state coefficients of the Adams-Bashforth method take the difference of
the last two values: `∑ j, α j f(j) = f(k) - f(k - 1)`. -/
theorem sum_adamsBashforth_α_mul {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ) :
    ∑ j : Fin (k + 1), (adamsBashforth k).α j * f ((j : ℕ) : ℝ) = f k - f (k - 1) := by
  have h := sum_adamsBashforth_α_smul hk (fun i : ℕ ↦ f i) 0
  simp only [zero_add, smul_eq_mul] at h
  rw [h, Nat.cast_pred hk]

/-- The field coefficients of the Adams-Bashforth method weight the values at the nodes
`0, ..., k - 1` with the integrals of the Lagrange basis polynomials over `[k - 1, k]`. -/
theorem sum_adamsBashforth_β_mul (k : ℕ) (f : ℝ → ℝ) :
    ∑ j : Fin (k + 1), (adamsBashforth k).β j * f ((j : ℕ) : ℝ) =
      ∑ i ∈ range k, f i * ∫ t in ((k : ℝ) - 1)..(k : ℝ),
        (Lagrange.basis (range k) (fun i : ℕ ↦ (i : ℝ)) i).eval t := by
  rw [Fin.sum_univ_castSucc, adamsBashforth_β_last, zero_mul, add_zero, sum_range]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [adamsBashforth_β, Fin.val_castSucc, ite_eq_left j.isLt, mul_comm]

/-- The node polynomial `∏ i < k, (X - i)` of the nodes `0, ..., k - 1` is nonnegative at each
`x ≥ k - 1`. -/
private theorem eval_nodal_range_nonneg {k : ℕ} {x : ℝ} (hx : (k : ℝ) - 1 ≤ x) :
    0 ≤ (Lagrange.nodal (range k) (fun i : ℕ ↦ (i : ℝ))).eval x :=
  Lagrange.eval_nodal_nonneg_of_forall_le fun i hi ↦ by
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hi
    linarith

/-- The interpolatory rule of the nodes `0, ..., m - 1` over `[k - 1, k]` is exact on the
derivative of a real polynomial `P` of degree at most `m`. -/
private theorem sum_eval_derivative_mul_integral_basis_range {k m : ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ m) :
    ∑ i ∈ range m, (derivative P).eval (i : ℝ) * ∫ t in ((k : ℝ) - 1)..(k : ℝ),
      (Lagrange.basis (range m) (fun i : ℕ ↦ (i : ℝ)) i).eval t =
        P.eval (k : ℝ) - P.eval ((k : ℝ) - 1) := by
  have hdeg : (derivative P).degree < #(range m) := by
    rw [card_range]
    rcases eq_or_ne P 0 with rfl | hP0
    · simp
    · exact (degree_derivative_lt hP0).trans_le (degree_le_of_natDegree_le hP)
  exact Lagrange.sum_eval_derivative_mul_integral_basis Nat.cast_injective.injOn hdeg _ _

/-- If a method whose state coefficients take the difference of the last two values and whose
field coefficients are the interpolatory rule of the nodes `0, ..., m - 1` over `[k - 1, k]`
satisfies the order conditions up to `m + 1`, then the node polynomial has integral `0` over
`[k - 1, k]`. -/
private theorem integral_nodal_eq_zero_of_orderConditions_succ {k m : ℕ}
    {M : LinearMultistepMethod k}
    (hα : ∀ f : ℝ → ℝ, ∑ j : Fin (k + 1), M.α j * f ((j : ℕ) : ℝ) = f k - f (k - 1))
    (hβ : ∀ f : ℝ → ℝ, ∑ j : Fin (k + 1), M.β j * f ((j : ℕ) : ℝ) =
      ∑ i ∈ range m, f i * ∫ t in ((k : ℝ) - 1)..(k : ℝ),
        (Lagrange.basis (range m) (fun i : ℕ ↦ (i : ℝ)) i).eval t)
    (h : M.OrderConditions (m + 1)) :
    ∫ t in ((k : ℝ) - 1)..(k : ℝ), (Lagrange.nodal (range m) (fun i : ℕ ↦ (i : ℝ))).eval t = 0 := by
  have hq := (LinearMultistepMethod.orderConditions_iff _).1 h (m + 1) le_rfl
  have hsum := Lagrange.sum_pow_card_mul_integral_basis
    (s := range m) (v := fun i : ℕ ↦ (i : ℝ)) Nat.cast_injective.injOn ((k : ℝ) - 1) k
  simp only [card_range] at hsum
  rw [Nat.add_sub_cancel, hα (· ^ (m + 1)), hβ (· ^ m), hsum, integral_pow] at hq
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast at hq
  field_simp at hq
  exact mul_left_cancel₀ hm (by linarith)

/-- The Adams-Bashforth method satisfies the order conditions up to `k`. -/
private theorem adamsBashforth_orderConditions_self {k : ℕ} (hk : 0 < k) :
    (adamsBashforth k).OrderConditions k := by
  refine (LinearMultistepMethod.orderConditions_iff_forall_natDegree_le _).2 fun P hP ↦ ?_
  rw [sum_adamsBashforth_α_mul hk (P.eval ·), sum_adamsBashforth_β_mul k ((derivative P).eval ·),
    sum_eval_derivative_mul_integral_basis_range hP]

/-- The Adams-Bashforth method does not satisfy the order condition for `k + 1`. -/
private theorem not_adamsBashforth_orderConditions_succ {k : ℕ} :
    ¬ (adamsBashforth k).OrderConditions (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- for `k = 0` the condition `∑ j, α j = 0` fails
    exact fun h ↦ by simpa using (LinearMultistepMethod.orderConditions_iff _).1 h 0 (Nat.zero_le _)
  -- the node polynomial is nonnegative on `[k - 1, k]`, so its integral is positive
  have hpos := Polynomial.integral_eval_pos Lagrange.nodal_ne_zero (by linarith : (k : ℝ) - 1 < k)
    fun x hx ↦ eval_nodal_range_nonneg (k := k) hx.1
  exact fun h ↦ hpos.ne' (integral_nodal_eq_zero_of_orderConditions_succ
    (sum_adamsBashforth_α_mul hk) (sum_adamsBashforth_β_mul k) h)

/-- **The order of the Adams-Bashforth method.** For `0 < k`, the `k`-step Adams-Bashforth method
satisfies the order conditions up to `k` and not up to `k + 1`: its order is exactly `k`. -/
theorem adamsBashforth_orderConditions {k : ℕ} (hk : 0 < k) :
    (adamsBashforth k).OrderConditions k ∧ ¬ (adamsBashforth k).OrderConditions (k + 1) :=
  ⟨adamsBashforth_orderConditions_self hk, not_adamsBashforth_orderConditions_succ⟩

/-- The one-step Adams-Bashforth method is the explicit Euler method: `α = (-1, 1)` and
`β = (1, 0)`. -/
theorem adamsBashforth_one : adamsBashforth 1 = ⟨![-1, 1], ![1, 0]⟩ := by
  ext j <;> fin_cases j <;> simp [Lagrange.basis_singleton]

/-! ### Adams-Moulton methods -/

/-- The `k`-step Adams-Moulton method: `α k = 1`, `α (k - 1) = -1`, the other state
coefficients are `0`, and `β j = ∫_(k-1)^k ℓ_j` for `j ≤ k`, where `ℓ_j` is the Lagrange basis
polynomial of the nodes `0, ..., k`. It is used for `0 < k`. -/
noncomputable def adamsMoulton (k : ℕ) : LinearMultistepMethod k where
  α := (adamsBashforth k).α
  β j := ∫ t in ((k : ℝ) - 1)..(k : ℝ),
    (Lagrange.basis (range (k + 1)) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ)).eval t

/-- The Adams-Moulton method has the state coefficients of the Adams-Bashforth method. -/
@[simp] theorem adamsMoulton_α (k : ℕ) : (adamsMoulton k).α = (adamsBashforth k).α :=
  (rfl)

/-- The field coefficients of the Adams-Moulton method. -/
@[simp] theorem adamsMoulton_β (k : ℕ) (j : Fin (k + 1)) :
    (adamsMoulton k).β j = ∫ t in ((k : ℝ) - 1)..(k : ℝ),
      (Lagrange.basis (range (k + 1)) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ)).eval t :=
  (rfl)

/-- The field coefficients of the Adams-Moulton method weight the values at the nodes
`0, ..., k` with the integrals of the Lagrange basis polynomials over `[k - 1, k]`. -/
theorem sum_adamsMoulton_β_mul (k : ℕ) (f : ℝ → ℝ) :
    ∑ j : Fin (k + 1), (adamsMoulton k).β j * f ((j : ℕ) : ℝ) =
      ∑ i ∈ range (k + 1), f i * ∫ t in ((k : ℝ) - 1)..(k : ℝ),
        (Lagrange.basis (range (k + 1)) (fun i : ℕ ↦ (i : ℝ)) i).eval t := by
  rw [sum_range]
  exact sum_congr rfl fun j _ ↦ by rw [adamsMoulton_β, mul_comm]

/-- The Adams-Moulton method satisfies the order conditions up to `k + 1`. -/
private theorem adamsMoulton_orderConditions_succ {k : ℕ} (hk : 0 < k) :
    (adamsMoulton k).OrderConditions (k + 1) := by
  refine (LinearMultistepMethod.orderConditions_iff_forall_natDegree_le _).2 fun P hP ↦ ?_
  rw [adamsMoulton_α, sum_adamsBashforth_α_mul hk (P.eval ·),
    sum_adamsMoulton_β_mul k ((derivative P).eval ·),
    sum_eval_derivative_mul_integral_basis_range hP]

/-- The Adams-Moulton method does not satisfy the order condition for `k + 2`. -/
private theorem not_adamsMoulton_orderConditions_add_two {k : ℕ} :
    ¬ (adamsMoulton k).OrderConditions (k + 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- for `k = 0` the condition `∑ j, α j = 0` fails
    exact fun h ↦ by simpa using (LinearMultistepMethod.orderConditions_iff _).1 h 0 (Nat.zero_le _)
  -- on `[k - 1, k]` the node polynomial is `∏ i < k, (x - i)`, which is nonnegative, times
  -- `x - k`, which is nonpositive, so the integral of its negative is positive
  have hneg := Polynomial.integral_eval_pos (neg_ne_zero.2 Lagrange.nodal_ne_zero)
    (by linarith : (k : ℝ) - 1 < k) fun x hx ↦ by
      rw [eval_neg, neg_nonneg, Lagrange.eval_nodal, prod_range_succ, ← Lagrange.eval_nodal]
      exact mul_nonpos_of_nonneg_of_nonpos (eval_nodal_range_nonneg hx.1) (sub_nonpos.2 hx.2)
  simp only [eval_neg, intervalIntegral.integral_neg] at hneg
  exact fun h ↦ (neg_pos.1 hneg).ne (integral_nodal_eq_zero_of_orderConditions_succ
    (fun f ↦ by rw [adamsMoulton_α]; exact sum_adamsBashforth_α_mul hk f)
    (sum_adamsMoulton_β_mul k) h)

/-- **The order of the Adams-Moulton method.** For `0 < k`, the `k`-step Adams-Moulton method
satisfies the order conditions up to `k + 1` and not up to `k + 2`: its order is exactly
`k + 1`. -/
theorem adamsMoulton_orderConditions {k : ℕ} (hk : 0 < k) :
    (adamsMoulton k).OrderConditions (k + 1) ∧ ¬ (adamsMoulton k).OrderConditions (k + 2) :=
  ⟨adamsMoulton_orderConditions_succ hk, not_adamsMoulton_orderConditions_add_two⟩

/-! ### Zero-stability, consistency and convergence -/

/-- For `0 < k`, the first characteristic polynomial of the Adams-Bashforth method is
`ρ = X ^ k - X ^ (k - 1)`. -/
@[simp] theorem rho_adamsBashforth {k : ℕ} (hk : 0 < k) :
    (adamsBashforth k).rho = X ^ k - X ^ (k - 1) := by
  rw [← aeval_X_left_apply (adamsBashforth k).rho, LinearMultistepMethod.aeval_rho]
  simpa using sum_adamsBashforth_α_smul hk (fun i : ℕ ↦ (X : ℝ[X]) ^ i) 0

/-- The Adams-Bashforth method has the zero-stability constant `1`: for every `k`, every real
solution of `∑ j, α j y (n + j) = 0` satisfies `|y n| ≤ ∑ s < k, |y s|`. -/
theorem adamsBashforth_isZeroStableWith_one (k : ℕ) :
    (adamsBashforth k).IsZeroStableWith 1 := by
  refine (LinearMultistepMethod.isZeroStableWith_iff _).2 fun y hy n ↦ ?_
  rw [one_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- for `k = 0` the recurrence is `y n = 0`
    have h0 : y n = 0 := by simpa using hy n
    simp [h0]
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  -- the recurrence says `y (n + i + 1) = y (n + i)`, so `y` is constant from `i` on
  have hconst (l : ℕ) : y (i + l) = y i := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have h : ∑ j : Fin (i + 2), (adamsBashforth (i + 1)).α j • y (l + j) = 0 := by
        simpa only [smul_eq_mul] using hy l
      rw [sum_adamsBashforth_α_smul i.add_one_pos, sub_eq_zero] at h
      rw [show l + (i + 1) - 1 = l + i by omega, ← add_assoc] at h
      rw [← ih, ← add_assoc, add_comm i l, h]
  have hval : y n = y (min n i) := by
    rcases le_total n i with hni | hin
    · rw [min_eq_left hni]
    · rw [min_eq_right hin, ← hconst (n - i), Nat.add_sub_cancel' hin]
  rw [hval]
  exact single_le_sum (f := fun s ↦ |y s|) (fun _ _ ↦ abs_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le (min_le_right n i)))

/-- The Adams-Bashforth method satisfies the root condition. -/
theorem adamsBashforth_rootCondition (k : ℕ) : (adamsBashforth k).RootCondition :=
  (adamsBashforth_isZeroStableWith_one k).isZeroStable.rootCondition

/-- For `0 < k`, the Adams-Bashforth method is consistent. -/
theorem adamsBashforth_isConsistent {k : ℕ} (hk : 0 < k) : (adamsBashforth k).IsConsistent :=
  (adamsBashforth k).isConsistent_iff_orderConditions_one.2
    ((adamsBashforth_orderConditions hk).1.mono hk)

/-- **Convergence of the Adams-Bashforth method.** For `0 < k`, the `k`-step Adams-Bashforth
method converges on every real normed space. -/
theorem adamsBashforth_isConvergent {k : ℕ} (hk : 0 < k) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (adamsBashforth k).IsConvergent E :=
  (adamsBashforth_isConsistent hk).isConvergent (adamsBashforth_rootCondition k) (by simp)

/-- **Order of convergence of the Adams-Bashforth method.** The `k`-step Adams-Bashforth method
converges with order `q` on a nontrivial real normed space if and only if `q ≤ k`. -/
@[simp] theorem adamsBashforth_isConvergentOfOrder_iff {k q : ℕ} (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    (adamsBashforth k).IsConvergentOfOrder E q ↔ q ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- for `k = 0` the method generates the sequence `0`, whose error is bounded
    refine ⟨fun hc ↦ ?_, fun hq ↦ ?_⟩
    · by_contra! hq
      have hρ := ((LinearMultistepMethod.isConvergentOfOrder_iff hq).1 hc).2.2.rho_eval_one
      simp at hρ
    · obtain rfl := Nat.le_zero.1 hq
      refine (LinearMultistepMethod.isConvergentOfOrder_def _).2 fun f L _ y a b hy _ ↦ ?_
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
      refine ⟨1, one_pos, M, fun h hh _ N hN Y hY n hn ↦ ?_⟩
      have hYn : Y n = 0 := by simpa using hY n hn
      have hmem : a + n * h ∈ Set.Icc a b :=
        ⟨le_add_of_nonneg_right (by positivity), le_trans (by gcongr) hN⟩
      simpa [hYn] using hM _ hmem
  · exact LinearMultistepMethod.isConvergentOfOrder_iff_le (by simp)
      (adamsBashforth_rootCondition k) (adamsBashforth_orderConditions hk).1
      (adamsBashforth_orderConditions hk).2

/-- For `0 < k`, the first characteristic polynomial of the Adams-Moulton method is
`ρ = X ^ k - X ^ (k - 1)`. -/
@[simp] theorem rho_adamsMoulton {k : ℕ} (hk : 0 < k) :
    (adamsMoulton k).rho = X ^ k - X ^ (k - 1) := by
  rw [← rho_adamsBashforth hk, LinearMultistepMethod.rho_eq_sum_monomial,
    LinearMultistepMethod.rho_eq_sum_monomial, adamsMoulton_α]

/-- The Adams-Moulton method has the zero-stability constant `1`. -/
theorem adamsMoulton_isZeroStableWith_one (k : ℕ) : (adamsMoulton k).IsZeroStableWith 1 := by
  have h := adamsBashforth_isZeroStableWith_one k
  rw [LinearMultistepMethod.isZeroStableWith_iff, ← adamsMoulton_α] at h
  exact (LinearMultistepMethod.isZeroStableWith_iff _).2 h

/-- The Adams-Moulton method satisfies the root condition. -/
theorem adamsMoulton_rootCondition (k : ℕ) : (adamsMoulton k).RootCondition :=
  (adamsMoulton_isZeroStableWith_one k).isZeroStable.rootCondition

/-- For `0 < k`, the Adams-Moulton method is consistent. -/
theorem adamsMoulton_isConsistent {k : ℕ} (hk : 0 < k) : (adamsMoulton k).IsConsistent :=
  (adamsMoulton k).isConsistent_iff_orderConditions_one.2
    ((adamsMoulton_orderConditions hk).1.mono (by omega))

/-- **Convergence of the Adams-Moulton method.** For `0 < k`, the `k`-step Adams-Moulton
method converges on every real normed space. -/
theorem adamsMoulton_isConvergent {k : ℕ} (hk : 0 < k) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : (adamsMoulton k).IsConvergent E :=
  (adamsMoulton_isConsistent hk).isConvergent (adamsMoulton_rootCondition k) (by simp)

/-- **Order of convergence of the Adams-Moulton method.** For `0 < k`, the `k`-step Adams-Moulton
method converges with order `q` on a nontrivial real normed space if and only if `q ≤ k + 1`. -/
@[simp] theorem adamsMoulton_isConvergentOfOrder_iff {k q : ℕ} (hk : 0 < k) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    (adamsMoulton k).IsConvergentOfOrder E q ↔ q ≤ k + 1 :=
  LinearMultistepMethod.isConvergentOfOrder_iff_le (by simp) (adamsMoulton_rootCondition k)
    (adamsMoulton_orderConditions hk).1 (adamsMoulton_orderConditions hk).2

end TauCeti
