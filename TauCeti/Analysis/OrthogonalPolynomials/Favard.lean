/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.Functional
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.LinearAlgebra.Matrix.Hankel.Hamburger

/-!
# Favard's theorem

Let `α β : ℕ → ℝ` with `β_{n+1} > 0` for every `n`, and let `p_n = monicThreeTerm α β n` be the
monic polynomials of the recurrence `p₀ = 1`, `p₁ = x - α₀`,
`p_{n+2} = (x - α_{n+1}) p_{n+1} - β_{n+1} p_n`. *Favard's theorem* says that there is a
probability measure `μ` on `ℝ`, with finite moments and infinite support, whose monic orthogonal
polynomials are the `p_n` (DLMF §18.2(viii)): every sequence of monic polynomials satisfying a
three-term recurrence with positive `β_n` is orthogonal on the real line. It is the converse of the
recurrence `TauCeti.OrthogonalPolynomials.monic_eq_monicThreeTerm` of the monic orthogonal
polynomials of an orthogonality measure.

The probability orthogonality measures with these monic orthogonal polynomials are exactly the
measures whose moments are those of the functional of the recurrence
`L = Polynomial.recurrenceFunctional α β`, which sends a polynomial to its coordinate on `p₀` in
the basis `(p_n)`; for such a measure `∫ q dμ = L q` for every polynomial `q`.

The theorem holds for the other forms of the recurrence: a system `p` with `p₀` a nonzero constant
satisfying the second form `x p_n = a_n p_{n+1} + b_n p_n + c_n p_{n-1}` (DLMF 18.2.10) with
`a_n c_{n+1} > 0`, or the first form `p_{n+1} = (A_n x + B_n) p_n - C_n p_{n-1}` (DLMF 18.2.8)
with `A_n A_{n+1} C_{n+1} > 0`, is an orthogonal system for a probability orthogonality measure.
A system `q` with `q₀ = 1` satisfying the orthonormal form
`x q_n = a_n q_{n+1} + b_n q_n + a_{n-1} q_{n-1}` (DLMF 18.2.11_8) with every `a_n > 0` is the
orthonormal system of a probability orthogonality measure. In each case the theorem also names the
coefficients of the monic recurrence of the measure.

## Main results

* `TauCeti.OrthogonalPolynomials.exists_represents_recurrenceFunctional`: the moment sequence of
  the functional of the recurrence is the moment sequence of a measure.
* `TauCeti.OrthogonalPolynomials.integral_eval_eq_recurrenceFunctional`: a measure with the
  moments of the functional of the recurrence integrates every polynomial as the functional does.
* `TauCeti.OrthogonalPolynomials.represents_recurrenceFunctional_iff`: a measure has the moments of
  the functional of the recurrence iff it is a probability orthogonality measure with
  `monic μ = monicThreeTerm α β`.
* `TauCeti.OrthogonalPolynomials.favard`: **Favard's theorem**.
* `TauCeti.OrthogonalPolynomials.exists_isOrthogonal_of_X_mul_eq`: Favard's theorem for the second
  form of the recurrence.
* `TauCeti.OrthogonalPolynomials.exists_isOrthogonal_of_eq_mul_sub`: Favard's theorem for the first
  form of the recurrence.
* `TauCeti.OrthogonalPolynomials.exists_orthonormal_eq`: Favard's theorem for the orthonormal form
  of the recurrence.

## Implementation notes

A measure with the moments of `L` exists by Hamburger's theorem
(`TauCeti.posSemidef_hankel_iff_exists_represents`), since `L(q²) ≥ 0` for every polynomial `q`
says that the infinite Hankel matrix of these moments is positive semidefinite. The positivity
`L(q²) > 0` for `q ≠ 0` makes its support infinite, and the orthogonality `L(q p_n) = 0` for
`deg q < n` identifies its monic orthogonal polynomials. Chihara and Ismail instead extract the
measure from the Gauss rules of `L` by Helly's selection theorem.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 4.4, pp. 21–22, and Ch. II, Theorem 3.2, p. 58.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.5.2, p. 31.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 5.10, p. 100.
* *NIST Digital Library of Mathematical Functions*, §18.2(viii).
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {α β : ℕ → ℝ}

/-- **The moment functional of a recurrence with positive `β_n` is represented by a measure.**
If `β_{n+1} > 0` for every `n`, some measure `μ` on `ℝ` has the moments of the functional of the
recurrence: every `x ↦ xᵏ` is `μ`-integrable and `∫ xᵏ dμ = L(Xᵏ)`. -/
theorem exists_represents_recurrenceFunctional (hβ : ∀ n, 0 < β (n + 1)) :
    ∃ μ : Measure ℝ, Represents μ fun k ↦ recurrenceFunctional α β (X ^ k) := by
  refine (posSemidef_hankel_iff_exists_represents _).1
    ((posSemidef_hankel_iff fun k ↦ recurrenceFunctional α β (X ^ k)).2 fun q ↦ ?_)
  rw [rieszFunctional_moments]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  refine (recurrenceFunctional_mul_self_pos α β hq fun k hk _ ↦ ?_).le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  exact hβ k

section Represents

variable (h : Represents μ fun k ↦ recurrenceFunctional α β (X ^ k))
include h

/-- A measure with the moments of the functional of a recurrence integrates every polynomial as
the functional does. -/
theorem integral_eval_eq_recurrenceFunctional (q : ℝ[X]) :
    ∫ x, q.eval x ∂μ = recurrenceFunctional α β q := by
  rw [(h.representsUpTo q.natDegree).integral_eval le_rfl, rieszFunctional_moments]

/-- For a measure with the moments of the functional `L` of a recurrence, the pairing is
`⟨p, q⟩ = L(p q)`. -/
theorem pairing_eq_recurrenceFunctional (p q : ℝ[X]) :
    pairing μ p q = recurrenceFunctional α β (p * q) := by
  rw [pairing_def, ← integral_eval_eq_recurrenceFunctional h]
  simp only [eval_mul]

/-- A measure with the moments of the functional of a recurrence is a probability measure. -/
theorem isProbabilityMeasure_of_represents_recurrenceFunctional : IsProbabilityMeasure μ := by
  rw [isProbabilityMeasure_iff_real]
  simpa using integral_eval_eq_recurrenceFunctional h 1

/-- A measure with the moments of the functional of a recurrence with positive `β_n` is an
orthogonality measure. -/
theorem isOrthogonalityMeasure_of_represents_recurrenceFunctional (hβ : ∀ n, 0 < β (n + 1)) :
    IsOrthogonalityMeasure μ := by
  refine isOrthogonalityMeasure_iff_pairing_self_pos.2 ⟨h.integrable_pow, fun q hq ↦ ?_⟩
  rw [pairing_eq_recurrenceFunctional h]
  refine recurrenceFunctional_mul_self_pos α β hq fun k hk _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  exact hβ k

/-- The monic orthogonal polynomials of a measure with the moments of the functional of a
recurrence with positive `β_n` are the polynomials of the recurrence. -/
theorem monic_eq_monicThreeTerm_of_represents_recurrenceFunctional (hβ : ∀ n, 0 < β (n + 1)) :
    monic μ = monicThreeTerm α β := by
  have hμ := isOrthogonalityMeasure_of_represents_recurrenceFunctional h hβ
  funext n
  refine (eq_monic hμ.integrable_pow (hμ.natCast_le_encard_support n) (monic_monicThreeTerm α β n)
    (natDegree_monicThreeTerm α β n) fun q hq ↦ ?_).symm
  rw [pairing_eq_recurrenceFunctional h, mul_comm]
  exact recurrenceFunctional_mul_monicThreeTerm_eq_zero α β hq

end Represents

/-- **The measures of a recurrence are those with the moments of its functional.** If
`β_{n+1} > 0` for every `n`, a measure `μ` on `ℝ` is a probability orthogonality measure with
`monic μ = monicThreeTerm α β` iff every `x ↦ xᵏ` is `μ`-integrable with
`∫ xᵏ dμ = L(Xᵏ)` for the functional `L = recurrenceFunctional α β` of the recurrence. -/
theorem represents_recurrenceFunctional_iff (hβ : ∀ n, 0 < β (n + 1)) :
    Represents μ (fun k ↦ recurrenceFunctional α β (X ^ k)) ↔
      IsProbabilityMeasure μ ∧ IsOrthogonalityMeasure μ ∧ monic μ = monicThreeTerm α β := by
  refine ⟨fun h ↦ ⟨isProbabilityMeasure_of_represents_recurrenceFunctional h,
    isOrthogonalityMeasure_of_represents_recurrenceFunctional h hβ,
    monic_eq_monicThreeTerm_of_represents_recurrenceFunctional h hβ⟩, fun ⟨_, hμ, hmonic⟩ ↦ ?_⟩
  -- integration against `μ` takes the value `1` on `p₀` and `0` on `p_{n+1}`, so it is `L`
  have hL : rieszFunctional (ProbabilityTheory.moment id · μ) = recurrenceFunctional α β := by
    refine (eq_recurrenceFunctional_iff α β _).2 ⟨?_, fun n ↦ ?_⟩
    · rw [← integral_eval_eq_rieszFunctional_moment hμ.integrable_pow]
      simp
    · rw [← integral_eval_eq_rieszFunctional_moment hμ.integrable_pow, ← hmonic]
      simpa [pairing_def] using pairing_monic_eq_zero hμ.integrable_pow
        (q := 1) (n := n + 1) (by simp)
  refine represents_iff.2 fun k ↦ ⟨hμ.integrable_pow k, ?_⟩
  rw [← hL, rieszFunctional_X_pow, ProbabilityTheory.moment_def]
  simp

/-- **Favard's theorem** (Chihara, Ch. I, Theorem 4.4, combined with the representation theorem
Ch. II, Theorem 3.2; Ismail, Theorem 2.5.2; Schmüdgen, Theorem 5.10; DLMF §18.2(viii)). For every
`α : ℕ → ℝ` and every `β : ℕ → ℝ` with `β_{n+1} > 0`, there is a probability orthogonality measure
whose monic orthogonal polynomials are the polynomials `monicThreeTerm α β` of the recurrence
`p₀ = 1`, `p₁ = x - α₀`, `p_{n+2} = (x - α_{n+1}) p_{n+1} - β_{n+1} p_n`. -/
theorem favard (α β : ℕ → ℝ) (hβ : ∀ n, 0 < β (n + 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsOrthogonalityMeasure μ ∧
      monic μ = monicThreeTerm α β := by
  obtain ⟨μ, h⟩ := exists_represents_recurrenceFunctional hβ
  exact ⟨μ, (represents_recurrenceFunctional_iff hβ).1 h⟩

/-! ### The other forms of the recurrence -/

/-- **Favard's theorem for the second form of the recurrence.** Let `p₀` be a nonzero constant,
`x p₀ = a₀ p₁ + b₀ p₀` and `x p_{n+1} = a_{n+1} p_{n+2} + b_{n+1} p_{n+1} + c_{n+1} p_n`
(DLMF 18.2.10), with `a_n c_{n+1} > 0` for every `n`. Then `p` is an orthogonal system for a
probability orthogonality measure, whose monic recurrence has the coefficients `α_n = b_n` and
`β_{n+1} = a_n c_{n+1}`. -/
theorem exists_isOrthogonal_of_X_mul_eq {p : ℕ → ℝ[X]} {a b c : ℕ → ℝ} {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (hp₀ : p 0 = C k₀) (h₀ : X * p 0 = C (a 0) * p 1 + C (b 0) * p 0)
    (hrec : ∀ n, X * p (n + 1) =
      C (a (n + 1)) * p (n + 2) + C (b (n + 1)) * p (n + 1) + C (c (n + 1)) * p n)
    (hac : ∀ n, 0 < a n * c (n + 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsOrthogonalityMeasure μ ∧ IsOrthogonal μ p ∧
      monic μ = monicThreeTerm b (fun k ↦ a (k - 1) * c k) := by
  have ha (n : ℕ) : a n ≠ 0 := left_ne_zero_of_mul (hac n).ne'
  obtain ⟨μ, hprob, hμ, hmonic⟩ := favard b (fun k ↦ a (k - 1) * c k) hac
  refine ⟨μ, hprob, hμ, (isOrthogonal_iff hμ p).2 fun n ↦ ⟨k₀ / ∏ k ∈ range n, a k, ?_, ?_⟩,
    hmonic⟩
  · exact div_ne_zero hk₀ (prod_ne_zero_iff.2 fun k _ ↦ ha k)
  · rw [hmonic]
    exact eq_C_mul_monicThreeTerm_of_X_mul_eq (fun k _ ↦ ha k) hp₀ (fun _ ↦ h₀) fun k _ ↦ hrec k

/-- **Favard's theorem for the first form of the recurrence.** Let `p₀` be a nonzero constant,
`p₁ = (A₀ x + B₀) p₀` and `p_{n+2} = (A_{n+1} x + B_{n+1}) p_{n+1} - C_{n+1} p_n`
(DLMF 18.2.8), with `A_n A_{n+1} C_{n+1} > 0` for every `n` (DLMF 18.2.9_5). Then `p` is an
orthogonal system for a probability orthogonality measure, whose monic recurrence has the
coefficients `α_n = -B_n / A_n` and `β_{n+1} = C_{n+1} / (A_n A_{n+1})`. -/
theorem exists_isOrthogonal_of_eq_mul_sub {p : ℕ → ℝ[X]} {A B C' : ℕ → ℝ} {k₀ : ℝ}
    (hk₀ : k₀ ≠ 0) (hp₀ : p 0 = C k₀) (h₁ : p 1 = (C (A 0) * X + C (B 0)) * p 0)
    (hrec : ∀ n, p (n + 2) =
      (C (A (n + 1)) * X + C (B (n + 1))) * p (n + 1) - C (C' (n + 1)) * p n)
    (hABC : ∀ n, 0 < A n * A (n + 1) * C' (n + 1)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsOrthogonalityMeasure μ ∧ IsOrthogonal μ p ∧
      monic μ = monicThreeTerm (fun n ↦ -(B n / A n)) (fun k ↦ (A (k - 1))⁻¹ * (C' k / A k)) := by
  have hA (n : ℕ) : A n ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hABC n).ne')
  have hinv (n : ℕ) : C (A n)⁻¹ * C (A n) = 1 := by rw [← C_mul, inv_mul_cancel₀ (hA n), C_1]
  have hdiv (x : ℝ) (n : ℕ) : C (x / A n) = C (A n)⁻¹ * C x := by rw [← C_mul, div_eq_inv_mul]
  -- the second form, with `a_n = A_n⁻¹`, `b_n = -B_n / A_n` and `c_n = C_n / A_n`
  have h₀ : X * p 0 = C (A 0)⁻¹ * p 1 + C (-(B 0 / A 0)) * p 0 := by
    rw [h₁, C_neg, hdiv]
    linear_combination (-(X * p 0)) * hinv 0
  have hrec' (n : ℕ) : X * p (n + 1) = C (A (n + 1))⁻¹ * p (n + 2) +
      C (-(B (n + 1) / A (n + 1))) * p (n + 1) + C (C' (n + 1) / A (n + 1)) * p n := by
    rw [hrec n, C_neg, hdiv, hdiv]
    linear_combination (-(X * p (n + 1))) * hinv (n + 1)
  have hac (n : ℕ) : 0 < (A n)⁻¹ * (C' (n + 1) / A (n + 1)) := by
    have hsq : 0 < (A n * A (n + 1)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (hA n) (hA (n + 1)))
    convert div_pos (hABC n) hsq using 1
    field_simp
  exact exists_isOrthogonal_of_X_mul_eq (a := fun n ↦ (A n)⁻¹) (b := fun n ↦ -(B n / A n))
    (c := fun n ↦ C' n / A n) hk₀ hp₀ h₀ hrec' hac

/-- **Favard's theorem for the orthonormal form of the recurrence.** Let `a_n > 0` for every `n`,
`q₀ = 1`, `x q₀ = a₀ q₁ + b₀ q₀` and `x q_{n+1} = a_{n+1} q_{n+2} + b_{n+1} q_{n+1} + a_n q_n`
(DLMF 18.2.11_8, with `a_n = √β_{n+1}`). Then the `q_n` are the orthonormal polynomials of a
probability orthogonality measure, whose monic recurrence has the coefficients `α_n = b_n` and
`β_{n+1} = a_n²`. -/
theorem exists_orthonormal_eq {q : ℕ → ℝ[X]} {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hq₀ : q 0 = 1)
    (h₀ : X * q 0 = C (a 0) * q 1 + C (b 0) * q 0)
    (hrec : ∀ n, X * q (n + 1) =
      C (a (n + 1)) * q (n + 2) + C (b (n + 1)) * q (n + 1) + C (a n) * q n) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsOrthogonalityMeasure μ ∧ orthonormal μ = q ∧
      monic μ = monicThreeTerm b (fun k ↦ a (k - 1) * a (k - 1)) := by
  have hβ (n : ℕ) : 0 < (fun k ↦ a (k - 1) * a (k - 1)) (n + 1) := mul_pos (ha n) (ha n)
  obtain ⟨μ, h⟩ := exists_represents_recurrenceFunctional (α := b)
    (β := fun k ↦ a (k - 1) * a (k - 1)) hβ
  obtain ⟨hprob, hμ, hmonic⟩ := (represents_recurrenceFunctional_iff hβ).1 h
  refine ⟨μ, hprob, hμ, funext fun n ↦ ?_, hmonic⟩
  -- `q_n = (a₀ ⋯ a_{n-1})⁻¹ p_n`, and `h_n = L(p_n²) = (a₀ ⋯ a_{n-1})²`
  have hq := eq_C_mul_monicThreeTerm_of_X_mul_eq (c := fun k ↦ a (k - 1)) (n := n)
    (fun k _ ↦ (ha k).ne') (hq₀.trans C_1.symm) (fun _ ↦ h₀) fun k _ ↦ hrec k
  have hnorm : normSq μ (monic μ) n = (∏ k ∈ range n, a k) ^ 2 := by
    rw [normSq_def, pairing_eq_recurrenceFunctional h, hmonic,
      recurrenceFunctional_monicThreeTerm_mul_self, ← prod_pow]
    simp [sq]
  rw [orthonormal_def, hnorm, Real.sqrt_sq (prod_nonneg fun k _ ↦ (ha k).le), hq, hmonic,
    one_div]

end TauCeti.OrthogonalPolynomials
