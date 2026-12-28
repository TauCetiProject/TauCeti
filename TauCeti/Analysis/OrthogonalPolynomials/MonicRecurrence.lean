/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.OrthogonalPolynomials.Recurrence
public import TauCeti.MeasureTheory.Function.PolynomialMemLp
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence

/-!
# The monic and orthonormal forms of the three-term recurrence

For the monic orthogonal polynomials `p_n = monic μ n` of a measure `μ` on `ℝ`, with squared norms
`h_n = ⟨p_n, p_n⟩` and moments `h'_n = ∫ x p_n(x)² dμ(x)`, the recurrence coefficients are

  `α_n = h'_n / h_n`, `β_0 = 0` and `β_n = h_n / h_{n-1}` for `n ≥ 1`.

For an orthogonality measure, the second form of the recurrence (`X_mul_eq_recurrence`) of the
monic system has `a_n = 1`, `b_n = α_n` and `c_n = β_n`, so `monic μ` is the sequence of monic
recurrence polynomials `Polynomial.monicThreeTerm (alpha μ) (beta μ)`:

  `p_0 = 1`, `p_1 = x - α_0`, `p_{n+2} = (x - α_{n+1}) p_{n+1} - β_{n+1} p_n`,

with `β_n > 0` for `n ≥ 1` (DLMF 18.2.11_4–18.2.11_6), so that the algebra of three-term
recurrences over a commutative ring applies to the orthogonal polynomials of a measure. Telescoping
`β_n = h_n / h_{n-1}` gives `h_n = h_0 β_1 ⋯ β_n`. The orthonormal polynomials
`q_n = h_n^{-1/2} p_n` satisfy the symmetric recurrence
`x q_n = √β_{n+1} q_{n+1} + α_n q_n + √β_n q_{n-1}` (DLMF 18.2.11_7–18.2.11_8), whose
coefficients are the entries of the symmetric Jacobi matrix of `μ`.

These are proved for every measure with finite moments, up to the size `g` of its support, which may
be finite: for instance the spectral measure of a Hermitian matrix at a vector has finitely many
atoms. Then `β_n > 0` for `1 ≤ n < g`, while `α_n = 0` and `β_n = 0` are junk values for `n ≥ g`.
The monic recurrence holds for `n < g`, including the step to `p_g`, which vanishes on the support.
The orthonormal recurrence holds for `n + 1 < g`, and at every point of the support for every `n`.
An orthogonality measure has infinite support, so there the recurrences hold in every degree.

Finally, a real-linear map `Φ` from the polynomials to an inner product space that carries the
pairing of `μ` to the inner product carries the Gram–Schmidt recursion that defines `monic μ` to
the one of `InnerProductSpace.gramSchmidt` applied to `Φ 1, Φ x, Φ x², …`. For a measure all of
whose monomials lie in `L²(μ)`, the class of `monic μ n` in `L²(μ)` is therefore the `n`-th
Gram–Schmidt vector of the classes of the monomials, and the class of `orthonormal μ n` is the
`n`-th normalized Gram–Schmidt vector.

## Main definitions

* `TauCeti.OrthogonalPolynomials.alpha μ n`: `α_n = h'_n / h_n` for the monic system.
* `TauCeti.OrthogonalPolynomials.beta μ n`: `β_0 = 0` and `β_n = h_n / h_{n-1}` for `n ≥ 1`.

## Main results

* `recA_monic`, `recB_monic`, `recC_monic`: the second-form coefficients of the monic system are
  `1`, `α_n` and `β_n`.
* `IsOrthogonal.recB_eq_alpha`: `b_n = α_n` for every orthogonal system of a measure with finite
  moments.
* `beta_nonneg`: `β_n ≥ 0` for every measure.
* `beta_pos_of_lt_encard`: `β_{n+1} > 0` for `n + 1 < g`; `beta_pos`: the case of an orthogonality
  measure.
* `alpha_eq_zero_of_encard_le`, `beta_eq_zero_of_encard_le`: `α_n = 0` and `β_n = 0` for `n ≥ g`.
* `monic_one_eq_X_sub_C_alpha`, `monic_succ_of_lt_encard`, `monic_add_two`: the monic recurrence.
* `monic_eq_monicThreeTerm_of_le_encard`: `p_n` is the recurrence polynomial
  `monicThreeTerm (alpha μ) (beta μ) n` for `n ≤ g`; `monic_eq_monicThreeTerm`: the case of an
  orthogonality measure.
* `IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm`: for any orthogonal system `p` with leading
  coefficients `k_n` and recurrence coefficients `a_n`, `b_n`, `c_n`, `p_n / k_n` is the
  recurrence polynomial with coefficients `α_k = b_k` and `β_k = a_{k-1} c_k`, for `n` at most
  the size of the support.
* `normSq_monic_eq_mul_prod`: `h_n = h_0 β_1 ⋯ β_n`.
* `recA_orthonormal`, `recB_orthonormal`, `recC_orthonormal`: the second-form coefficients of the
  orthonormal system are `√β_{n+1}`, `α_n` and `√β_n`.
* `X_mul_orthonormal_of_lt_encard`, `eval_X_mul_orthonormal_of_mem_support`: the recurrence of the
  orthonormal polynomials for `n + 1 < g`, and at the points of the support; `X_mul_orthonormal`:
  the case of an orthogonality measure.
* `orthonormal_one`: `q_1 = (x - α_0) / √(h_0 β_1)`.
* `map_monic_eq_gramSchmidt`, `map_orthonormal_eq_gramSchmidtNormed`: an isometry `Φ` of the
  polynomials carries `monic μ n` and `orthonormal μ n` to `InnerProductSpace.gramSchmidt` and
  `InnerProductSpace.gramSchmidtNormed` of `Φ 1, Φ x, Φ x², …`.
* `inner_polynomialEvalLp`: the `L²` inner product of two polynomials is their pairing.
* `polynomialEvalLp_monic`, `polynomialEvalLp_orthonormal`: the classes of `monic μ n` and
  `orthonormal μ n` in `L²(μ)` are `InnerProductSpace.gramSchmidt` and
  `InnerProductSpace.gramSchmidtNormed` of the monomials.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 4.1, p. 18, and Theorem 4.2(b), p. 19.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorems 1.27 and 1.29, pp. 10–12.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.2.1, p. 22.
* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (2.4)–(2.5), pp. 480–482.
* *NIST Digital Library of Mathematical Functions*, §18.2(iv), 18.2.11_4–18.2.11_8.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-! ## The monic recurrence coefficients -/

/-- The recurrence coefficient `α_n = h'_n / h_n` of the monic orthogonal polynomials, where
`h_n = ⟨p_n, p_n⟩` and `h'_n = ∫ x p_n(x)² dμ(x)` for `p_n = monic μ n` (DLMF 18.2.11_4): the
coefficient `b_n` of the monic system. -/
noncomputable def alpha (μ : Measure ℝ) : ℕ → ℝ :=
  recB μ (monic μ)

/-- The recurrence coefficient `β_n = h_n / h_{n-1}` of the monic orthogonal polynomials for
`n ≥ 1`, where `h_n = ⟨p_n, p_n⟩` for `p_n = monic μ n`, and `β_0 = 0` (DLMF 18.2.11_4): the
coefficient `c_n` of the monic system, whose `a_{n-1}` factor is `1` (`recA_monic`). The
value `β_0` is never used by the recurrence. -/
noncomputable def beta (μ : Measure ℝ) : ℕ → ℝ :=
  recC μ (monic μ)

/-- The coefficient `a_n` of the monic system is `1`. -/
@[simp]
theorem recA_monic (μ : Measure ℝ) (n : ℕ) : recA (monic μ) n = 1 := by
  rw [recA_def, (monic_monic μ n).leadingCoeff, (monic_monic μ _).leadingCoeff, div_one]

/-- The coefficient `b_n` of the monic system is `α_n`. -/
@[simp]
theorem recB_monic (μ : Measure ℝ) (n : ℕ) : recB μ (monic μ) n = alpha μ n := (rfl)

/-- The coefficient `c_n` of the monic system is `β_n`. -/
@[simp]
theorem recC_monic (μ : Measure ℝ) (n : ℕ) : recC μ (monic μ) n = beta μ n := (rfl)

/-- `α_n` is the ratio `h'_n / h_n` for the monic system. -/
theorem alpha_def (μ : Measure ℝ) (n : ℕ) :
    alpha μ n = normSqX μ (monic μ) n / normSq μ (monic μ) n :=
  recB_def μ (monic μ) n

/-- **`b_n` does not depend on the standardization**: for a measure with finite moments, the
coefficient `b_n` of every orthogonal system is `α_n`. No condition on the size of the support is
needed. -/
theorem IsOrthogonal.recB_eq_alpha {p : ℕ → ℝ[X]} (hp : IsOrthogonal μ p)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (n : ℕ) : recB μ p n = alpha μ n := by
  rw [recB_def, alpha_def]
  rcases le_or_gt (n : ℕ∞) μ.support.encard with hn | hn
  · have hc : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
    rw [normSqX_eq_pairing, normSqX_eq_pairing, normSq_def, normSq_def,
      hp.eq_C_leadingCoeff_mul_monic hint hn, mul_left_comm]
    simp only [pairing_C_mul_left, pairing_C_mul_right]
    rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]
  · rw [hp.normSq_eq_zero_of_encard_support_le hn.le,
      (isOrthogonal_monic hint).normSq_eq_zero_of_encard_support_le hn.le, div_zero, div_zero]

/-- `β_n` is `0` for `n = 0` and `h_n / h_{n-1}` otherwise. -/
theorem beta_def (μ : Measure ℝ) (n : ℕ) :
    beta μ n = if n = 0 then 0 else normSq μ (monic μ) n / normSq μ (monic μ) (n - 1) := by
  rw [← recC_monic, recC_def, recA_monic, one_mul]

/-- `β_0 = 0`. -/
@[simp]
theorem beta_zero (μ : Measure ℝ) : beta μ 0 = 0 :=
  recC_zero μ (monic μ)

/-- `β_{n+1} = h_{n+1} / h_n`. -/
@[simp]
theorem beta_succ (μ : Measure ℝ) (n : ℕ) :
    beta μ (n + 1) = normSq μ (monic μ) (n + 1) / normSq μ (monic μ) n := by
  rw [← recC_monic, recC_succ, recA_monic, one_mul]

/-- `β_n ≥ 0`, for every measure. -/
theorem beta_nonneg (μ : Measure ℝ) (n : ℕ) : 0 ≤ beta μ n := by
  rw [beta_def]
  split_ifs
  exacts [le_rfl, div_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)]

section Coefficients

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- Past the size of the support, the recurrence coefficient `α_n = h'_n / h_n` is the junk
value `0`. -/
theorem alpha_eq_zero_of_encard_le {n : ℕ} (hn : μ.support.encard ≤ n) : alpha μ n = 0 := by
  rw [alpha_def, (normSq_monic_eq_zero_iff hint).2 hn, div_zero]

/-- From the size of the support on, the recurrence coefficient `β_n` is `0`. -/
theorem beta_eq_zero_of_encard_le {n : ℕ} (hn : μ.support.encard ≤ n) : beta μ n = 0 := by
  rw [beta_def, (normSq_monic_eq_zero_iff hint).2 hn, zero_div, ite_self]

/-- **Positivity of `β_{n+1}` below the size of the support.** For a measure with finite moments
whose support has more than `n + 1` points, `β_{n+1} = h_{n+1} / h_n > 0`. -/
theorem beta_pos_of_lt_encard {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    0 < beta μ (n + 1) := by
  rw [beta_succ]
  exact div_pos ((normSq_monic_pos_iff hint).2 hn)
    ((normSq_monic_pos_iff hint).2 ((Nat.cast_le.2 n.le_succ).trans_lt hn))

end Coefficients

/-- **Positivity of `β_n`** (DLMF 18.2.11_6). For an orthogonality measure, `β_{n+1} > 0`. -/
theorem beta_pos (hμ : IsOrthogonalityMeasure μ) (n : ℕ) : 0 < beta μ (n + 1) :=
  beta_pos_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])

/-! ## The monic recurrence -/

/-- For every measure, `p_1 = x - α_0`. -/
theorem monic_one_eq_X_sub_C_alpha (μ : Measure ℝ) : monic μ 1 = X - C (alpha μ 0) := by
  rw [monic_one, alpha_def, normSqX_def, normSq_def, pairing_def]
  simp

/-- **The monic form of the recurrence of an orthogonal system.** For an orthogonal system `p` of
a measure with finite moments whose support has at least `n` points, with leading coefficients
`k_n` and recurrence coefficients `a_n`, `b_n`, `c_n`, the monic polynomial `p_n / k_n` is the
recurrence polynomial with coefficients `α_k = b_k` and `β_k = a_{k-1} c_k`. -/
theorem IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm {p : ℕ → ℝ[X]}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hp : IsOrthogonal μ p) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    p n = C (p n).leadingCoeff *
      monicThreeTerm (recB μ p) (fun k ↦ recA p (k - 1) * recC μ p k) n := by
  have hk (m : ℕ) : (p m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero m)
  have ha (m : ℕ) : recA p m ≠ 0 := recA_ne_zero (hp.ne_zero m) (hp.ne_zero (m + 1))
  -- `a_m k_{m+1} = k_m`, since `a_m = k_m / k_{m+1}`
  have hak (m : ℕ) : C (recA p m) * C (p (m + 1)).leadingCoeff = C (p m).leadingCoeff := by
    rw [← C_mul, recA_def, div_mul_cancel₀ _ (hk _)]
  induction n using Nat.twoStepInduction with
  | zero => rw [monicThreeTerm_zero, mul_one, ← hp.eq_C_leadingCoeff_zero]
  | one =>
    have h : X * p 0 = C (recA p 0) * p 1 + C (recB μ p 0) * p 0 := by
      simpa using hp.X_mul_eq_of_lt_encard hint (n := 0) ((Nat.cast_lt.2 zero_lt_one).trans_le hn)
    rw [hp.eq_C_leadingCoeff_zero] at h
    refine mul_left_cancel₀ (C_ne_zero.2 (ha 0)) ?_
    rw [monicThreeTerm_one, ← mul_assoc, hak 0]
    linear_combination -h
  | more n ih₀ ih₁ =>
    have hlt : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard :=
      (Nat.cast_lt.2 (n + 1).lt_succ_self).trans_le hn
    have h : X * p (n + 1) = C (recA p (n + 1)) * p (n + 2) +
        C (recB μ p (n + 1)) * p (n + 1) + C (recC μ p (n + 1)) * p n :=
      hp.X_mul_eq_of_lt_encard hint hlt
    have ih₁ := ih₁ hlt.le
    have ih₀ := ih₀ ((Nat.cast_le.2 n.le_succ).trans hlt.le)
    refine mul_left_cancel₀ (C_ne_zero.2 (ha (n + 1))) ?_
    rw [monicThreeTerm_add_two, Nat.add_sub_cancel, C_mul]
    set Q := monicThreeTerm (recB μ p) (fun k ↦ recA p (k - 1) * recC μ p k)
    -- substitute `p_m = k_m Q_m` into the recurrence `x p_{n+1} = a_{n+1} p_{n+2} + ⋯` and use
    -- `a_{n+1} k_{n+2} = k_{n+1}` and `a_n k_{n+1} = k_n`
    linear_combination -h + (X - C (recB μ p (n + 1))) * ih₁ - C (recC μ p (n + 1)) * ih₀ +
      (-(X - C (recB μ p (n + 1))) * Q (n + 1) + C (recA p n) * C (recC μ p (n + 1)) * Q n) *
        hak (n + 1) + C (recC μ p (n + 1)) * Q n * hak n

section Monic

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- **The finite three-term recurrence** (Meurant–Strakoš, (2.4)). For a measure with finite
moments whose support has more than `n` points,
`monic μ (n + 1) = (X - α_n) monic μ n - β_n monic μ (n - 1)`; for `n = 0` the last term is `0`,
as `β_0 = 0`. The step to the polynomial `monic μ g` of the size `g` of a finite support, which
vanishes on the support, is included. This is the monic case of
`IsOrthogonal.X_mul_eq_of_lt_encard`. -/
theorem monic_succ_of_lt_encard {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    monic μ (n + 1) =
      (X - C (alpha μ n)) * monic μ n - C (beta μ n) * monic μ (n - 1) := by
  have h := (isOrthogonal_monic hint).X_mul_eq_of_lt_encard hint hn
  rw [recA_monic, recB_monic, recC_monic, C_1, one_mul] at h
  linear_combination -h

/-- **The monic orthogonal polynomials of a finite support are recurrence polynomials.** For a
measure with finite moments whose support has at least `n` points,
`monic μ n = monicThreeTerm (alpha μ) (beta μ) n`. This is the monic case of
`IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm`. -/
theorem monic_eq_monicThreeTerm_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    monic μ n = monicThreeTerm (alpha μ) (beta μ) n := by
  have h := (isOrthogonal_monic hint).eq_C_leadingCoeff_mul_monicThreeTerm hint hn
  rw [(monic_monic μ n).leadingCoeff, C_1, one_mul] at h
  simpa [funext (recB_monic μ)] using h

end Monic

/-- **The monic recurrence** (DLMF 18.2.11_5). For an orthogonality measure,
`p_{n+2} = (x - α_{n+1}) p_{n+1} - β_{n+1} p_n`. -/
theorem monic_add_two (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    monic μ (n + 2) = (X - C (alpha μ (n + 1))) * monic μ (n + 1) -
      C (beta μ (n + 1)) * monic μ n :=
  monic_succ_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])

/-- **The monic orthogonal polynomials are recurrence polynomials** (Chihara, Ch. I,
Theorem 4.1; Ismail, Theorem 2.2.1; Gautschi, Theorem 1.27; DLMF 18.2.11_4–18.2.11_5). For an
orthogonality measure, `monic μ = monicThreeTerm (alpha μ) (beta μ)`, and `β_n > 0` for `n ≥ 1`
by `beta_pos`. -/
theorem monic_eq_monicThreeTerm (hμ : IsOrthogonalityMeasure μ) :
    monic μ = monicThreeTerm (alpha μ) (beta μ) :=
  funext fun n ↦
    monic_eq_monicThreeTerm_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n)

/-- **The squared norms from the recurrence** (Chihara, Ch. I, Theorem 4.2(b)). For a
measure with finite moments, `h_n = h_0 β_1 ⋯ β_n`; from the size of a finite support on, both
sides are `0`. -/
theorem normSq_monic_eq_mul_prod (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (n : ℕ) :
    normSq μ (monic μ) n =
      normSq μ (monic μ) 0 * ∏ k ∈ Finset.range n, beta μ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, beta_succ,
      mul_div_cancel_of_imp' fun h ↦ normSq_monic_eq_zero_of_le hint h n.le_succ]

/-! ## The orthonormal recurrence -/

/-- The coefficient `a_n` of the orthonormal system is `√β_{n+1}`, for every measure. -/
@[simp]
theorem recA_orthonormal (μ : Measure ℝ) (n : ℕ) :
    recA (orthonormal μ) n = √(beta μ (n + 1)) := by
  rw [recA_def, leadingCoeff_orthonormal, leadingCoeff_orthonormal, inv_div_inv, beta_succ,
    Real.sqrt_div (normSq_nonneg _ _ _)]

/-- The coefficient `b_n` of the orthonormal system is `α_n`, for every measure: `b_n` does not
depend on the standardization. -/
@[simp]
theorem recB_orthonormal (μ : Measure ℝ) (n : ℕ) : recB μ (orthonormal μ) n = alpha μ n := by
  have hX : normSqX μ (orthonormal μ) n =
      (√(normSq μ (monic μ) n))⁻¹ ^ 2 * normSqX μ (monic μ) n := by
    rw [normSqX_def, normSqX_def, ← integral_const_mul]
    congr 1
    funext x
    rw [orthonormal_def, eval_mul, eval_C]
    ring
  rw [recB_def, hX, normSq_orthonormal, alpha_def, inv_pow, Real.sq_sqrt (normSq_nonneg _ _ _)]
  split_ifs with h
  · rw [h, div_zero, div_zero]
  · rw [div_one, inv_mul_eq_div]

/-- The coefficient `c_n` of the orthonormal system is `√β_n`, for every measure: for `n = 0`, or
when `h_{n-1} = 0` or `h_n = 0`, both are `0`. -/
@[simp]
theorem recC_orthonormal (μ : Measure ℝ) (n : ℕ) :
    recC μ (orthonormal μ) n = √(beta μ n) := by
  rcases n with _ | n
  · rw [recC_zero, beta_zero, Real.sqrt_zero]
  rw [recC_succ, recA_orthonormal]
  by_cases h : beta μ (n + 1) = 0
  · rw [h, Real.sqrt_zero, zero_mul, zero_div]
  -- `β_{n+1} = h_{n+1} / h_n ≠ 0`, so both orthonormal polynomials have squared norm `1`
  rw [beta_succ, ← ne_eq, div_ne_zero_iff] at h
  rw [normSq_orthonormal, normSq_orthonormal, ite_eq_right h.1, ite_eq_right h.2, mul_one, div_one]

section Orthonormal

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- For a measure with finite moments, the orthonormal polynomial of degree `1` is
`q_1 = (x - α_0) / √(h_0 β_1)`. If the support has at most one point, both sides are `0`. -/
theorem orthonormal_one :
    orthonormal μ 1 =
      C (√(normSq μ (monic μ) 0 * beta μ 1))⁻¹ * (X - C (alpha μ 0)) := by
  rcases le_or_gt μ.support.encard ((1 : ℕ) : ℕ∞) with h | h
  · -- `h_1 = 0`, so both sides vanish
    have h1 := (normSq_monic_eq_zero_iff hint).2 h
    rw [orthonormal_eq_zero_of_encard_le hint h, beta_succ, h1, zero_div, mul_zero,
      Real.sqrt_zero, inv_zero, C_0, zero_mul]
  · have h0 : 0 < normSq μ (monic μ) 0 :=
      (normSq_monic_pos_iff hint).2 ((Nat.cast_lt.2 zero_lt_one).trans h)
    rw [orthonormal_def, monic_one_eq_X_sub_C_alpha, beta_succ, mul_div_cancel₀ _ h0.ne']

/-- The coefficient of `q_{n-1}` in the orthonormal recurrence: below the size of the support,
`β_n √h_{n-1} / √h_n = √β_n`. -/
private theorem inv_sqrt_mul_beta_mul_sqrt {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    (√(normSq μ (monic μ) n))⁻¹ * (beta μ n * √(normSq μ (monic μ) (n - 1))) = √(beta μ n) := by
  rcases n with _ | i
  · simp
  have hpos : 0 < normSq μ (monic μ) i :=
    (normSq_monic_pos_iff hint).2 ((Nat.cast_le.2 i.le_succ).trans_lt hn)
  rw [beta_succ, Nat.add_sub_cancel]
  -- with `h_{i+1} = s²` and `h_i = t²`, this is `s⁻¹ (s²/t²) t = s/t`
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 ≤ s ∧ normSq μ (monic μ) (i + 1) = s ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (normSq_nonneg _ _ _)).symm⟩
  obtain ⟨t, ht0, ht⟩ : ∃ t, 0 < t ∧ normSq μ (monic μ) i = t ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hpos, (Real.sq_sqrt hpos.le).symm⟩
  rw [hs, ht, ← div_pow, Real.sqrt_sq hs0, Real.sqrt_sq ht0.le,
    Real.sqrt_sq (div_nonneg hs0 ht0.le)]
  rcases hs0.eq_or_lt with rfl | hs0
  · simp
  field_simp

/-- The orthonormal recurrence below the size of the support, with the top term left as
`monic μ (n + 1) / √h_n`, which also covers the step to the size of a finite support. -/
private theorem X_mul_orthonormal_eq {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    X * orthonormal μ n = C (√(normSq μ (monic μ) n))⁻¹ * monic μ (n + 1) +
      C (alpha μ n) * orthonormal μ n + C √(beta μ n) * orthonormal μ (n - 1) := by
  have hm := monic_succ_of_lt_encard hint hn
  have he := monic_eq_C_sqrt_mul_orthonormal hint
    (n := n - 1) ((Nat.cast_le.2 (n.sub_le 1)).trans_lt hn)
  rw [orthonormal_def μ n, ← inv_sqrt_mul_beta_mul_sqrt hint hn, C_mul, C_mul]
  linear_combination (-C (√(normSq μ (monic μ) n))⁻¹) * hm +
    C (√(normSq μ (monic μ) n))⁻¹ * C (beta μ n) * he

/-- **The finite orthonormal recurrence** (Meurant–Strakoš, (2.5)). For a measure with finite
moments whose support has more than `n + 1` points, the orthonormal polynomials satisfy
`x q_n = √β_{n+1} q_{n+1} + α_n q_n + √β_n q_{n-1}`; for `n = 0` the last term is `0`, as
`β_0 = 0`. -/
theorem X_mul_orthonormal_of_lt_encard {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    X * orthonormal μ n = C √(beta μ (n + 1)) * orthonormal μ (n + 1) +
      C (alpha μ n) * orthonormal μ n + C √(beta μ n) * orthonormal μ (n - 1) := by
  rw [X_mul_orthonormal_eq hint ((Nat.cast_le.2 n.le_succ).trans_lt hn),
    monic_eq_C_sqrt_mul_orthonormal hint hn, ← mul_assoc, ← C_mul, beta_succ,
    Real.sqrt_div (normSq_nonneg _ _ _), inv_mul_eq_div]

/-- **The orthonormal recurrence on the support.** For a measure with finite moments, the values
of the orthonormal polynomials at every point of the support satisfy
`x q_n(x) = √β_{n+1} q_{n+1}(x) + α_n q_n(x) + √β_n q_{n-1}(x)`, for every `n`. At `n + 1 = g`,
the size of a finite support, the polynomial identity fails, as `q_g = 0` while `monic μ g` is
not `0`, but `monic μ g` vanishes on the support; past `g` both sides are `0`. -/
theorem eval_X_mul_orthonormal_of_mem_support (n : ℕ) {x : ℝ} (hx : x ∈ μ.support) :
    (X * orthonormal μ n).eval x =
      (C √(beta μ (n + 1)) * orthonormal μ (n + 1) + C (alpha μ n) * orthonormal μ n +
        C √(beta μ n) * orthonormal μ (n - 1)).eval x := by
  rcases lt_or_ge ((n + 1 : ℕ) : ℕ∞) μ.support.encard with h | h
  · rw [X_mul_orthonormal_of_lt_encard hint h]
  rcases lt_or_ge (n : ℕ∞) μ.support.encard with h' | h'
  · -- `n + 1 = g`: `q_{n+1} = 0`, `β_{n+1} = 0` and `monic μ (n + 1)` vanishes on the support
    have hN : μ.support.encard = (n + 1 : ℕ) :=
      le_antisymm h (by exact_mod_cast Order.add_one_le_of_lt h')
    rw [X_mul_orthonormal_eq hint h', orthonormal_eq_zero_of_encard_le hint h,
      beta_eq_zero_of_encard_le hint h]
    simp [eval_monic_eq_zero_of_mem_support hint hN hx]
  · -- past `g`, `q_n`, `q_{n+1}`, `α_n` and `β_n` vanish
    rw [orthonormal_eq_zero_of_encard_le hint h', orthonormal_eq_zero_of_encard_le hint h,
      alpha_eq_zero_of_encard_le hint h', beta_eq_zero_of_encard_le hint h']
    simp

end Orthonormal

/-- **The orthonormal recurrence** (Gautschi, Theorem 1.29; DLMF 18.2.11_7–18.2.11_8). For an
orthogonality measure, the orthonormal polynomials `q_n` satisfy
`x q_0 = √β_1 q_1 + α_0 q_0` and `x q_{n+1} = √β_{n+2} q_{n+2} + α_{n+1} q_{n+1} + √β_{n+1} q_n`. -/
theorem X_mul_orthonormal (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    X * orthonormal μ 0 = C √(beta μ 1) * orthonormal μ 1 + C (alpha μ 0) * orthonormal μ 0 ∧
      X * orthonormal μ (n + 1) = C √(beta μ (n + 2)) * orthonormal μ (n + 2) +
        C (alpha μ (n + 1)) * orthonormal μ (n + 1) + C √(beta μ (n + 1)) * orthonormal μ n := by
  refine ⟨?_, X_mul_orthonormal_of_lt_encard hμ.integrable_pow (by simp [hμ.encard_support])⟩
  simpa using X_mul_orthonormal_of_lt_encard hμ.integrable_pow (n := 0)
    (by simp [hμ.encard_support])

/-! ## Comparison with Gram–Schmidt -/

section GramSchmidt

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] (Φ : ℝ[X] →ₗ[ℝ] E)
  (hΦ : ∀ p q : ℝ[X], inner 𝕜 (Φ p) (Φ q) = (pairing μ p q : 𝕜))
include hΦ

omit [IsScalarTower ℝ 𝕜 E] in
/-- For a real-linear map `Φ` from the polynomials to an inner product space that carries the
pairing of `μ` to the inner product, the squared norm of `Φ p` is the pairing `⟨p, p⟩`. -/
private theorem norm_sq_map_eq_pairing (p : ℝ[X]) : ‖Φ p‖ ^ 2 = pairing μ p p := by
  rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, hΦ]

/-- **Gram–Schmidt commutes with an isometry of the polynomials.** For a real-linear map `Φ`
from the polynomials to an inner product space over `𝕜` that carries the pairing of `μ` to the
inner product, `Φ (monic μ n)` is the `n`-th Gram–Schmidt vector of `Φ 1, Φ x, Φ x², …`: the
Gram–Schmidt recursion defining `monic μ` is carried to the one of
`InnerProductSpace.gramSchmidt`. -/
theorem map_monic_eq_gramSchmidt (n : ℕ) :
    Φ (monic μ n) = InnerProductSpace.gramSchmidt 𝕜 (fun k : ℕ => Φ (X ^ k)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := InnerProductSpace.gramSchmidt_def'' 𝕜 (fun k : ℕ => Φ (X ^ k)) n
    rw [eq_sub_of_add_eq h.symm, monic_def, map_sub, map_sum, Nat.Iio_eq_range, Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    -- the Gram–Schmidt coefficient is the real coefficient of `monic μ n`
    rw [map_smul, ← ih k k.isLt, ← RCLike.ofReal_pow, norm_sq_map_eq_pairing Φ hΦ, hΦ,
      pairing_comm, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_div]

/-- **Normalized Gram–Schmidt commutes with an isometry of the polynomials.** For a real-linear
map `Φ` from the polynomials to an inner product space over `𝕜` that carries the pairing of `μ`
to the inner product, `Φ (orthonormal μ n)` is the `n`-th normalized Gram–Schmidt vector of
`Φ 1, Φ x, Φ x², …`. -/
theorem map_orthonormal_eq_gramSchmidtNormed (n : ℕ) :
    Φ (orthonormal μ n) =
      InnerProductSpace.gramSchmidtNormed 𝕜 (fun k : ℕ => Φ (X ^ k)) n := by
  rw [InnerProductSpace.gramSchmidtNormed, ← map_monic_eq_gramSchmidt Φ hΦ, orthonormal_def,
    ← smul_eq_C_mul, map_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), normSq_def,
    ← norm_sq_map_eq_pairing Φ hΦ, Real.sqrt_sq (norm_nonneg _), RCLike.ofReal_inv]

end GramSchmidt

section L2

variable (hmom : ∀ k : ℕ, MemLp (fun x : ℝ => x ^ k) 2 μ)

/-- When every monomial lies in `L²(μ)`, the `L²` inner product of the classes of two polynomials
is their pairing. -/
theorem inner_polynomialEvalLp (p q : ℝ[X]) :
    inner ℝ (polynomialEvalLp ℝ hmom p) (polynomialEvalLp ℝ hmom q) = pairing μ p q := by
  rw [L2.inner_def, pairing_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polynomialEvalLp ℝ hmom p, coeFn_polynomialEvalLp ℝ hmom q] with x hp hq
  simp [hp, hq, mul_comm]

/-- When every monomial lies in `L²(μ)`, the class of `monic μ n` in `L²(μ)` is the `n`-th
Gram–Schmidt vector of the classes of the monomials `1, x, x², …`. -/
theorem polynomialEvalLp_monic (n : ℕ) :
    polynomialEvalLp ℝ hmom (monic μ n) =
      InnerProductSpace.gramSchmidt ℝ (fun k : ℕ => polynomialEvalLp ℝ hmom (X ^ k)) n :=
  map_monic_eq_gramSchmidt _ (inner_polynomialEvalLp hmom) n

/-- **The orthonormal polynomials as Gram–Schmidt vectors.** When every monomial lies in
`L²(μ)`, the class of `orthonormal μ n` in `L²(μ)` is the `n`-th normalized Gram–Schmidt vector
of the classes of the monomials `1, x, x², …`. -/
theorem polynomialEvalLp_orthonormal (n : ℕ) :
    polynomialEvalLp ℝ hmom (orthonormal μ n) =
      InnerProductSpace.gramSchmidtNormed ℝ (fun k : ℕ => polynomialEvalLp ℝ hmom (X ^ k)) n :=
  map_orthonormal_eq_gramSchmidtNormed _ (inner_polynomialEvalLp hmom) n

end L2

end TauCeti.OrthogonalPolynomials
