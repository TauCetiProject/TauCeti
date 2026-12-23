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
`β_n = h_n / h_{n-1}` gives `h_n = h_0 β_1 ⋯ β_n`.

The orthonormal polynomials `q_n = h_n^{-1/2} p_n` satisfy the symmetric recurrence
`x q_{n+1} = √β_{n+2} q_{n+2} + α_{n+1} q_{n+1} + √β_{n+1} q_n` (DLMF 18.2.11_7–18.2.11_8), whose
coefficients are the entries of the symmetric Jacobi matrix of `μ`.

Finally, for any measure all of whose monomials lie in `L²(μ)`, the Gram–Schmidt recursion that
defines `monic μ` is the one of `InnerProductSpace.gramSchmidt` applied to the classes of the
monomials in `L²(μ)`: the class of `monic μ n` is the `n`-th Gram–Schmidt vector, and the class
of `orthonormal μ n` is the `n`-th normalized Gram–Schmidt vector.

## Main definitions

* `TauCeti.OrthogonalPolynomials.alpha μ n`: `α_n = h'_n / h_n` for the monic system.
* `TauCeti.OrthogonalPolynomials.beta μ n`: `β_0 = 0` and `β_n = h_n / h_{n-1}` for `n ≥ 1`.

## Main results

* `recA_monic`, `recB_monic`, `recC_monic`: the second-form coefficients of the monic system are
  `1`, `α_n` and `β_n`.
* `beta_pos`: `β_{n+1} > 0` for an orthogonality measure.
* `monic_one_eq_X_sub_C_alpha`, `monic_add_two`: the monic recurrence.
* `monic_eq_monicThreeTerm`: `monic μ = monicThreeTerm (alpha μ) (beta μ)`.
* `IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm`: for any orthogonal system `p` with leading
  coefficients `k_n` and recurrence coefficients `a_n`, `b_n`, `c_n`, `p_n / k_n` is the
  recurrence polynomial with coefficients `α_k = b_k` and `β_k = a_{k-1} c_k`.
* `normSq_monic_eq_mul_prod`: `h_n = h_0 β_1 ⋯ β_n`.
* `recA_orthonormal`, `recB_orthonormal`, `recC_orthonormal`: the second-form coefficients of the
  orthonormal system are `√β_{n+1}`, `α_n` and `√β_n`.
* `X_mul_orthonormal`: the recurrence of the orthonormal polynomials, and `orthonormal_one`:
  `q_1 = (x - α_0) / √(h_0 β_1)`.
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

/-- **Positivity of `β_n`** (DLMF 18.2.11_6). For an orthogonality measure, `β_{n+1} > 0`. -/
theorem beta_pos (hμ : IsOrthogonalityMeasure μ) (n : ℕ) : 0 < beta μ (n + 1) := by
  rw [beta_succ]
  exact div_pos (hμ.normSq_pos (monic_ne_zero μ _)) (hμ.normSq_pos (monic_ne_zero μ _))

/-! ## The monic recurrence -/

/-- For an orthogonality measure, `p_1 = x - α_0`. -/
theorem monic_one_eq_X_sub_C_alpha (hμ : IsOrthogonalityMeasure μ) :
    monic μ 1 = X - C (alpha μ 0) := by
  have h := (X_mul_eq_recurrence hμ (isOrthogonal_monic hμ.integrable_pow) 0).1
  simp only [monic_zero, recA_monic, recB_monic, C_1, one_mul, mul_one] at h
  linear_combination -h

/-- **The monic recurrence** (DLMF 18.2.11_5). For an orthogonality measure,
`p_{n+2} = (x - α_{n+1}) p_{n+1} - β_{n+1} p_n`. -/
theorem monic_add_two (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    monic μ (n + 2) = (X - C (alpha μ (n + 1))) * monic μ (n + 1) -
      C (beta μ (n + 1)) * monic μ n := by
  have h := (X_mul_eq_recurrence hμ (isOrthogonal_monic hμ.integrable_pow) n).2
  simp only [recA_monic, recB_monic, recC_monic, C_1, one_mul] at h
  linear_combination -h

/-- **The monic orthogonal polynomials are recurrence polynomials** (Chihara, Ch. I,
Theorem 4.1; Ismail, Theorem 2.2.1; Gautschi, Theorem 1.27; DLMF 18.2.11_4–18.2.11_5). For an
orthogonality measure, `monic μ = monicThreeTerm (alpha μ) (beta μ)`, and `β_n > 0` for `n ≥ 1`
by `beta_pos`. -/
theorem monic_eq_monicThreeTerm (hμ : IsOrthogonalityMeasure μ) :
    monic μ = monicThreeTerm (alpha μ) (beta μ) := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => rw [monic_zero, monicThreeTerm_zero]
  | one => rw [monic_one_eq_X_sub_C_alpha hμ, monicThreeTerm_one]
  | more n ih₀ ih₁ => rw [monic_add_two hμ, ih₀, ih₁, monicThreeTerm_add_two]

/-- **The monic form of the recurrence of an orthogonal system.** For an orthogonal system `p` of
an orthogonality measure, with leading coefficients `k_n` and recurrence coefficients `a_n`,
`b_n`, `c_n`, the monic polynomial `p_n / k_n` is the recurrence polynomial with coefficients
`α_k = b_k` and `β_k = a_{k-1} c_k`. -/
theorem IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm {p : ℕ → ℝ[X]}
    (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) :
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
    have h := (X_mul_eq_recurrence hμ hp 0).1
    rw [hp.eq_C_leadingCoeff_zero] at h
    refine mul_left_cancel₀ (C_ne_zero.2 (ha 0)) ?_
    rw [monicThreeTerm_one, ← mul_assoc, hak 0]
    linear_combination -h
  | more n ih₀ ih₁ =>
    have h := (X_mul_eq_recurrence hμ hp n).2
    refine mul_left_cancel₀ (C_ne_zero.2 (ha (n + 1))) ?_
    rw [monicThreeTerm_add_two, Nat.add_sub_cancel, C_mul]
    set Q := monicThreeTerm (recB μ p) (fun k ↦ recA p (k - 1) * recC μ p k)
    -- substitute `p_m = k_m Q_m` into the recurrence `x p_{n+1} = a_{n+1} p_{n+2} + ⋯` and use
    -- `a_{n+1} k_{n+2} = k_{n+1}` and `a_n k_{n+1} = k_n`
    linear_combination -h + (X - C (recB μ p (n + 1))) * ih₁ - C (recC μ p (n + 1)) * ih₀ +
      (-(X - C (recB μ p (n + 1))) * Q (n + 1) + C (recA p n) * C (recC μ p (n + 1)) * Q n) *
        hak (n + 1) + C (recC μ p (n + 1)) * Q n * hak n

/-- **The squared norms from the recurrence** (Chihara, Ch. I, Theorem 4.2(b)). For an
orthogonality measure, `h_n = h_0 β_1 ⋯ β_n`. -/
theorem normSq_monic_eq_mul_prod (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    normSq μ (monic μ) n =
      normSq μ (monic μ) 0 * ∏ k ∈ Finset.range n, beta μ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, beta_succ,
      mul_div_cancel₀ _ (hμ.normSq_pos (monic_ne_zero μ n)).ne']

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
  set c := (√(normSq μ (monic μ) n))⁻¹
  have hX : normSqX μ (orthonormal μ) n = c ^ 2 * normSqX μ (monic μ) n := by
    rw [normSqX_def, normSqX_def, ← integral_const_mul]
    congr 1
    funext x
    rw [orthonormal_def, eval_mul, eval_C]
    ring
  have hN : normSq μ (orthonormal μ) n = c ^ 2 * normSq μ (monic μ) n := by
    rw [normSq_def, orthonormal_def, pairing_C_mul_left, pairing_C_mul_right, ← normSq_def]
    ring
  rw [recB_def, hX, hN, alpha_def]
  rcases (normSq_nonneg μ (monic μ) n).eq_or_lt with h | h
  · rw [← h, mul_zero, div_zero, div_zero]
  · exact mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero (Real.sqrt_pos.2 h).ne'))

/-- For an orthogonality measure, the coefficient `c_{n+1}` of the orthonormal system is
`√β_{n+1}`. -/
theorem recC_orthonormal (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    recC μ (orthonormal μ) (n + 1) = √(beta μ (n + 1)) := by
  rw [recC_succ, (orthonormal_spec hμ).2.1, (orthonormal_spec hμ).2.1, mul_one, div_one,
    recA_orthonormal]

/-- **The orthonormal recurrence** (Gautschi, Theorem 1.29; DLMF 18.2.11_7–18.2.11_8). For an
orthogonality measure, the orthonormal polynomials `q_n` satisfy
`x q_0 = √β_1 q_1 + α_0 q_0` and `x q_{n+1} = √β_{n+2} q_{n+2} + α_{n+1} q_{n+1} + √β_{n+1} q_n`. -/
theorem X_mul_orthonormal (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    X * orthonormal μ 0 = C √(beta μ 1) * orthonormal μ 1 + C (alpha μ 0) * orthonormal μ 0 ∧
      X * orthonormal μ (n + 1) = C √(beta μ (n + 2)) * orthonormal μ (n + 2) +
        C (alpha μ (n + 1)) * orthonormal μ (n + 1) + C √(beta μ (n + 1)) * orthonormal μ n := by
  simpa only [recA_orthonormal, recB_orthonormal, recC_orthonormal hμ] using
    X_mul_eq_recurrence hμ (orthonormal_spec hμ).1 n

/-- For an orthogonality measure, the orthonormal polynomial of degree `1` is
`q_1 = (x - α_0) / √(h_0 β_1)`. -/
theorem orthonormal_one (hμ : IsOrthogonalityMeasure μ) :
    orthonormal μ 1 =
      C (√(normSq μ (monic μ) 0 * beta μ 1))⁻¹ * (X - C (alpha μ 0)) := by
  rw [orthonormal_def, monic_one_eq_X_sub_C_alpha hμ, beta_succ,
    mul_div_cancel₀ _ (hμ.normSq_pos (monic_ne_zero μ 0)).ne']

/-! ## Comparison with Gram–Schmidt in `L²(μ)` -/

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
      InnerProductSpace.gramSchmidt ℝ (fun k : ℕ => polynomialEvalLp ℝ hmom (X ^ k)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := InnerProductSpace.gramSchmidt_def'' ℝ
      (fun k : ℕ => polynomialEvalLp ℝ hmom (X ^ k)) n
    rw [eq_sub_of_add_eq h.symm, monic_def, map_sub, map_sum, Nat.Iio_eq_range, Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp [← inner_polynomialEvalLp hmom, ih k k.isLt, real_inner_comm]

/-- **The orthonormal polynomials as Gram–Schmidt vectors.** When every monomial lies in
`L²(μ)`, the class of `orthonormal μ n` in `L²(μ)` is the `n`-th normalized Gram–Schmidt vector
of the classes of the monomials `1, x, x², …`. -/
theorem polynomialEvalLp_orthonormal (n : ℕ) :
    polynomialEvalLp ℝ hmom (orthonormal μ n) =
      InnerProductSpace.gramSchmidtNormed ℝ (fun k : ℕ => polynomialEvalLp ℝ hmom (X ^ k)) n := by
  rw [InnerProductSpace.gramSchmidtNormed, ← polynomialEvalLp_monic, orthonormal_def]
  simp [← smul_eq_C_mul, norm_eq_sqrt_real_inner, inner_polynomialEvalLp, normSq_def,
    -inner_self_eq_norm_sq_to_K]

end L2

end TauCeti.OrthogonalPolynomials
