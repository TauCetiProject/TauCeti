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

The second form of the recurrence (`X_mul_eq_recurrence`) of the monic system has `a_n = 1`,
`b_n = α_n` and `c_n = β_n`. That `monic μ` is the sequence of monic recurrence polynomials
`Polynomial.monicThreeTerm (alpha μ) (beta μ)`, with `β_n > 0` for `n ≥ 1`, is proved in
`TauCeti.Analysis.OrthogonalPolynomials.FiniteSupport` for every measure with finite moments, up to
the size of its support. For an arbitrary orthogonal system of such a measure, the monic
polynomials `p_n / k_n` are recurrence polynomials as well, up to the same degree. Telescoping
`β_n = h_n / h_{n-1}` gives `h_n = h_0 β_1 ⋯ β_n`.

The orthonormal polynomials `q_n = h_n^{-1/2} p_n` have the second-form coefficients `√β_{n+1}`,
`α_n` and `√β_n`, the entries of the symmetric Jacobi matrix of `μ`; their recurrence
(DLMF 18.2.11_7–18.2.11_8) is proved in `TauCeti.Analysis.OrthogonalPolynomials.FiniteSupport`.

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
* `IsOrthogonal.eq_C_leadingCoeff_mul_monicThreeTerm`: for any orthogonal system `p` with leading
  coefficients `k_n` and recurrence coefficients `a_n`, `b_n`, `c_n`, `p_n / k_n` is the
  recurrence polynomial with coefficients `α_k = b_k` and `β_k = a_{k-1} c_k`, for `n` at most
  the size of the support.
* `monic_one_eq_X_sub_C_alpha`: `p_1 = x - α_0`.
* `normSq_monic_eq_mul_prod`: `h_n = h_0 β_1 ⋯ β_n`.
* `recA_orthonormal`, `recB_orthonormal`, `recC_orthonormal`: the second-form coefficients of the
  orthonormal system are `√β_{n+1}`, `α_n` and `√β_n`.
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

/-- The squared norm of the orthonormal polynomial is `(h_n^{-1/2})² h_n`, for every measure. -/
private theorem normSq_orthonormal_eq (μ : Measure ℝ) (n : ℕ) :
    normSq μ (orthonormal μ) n =
      (√(normSq μ (monic μ) n))⁻¹ ^ 2 * normSq μ (monic μ) n := by
  rw [normSq_def, orthonormal_def, pairing_C_mul_left, pairing_C_mul_right, ← normSq_def]
  ring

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
  rw [recB_def, hX, normSq_orthonormal_eq, alpha_def]
  rcases (normSq_nonneg μ (monic μ) n).eq_or_lt with h | h
  · rw [← h, mul_zero, div_zero, div_zero]
  · exact mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero (Real.sqrt_pos.2 h).ne'))

/-- The coefficient `c_{n+1}` of the orthonormal system is `√β_{n+1}`, for every measure: when
`h_n = 0` or `h_{n+1} = 0`, both are `0`. -/
theorem recC_orthonormal (μ : Measure ℝ) (n : ℕ) :
    recC μ (orthonormal μ) (n + 1) = √(beta μ (n + 1)) := by
  rw [recC_succ, recA_orthonormal]
  by_cases h : beta μ (n + 1) = 0
  · rw [h, Real.sqrt_zero, zero_mul, zero_div]
  -- `β_{n+1} = h_{n+1} / h_n ≠ 0`, so both orthonormal polynomials have squared norm `1`
  rw [beta_succ, ← ne_eq, div_ne_zero_iff] at h
  have hN {m : ℕ} (hm : normSq μ (monic μ) m ≠ 0) : normSq μ (orthonormal μ) m = 1 := by
    rw [normSq_orthonormal_eq, inv_pow, Real.sq_sqrt (normSq_nonneg _ _ _), inv_mul_cancel₀ hm]
  rw [hN h.1, hN h.2, mul_one, div_one]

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
