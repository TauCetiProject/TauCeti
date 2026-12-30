/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.Analysis.OrthogonalPolynomials.KernelPolynomial
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Gauss quadrature and the Christoffel numbers

For a measure `μ` with finite moments and monic orthogonal polynomials `p_n = monic μ n`, whose
support has at least `n` points, let `x_1 < ⋯ < x_n` be the zeros of `p_n` (`zeros μ n`). The
*Christoffel numbers* are `w_i = ∫ p_n(x) / ((x − x_i) p′_n(x_i)) dμ(x)`, the integrand being the
polynomial `p_n /ₘ (X − x_i)` divided by `p′_n(x_i)` (DLMF 18.2.37). The `n`-point Gauss quadrature
rule `∫ q dμ ≈ Σ_i w_i q(x_i)` has positive weights and is exact for every polynomial `q` of degree
at most `2n − 1`, and the weights are the values at the nodes of the Christoffel function
`x ↦ 1 / K_{n−1}(x, x)`, the reciprocal of the diagonal of the kernel.

Orthogonality measures, whose support is infinite, satisfy the hypothesis for every `n`. Measures
with finite support, such as the spectral measure of a Hermitian matrix at a vector, satisfy it for
`n` up to the number of points of the support. For `n` equal to that number the rule recovers the
measure: the nodes are the points of the support and the weights their masses.

## Main definitions

* `TauCeti.OrthogonalPolynomials.christoffelNumber μ n i`: the Christoffel number `w_i`.
* `TauCeti.OrthogonalPolynomials.gaussMeasure μ n`: the `n`-point Gauss measure, which is
  `Σ_i w_i δ_{x_i}` when `μ` has finite moments and at least `n` points in its support (in general
  the weights are truncated at `0`).

## Main results

For a measure with finite moments whose support has at least `n` points:

* `christoffelNumber_pos_of_le_encard`, `integral_eq_sum_christoffelNumber_of_le_encard`: `w_i > 0`,
  and `∫ q dμ = Σ_i w_i q(x_i)` for `deg q < 2n`.
* `integral_eval_ofReal_eq_sum_christoffelNumber_of_le_encard`: the same exactness for polynomials
  with real or complex coefficients.
* `integral_eval_nonneg_of_forall_eval_zeros_nonneg`: a polynomial of degree less than `2n` that is
  nonnegative at the zeros of `p_n` has a nonnegative integral.
* `integral_sub_sum_christoffelNumber_of_le_encard`: the exact error for `deg q ≤ 2n`. If the
  support has more than `n` points, the rule underestimates the integral of `p_n²`
  (`sum_christoffelNumber_mul_eval_monic_sq_lt_integral_of_lt_encard`).
* `integral_inv_sub_sub_sum_christoffelNumber_div_of_le_encard`: if the real or complex number `c`
  is neither an atom of `μ` nor a zero of `p_n`, and `(x − c)⁻¹` is integrable, the exact error for
  `x ↦ (x − c)⁻¹` is `∫ (x − c)⁻¹ (p_n(x) / p_n(c))² dμ`.
* `christoffelNumber_eq_of_le_encard`: if the support has at least `n + 1` points,
  `w_i = 1 / K_n(x_i, x_i)` for the zeros `x_i` of `p_{n+1}`, the weights `w_i` of the
  `(n + 1)`-point rule and the monic Christoffel–Darboux kernel `K_n`.
* `sum_christoffelNumber_of_le_encard`: `Σ_i w_i = μ(ℝ)` for `n ≥ 1`.
* `integral_gaussMeasure_of_le_encard`, `integral_eval_gaussMeasure_of_le_encard`: integrals against
  the Gauss measure are the quadrature sums, and agree with `∫ q dμ` for `deg q < 2n`.
* `gaussMeasure_apply_singleton_of_le_encard`: the `n`-point Gauss measure of `{x_i}` is `w_i`.
* `gaussMeasure_eq_self_of_encard_eq`, `christoffelNumber_eq_measureReal_singleton_of_encard_eq`: if
  the support has exactly `n` points, the `n`-point Gauss measure is `μ`, and `w_i = μ{x_i}`.

For an orthogonality measure and every `n`:

* `gauss_quadrature`: `w_i > 0`, and `∫ q dμ = Σ_i w_i q(x_i)` for `deg q < 2n`.
* `IsOrthogonalityMeasure.integral_eq_sum_filter_christoffelNumber`: Gauss quadrature of a
  polynomial of degree less than `2n` whose values at the nodes are the indicator of a set of
  indices.
* `IsOrthogonalityMeasure.integral_sub_sum_christoffelNumber`, `christoffelNumber_eq`,
  `sum_christoffelNumber`, `IsOrthogonalityMeasure.integral_gaussMeasure`,
  `IsOrthogonalityMeasure.integral_eval_gaussMeasure`: the statements above.
* `IsOrthogonalityMeasure.ae_gaussMeasure_mem_Ioo`: if `μ` is concentrated on `[a, b]`, its Gauss
  measures are concentrated on `(a, b)`.

## Implementation notes

The weight `w_i` is the integral of the Lagrange basis polynomial of the zeros of `p_n` at `x_i`, so
exactness and positivity are those of interpolatory quadrature for a linear functional
(`Lagrange.apply_eq_sum_apply_basis_mul_eval`, `Lagrange.apply_basis_pos`), applied to the Riesz
functional of the moments: it annihilates the products of `p_n` with the polynomials of degree less
than `n`, and is positive on the squares of the nonzero polynomials of degree less than `n`, as the
support has at least `n` points. The kernel formula, for the zeros `x_i` of `p_{n+1}`, applies
exactness to `ℓ_i K_n(·, x_i)` with `ℓ_i = p_{n+1} /ₘ (X − x_i)`, which vanishes at the other zeros;
its integral is `ℓ_i(x_i)` by the reproducing property.

The argument for exactness and positivity follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/OrthogonalPolynomials/QuadratureAndKernels.lean`
(`integral_eq_sum_gaussWeight_of_natDegree_lt`, `gaussWeight_eq_integral_sq`), where the weights are
defined through `Lagrange.basis`. The kernel formula is `gaussWeight_inv_eq_kernel` there.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.3.2, p. 250, and Theorem 5.6.4, p. 261.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 6.1, p. 32.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorems 2.4.1–2.4.2, p. 28.
* *NIST Digital Library of Mathematical Functions*, 18.2.37.
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-- The Christoffel numbers `w_i = ∫ p_n(x) / ((x − x_i) p′_n(x_i)) dμ(x)` of the `n`-point Gauss
quadrature rule, for the monic orthogonal polynomial `p_n = monic μ n` and its zeros
`x_i = zeros μ n i` (DLMF 18.2.37). -/
noncomputable def christoffelNumber (μ : Measure ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  (∫ x, ((monic μ n /ₘ (X - C (zeros μ n i))).eval x) ∂μ) /
    (derivative (monic μ n)).eval (zeros μ n i)

theorem christoffelNumber_def (μ : Measure ℝ) (n : ℕ) (i : Fin n) :
    christoffelNumber μ n i = (∫ x, ((monic μ n /ₘ (X - C (zeros μ n i))).eval x) ∂μ) /
      (derivative (monic μ n)).eval (zeros μ n i) :=
  (rfl)

section FiniteMoments

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-- The Christoffel number `w_i` is the integral of the Lagrange basis polynomial of the zeros of
`p_n` at `x_i`, written with the Riesz functional of the moments. -/
private theorem christoffelNumber_eq_rieszFunctional_basis {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    christoffelNumber μ n i =
      rieszFunctional (ProbabilityTheory.moment id · μ) (Lagrange.basis univ (zeros μ n) i) := by
  have hP : Lagrange.nodal univ (zeros μ n) = monic μ n :=
    (monic_eq_prod_zeros_of_le_encard hint hn).symm
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ i),
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i), hP,
    ← divByMonic_eq_div _ (monic_X_sub_C _), ← smul_eq_C_mul, map_smul, smul_eq_mul,
    ← integral_eval_eq_rieszFunctional_moment hint, christoffelNumber_def, div_eq_inv_mul]

/-- The Riesz functional of the moments annihilates the products of the node polynomial of the
zeros of `p_n` with the polynomials of degree less than `n`. -/
private theorem rieszFunctional_nodal_zeros_mul_eq_zero {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {r : ℝ[X]} (hr : r.natDegree < n) :
    rieszFunctional (ProbabilityTheory.moment id · μ)
      (Lagrange.nodal univ (zeros μ n) * r) = 0 := by
  rw [Lagrange.nodal, ← monic_eq_prod_zeros_of_le_encard hint hn,
    ← pairing_eq_rieszFunctional_moment hint, pairing_monic_eq_zero hint hr]

/-- **Exactness of Gauss quadrature.** If `μ` has finite moments and its support has at least `n`
points, then `∫ q dμ = Σ_i w_i q(x_i)` for every polynomial `q` of degree less than `2n`. -/
theorem integral_eq_sum_christoffelNumber_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) := by
  simp_rw [integral_eval_eq_rieszFunctional_moment hint,
    christoffelNumber_eq_rieszFunctional_basis hint hn]
  exact Lagrange.apply_eq_sum_apply_basis_mul_eval _ (zeros_injective_of_le_encard hint hn).injOn
    (k := n) (fun _ hr => rieszFunctional_nodal_zeros_mul_eq_zero hint hn hr)
    (by rw [card_univ, Fintype.card_fin]; omega)

/-- **Exactness of Gauss quadrature for real or complex coefficients.** If `μ` has finite moments
and its support has at least `n` points, then `∫ q dμ = Σ_i w_i q(x_i)` for every polynomial `q` of
degree less than `2n` with coefficients in `ℝ` or `ℂ`. -/
theorem integral_eval_ofReal_eq_sum_christoffelNumber_of_le_encard {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {q : 𝕜[X]} (hq : q.natDegree < 2 * n) :
    ∫ x : ℝ, q.eval (x : 𝕜) ∂μ = ∑ i, (christoffelNumber μ n i : 𝕜) * q.eval (zeros μ n i : 𝕜) := by
  have hpow (k : ℕ) (hk : k < 2 * n) : ∫ x : ℝ, (x : 𝕜) ^ k ∂μ =
      ∑ i, (christoffelNumber μ n i : 𝕜) * (zeros μ n i : 𝕜) ^ k := by
    have h := integral_eq_sum_christoffelNumber_of_le_encard hint hn (q := X ^ k) (by simpa)
    simp only [eval_pow, eval_X] at h
    exact_mod_cast (integral_ofReal (𝕜 := 𝕜) (f := fun x : ℝ ↦ x ^ k)).trans (congrArg _ h)
  rw [TauCeti.integral_eval_eq_sum_range fun k _ ↦ mod_cast (hint k).ofReal]
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hpow k ((Nat.lt_succ_iff.1 (mem_range.1 hk)).trans_lt hq), mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- **The error in degree `2n`.** If `μ` has finite moments and its support has at least `n`
points, the Gauss quadrature error of a polynomial of degree at most `2n` is its coefficient of
`X^(2n)` times the squared norm of `monic μ n`. This norm is `0` if the support has exactly `n`
points. -/
theorem integral_sub_sum_christoffelNumber_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {q : ℝ[X]} (hq : q.natDegree ≤ 2 * n) :
    (∫ x, q.eval x ∂μ) - ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) =
      q.coeff (2 * n) * normSq μ (monic μ) n := by
  by_cases hn0 : n = 0
  · subst n
    rw [eq_C_of_natDegree_le_zero (by simpa using hq : q.natDegree ≤ 0)]
    simp [normSq_monic_zero, mul_comm]
  -- Cancel the top coefficient without changing the values at the nodes.
  have hd : (monic μ n ^ 2).natDegree = 2 * n := by
    rw [natDegree_pow, natDegree_monic, Nat.mul_comm]
  have hdeg : (q - C (q.coeff (2 * n)) * monic μ n ^ 2).natDegree < 2 * n := by
    refine lt_of_le_of_lt (natDegree_le_pred ((natDegree_sub_le _ _).trans
      (max_le hq ((natDegree_C_mul_le _ _).trans hd.le))) ?_) (by omega)
    have hc := ((monic_monic μ n).pow 2).coeff_natDegree
    rw [hd] at hc
    simp [hc]
  have h := integral_eq_sum_christoffelNumber_of_le_encard hint hn hdeg
  simp only [sq, eval_sub, eval_mul, eval_C, eval_monic_zeros_of_le_encard hint hn, mul_zero,
    sub_zero] at h
  have hI : Integrable (fun x => q.eval x) μ :=
    TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hint q
  rw [integral_sub hI ((integrable_eval_mul_eval hint _ _).const_mul _),
    integral_const_mul, ← pairing_def, ← normSq_def] at h
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp h)

/-- **Positivity of the Christoffel numbers.** If `μ` has finite moments and its support has at
least `n` points, the Christoffel numbers of the `n`-point rule are positive. -/
theorem christoffelNumber_pos_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (i : Fin n) : 0 < christoffelNumber μ n i := by
  rw [christoffelNumber_eq_rieszFunctional_basis hint hn]
  refine Lagrange.apply_basis_pos _ (zeros_injective_of_le_encard hint hn).injOn (k := n)
    (fun _ hr => rieszFunctional_nodal_zeros_mul_eq_zero hint hn hr) (by simp)
    (fun r hr0 hr => ?_) (mem_univ i)
  rw [card_univ, Fintype.card_fin] at hr
  rw [← pairing_eq_rieszFunctional_moment hint]
  exact pairing_self_pos_of_natDegree_lt hint hr0 ((Nat.cast_lt.2 hr).trans_le hn)

/-- If `μ` has finite moments and its support has at least `n` points, a polynomial of degree less
than `2n` that is nonnegative at the zeros of `monic μ n` has a nonnegative integral. -/
theorem integral_eval_nonneg_of_forall_eval_zeros_nonneg {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {q : ℝ[X]} (hq : q.natDegree < 2 * n)
    (h : ∀ i, 0 ≤ q.eval (zeros μ n i)) : 0 ≤ ∫ x, q.eval x ∂μ := by
  rw [integral_eq_sum_christoffelNumber_of_le_encard hint hn hq]
  exact sum_nonneg fun i _ ↦ mul_nonneg (christoffelNumber_pos_of_le_encard hint hn i).le (h i)

/-- **Gauss quadrature is inexact in degree `2n`.** If `μ` has finite moments and its support has
more than `n` points, the `n`-point rule strictly underestimates the integral of the squared monic
polynomial of degree `n`. -/
theorem sum_christoffelNumber_mul_eval_monic_sq_lt_integral_of_lt_encard {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) :
    ∑ i, christoffelNumber μ n i * (monic μ n).eval (zeros μ n i) ^ 2 <
      ∫ x, (monic μ n).eval x ^ 2 ∂μ := by
  have h := integral_sub_sum_christoffelNumber_of_le_encard hint hn.le (q := monic μ n ^ 2)
    (by simp [natDegree_pow, Nat.mul_comm])
  have hc := coeff_pow_mul_natDegree (monic μ n) 2
  rw [natDegree_monic, (monic_monic μ n).leadingCoeff, one_pow] at hc
  simp only [eval_pow, hc, one_mul] at h
  rw [← sub_pos, h]
  exact (normSq_monic_pos_iff hint).2 hn

/-- **The Gauss quadrature error for `x ↦ (x − c)⁻¹`.** Let `μ` have finite moments and at least `n`
points in its support, and let `c` be a real or complex number that is neither an atom of `μ` nor a
zero of `p_n = monic μ n`. If `(x − c)⁻¹` is integrable, the error of the `n`-point rule for it is
`∫ (x − c)⁻¹ (p_n(x) / p_n(c))² dμ`. For `n = 0` the rule is `0`. -/
theorem integral_inv_sub_sub_sum_christoffelNumber_div_of_le_encard {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {c : 𝕜} (hμc : μ {x : ℝ | (x : 𝕜) = c} = 0)
    (hi : Integrable (fun x : ℝ ↦ ((x : 𝕜) - c)⁻¹) μ) (hc : aeval c (monic μ n) ≠ 0) :
    (∫ x : ℝ, ((x : 𝕜) - c)⁻¹ ∂μ) -
        ∑ i, (christoffelNumber μ n i : 𝕜) / ((zeros μ n i : 𝕜) - c) =
      ∫ x : ℝ, ((x : 𝕜) - c)⁻¹ * ((((monic μ n).eval x : ℝ) : 𝕜) / aeval c (monic μ n)) ^ 2 ∂μ := by
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp
  -- `P = p_n / p_n(c)` has `P² = 1 + (X − c) s` with `deg s < 2n`, and `s(x_i) = −(x_i − c)⁻¹`.
  set P : 𝕜[X] := C (aeval c (monic μ n))⁻¹ * (monic μ n).map (algebraMap ℝ 𝕜) with hP
  have hPe (x : ℝ) : P.eval (x : 𝕜) = (((monic μ n).eval x : ℝ) : 𝕜) / aeval c (monic μ n) := by
    rw [hP, eval_C_mul, inv_mul_eq_div, ← RCLike.algebraMap_eq_ofReal, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, RCLike.algebraMap_eq_ofReal]
  have hPc : P.eval c = 1 := by
    rw [hP, eval_C_mul, eval_map_algebraMap, inv_mul_cancel₀ hc]
  have hPdeg : P.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (natDegree_monic μ n).le)
  obtain ⟨s, hs⟩ : X - C c ∣ P ^ 2 - 1 := dvd_iff_isRoot.2 (by simp [hPc])
  have hse (x : 𝕜) : P.eval x ^ 2 - 1 = (x - c) * s.eval x := by
    simpa using congrArg (eval x) hs
  have hsdeg : s.natDegree < 2 * n := by
    have h1 : (P ^ 2 - 1).natDegree ≤ 2 * n :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le_of_le 2 hPdeg) (by simp))
    rcases eq_or_ne s 0 with rfl | hs0
    · simpa using hn0
    · rw [hs, (monic_X_sub_C c).natDegree_mul' hs0, natDegree_X_sub_C] at h1
      omega
  have hsI : Integrable (fun x : ℝ ↦ s.eval (x : 𝕜)) μ :=
    TauCeti.integrable_eval_of_forall_integrable_pow (fun k ↦ mod_cast (hint k).ofReal) s
  have hval {x : ℝ} (hx : (x : 𝕜) ≠ c) :
      ((x : 𝕜) - c)⁻¹ * P.eval (x : 𝕜) ^ 2 = ((x : 𝕜) - c)⁻¹ + s.eval (x : 𝕜) := by
    rw [← sub_eq_iff_eq_add', ← mul_sub_one, hse, inv_mul_cancel_left₀ (sub_ne_zero.2 hx)]
  have hae : (fun x : ℝ ↦ ((x : 𝕜) - c)⁻¹ * P.eval (x : 𝕜) ^ 2) =ᵐ[μ]
      fun x : ℝ ↦ ((x : 𝕜) - c)⁻¹ + s.eval (x : 𝕜) := by
    filter_upwards [compl_mem_ae_iff.2 hμc] with x hx using hval hx
  simp_rw [← hPe]
  rw [integral_congr_ae hae, integral_add hi hsI,
    integral_eval_ofReal_eq_sum_christoffelNumber_of_le_encard hint hn hsdeg, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have h0 := eval_monic_zeros_of_le_encard hint hn i
  have h := hval (x := zeros μ n i) fun h ↦ hc <|
    (aeval_monic_eq_zero_iff_of_le_encard hint hn).2 ⟨i, h⟩
  rw [hPe, h0, RCLike.ofReal_zero, zero_div, zero_pow two_ne_zero, mul_zero] at h
  rw [eq_neg_of_add_eq_zero_right h.symm, mul_neg, div_eq_mul_inv]

/-- **The Christoffel numbers are the values of the Christoffel function at the nodes**, that is the
reciprocals of the diagonal kernel. If `μ` has finite moments and its support has at least `n + 1`
points, then `w_i = 1 / K_n(x_i, x_i)` for the zeros `x_i` of `p_{n+1}` and the monic kernel
`K_n`. -/
theorem christoffelNumber_eq_of_le_encard {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard)
    (i : Fin (n + 1)) :
    christoffelNumber μ (n + 1) i = (cdKernel μ (monic μ) n (zeros μ (n + 1) i)
      (zeros μ (n + 1) i))⁻¹ := by
  -- Pair `ℓ = p_{n+1} /ₘ (X − x_i)` with `K_n(·, x_i)`: the reproducing property gives `ℓ(x_i)`,
  -- and the quadrature rule gives `w_i ℓ(x_i) K_n(x_i, x_i)`, as `ℓ` vanishes at the other zeros.
  have hℓ := eval_monic_divByMonic_zeros_ne_zero_of_le_encard hint hn i
  set y := zeros μ (n + 1) i
  set ℓ := monic μ (n + 1) /ₘ (X - C y)
  have hℓdeg : ℓ.natDegree = n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_monic, natDegree_X_sub_C,
      Nat.add_sub_cancel]
  have hKdeg := natDegree_kernelPolynomial_le (n := n) μ (fun ℓ _ ↦ (natDegree_monic μ ℓ).le) y
  have h := pairing_kernelPolynomial_of_natDegree_le_of_lt_encard hint (isOrthogonal_monic hint)
    hℓdeg.le (by rw [hℓdeg]; exact (Nat.cast_lt.2 n.lt_succ_self).trans_le hn) y
  simp only [pairing_def, ← eval_mul] at h
  rw [integral_eq_sum_christoffelNumber_of_le_encard hint hn
      (natDegree_mul_le.trans_lt (by omega)), sum_eq_single i (fun j _ hji => by
    rw [eval_mul, eval_monic_divByMonic_zeros_of_ne_of_le_encard hint hn hji, zero_mul, mul_zero])
    (by simp), eval_mul, eval_kernelPolynomial, mul_left_comm] at h
  exact eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hℓ (h.trans (mul_one _).symm))

/-- If `μ` has finite moments and its support has at least `n` points, the squared length of the
vector of orthonormal polynomial values at a Gauss node is the reciprocal of its Christoffel
number. -/
theorem sum_sq_eval_orthonormal_zeros_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (i : Fin n) :
    ∑ j : Fin n, (eval (zeros μ n i) (orthonormal μ j)) ^ 2 =
      (christoffelNumber μ n i)⁻¹ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [christoffelNumber_eq_of_le_encard hint hn, inv_inv, cdKernel_monic_eq_sum_orthonormal,
      ← Fin.sum_univ_eq_sum_range]
    simp only [sq]

/-- If `μ` has finite moments and its support has at least `n ≥ 1` points, the Christoffel numbers
sum to the total mass: `Σ_i w_i = μ(ℝ)`. -/
theorem sum_christoffelNumber_of_le_encard {n : ℕ} (hn0 : 0 < n)
    (hn : (n : ℕ∞) ≤ μ.support.encard) : ∑ i, christoffelNumber μ n i = μ.real Set.univ := by
  have := integral_eq_sum_christoffelNumber_of_le_encard hint hn (q := 1) (by simp; omega)
  simpa using this.symm

end FiniteMoments

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- **Exactness of Gauss quadrature** (DLMF 18.2.37): `∫ q dμ = Σ_i w_i q(x_i)` for every
polynomial `q` of degree less than `2n`. -/
theorem integral_eq_sum_christoffelNumber {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) :=
  integral_eq_sum_christoffelNumber_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) hq

/-- Gauss quadrature of a polynomial `q` of degree less than `2n` whose values at the zeros of
`monic μ n` are `1` on the indices in `S` and `0` elsewhere: `∫ q dμ = Σ_{i ∈ S} w_i`. -/
theorem integral_eq_sum_filter_christoffelNumber
    {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < 2 * n)
    (S : Fin n → Prop) [DecidablePred S]
    (hv : ∀ i, q.eval (zeros μ n i) = if S i then 1 else 0) :
    ∫ x, q.eval x ∂μ = ∑ i ∈ univ.filter S, christoffelNumber μ n i := by
  rw [hμ.integral_eq_sum_christoffelNumber hq, sum_filter]
  exact sum_congr rfl fun i _ => by rw [hv, mul_ite, mul_one, mul_zero]

/-- For a polynomial of degree at most `2n`, the Gauss quadrature error is its coefficient
of `X^(2n)` times the squared norm of the monic orthogonal polynomial of degree `n`. -/
theorem integral_sub_sum_christoffelNumber {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ 2 * n) :
    (∫ x, q.eval x ∂μ) - ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) =
      q.coeff (2 * n) * normSq μ (monic μ) n :=
  integral_sub_sum_christoffelNumber_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) hq

/-- The Christoffel numbers of an orthogonality measure are positive. -/
theorem christoffelNumber_pos (n : ℕ) (i : Fin n) : 0 < christoffelNumber μ n i :=
  christoffelNumber_pos_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

end IsOrthogonalityMeasure

/-- **Gauss quadrature** (Andrews–Askey–Roy, Theorem 5.3.2; DLMF 18.2.37). For an orthogonality
measure `μ`, the Christoffel numbers are positive and the `n`-point rule at the zeros of
`monic μ n` is exact for every polynomial of degree at most `2n − 1`. -/
theorem gauss_quadrature (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (∀ i, 0 < christoffelNumber μ n i) ∧
      ∀ q : ℝ[X], q.natDegree < 2 * n →
        ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) :=
  ⟨hμ.christoffelNumber_pos n, fun _ hq => hμ.integral_eq_sum_christoffelNumber hq⟩

/-- The Gauss rule strictly underestimates the integral of the squared monic polynomial
of degree `n`. Thus exactness on all polynomials cannot extend to degree `2n`. -/
theorem sum_christoffelNumber_mul_eval_monic_sq_lt_integral
    (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    ∑ i, christoffelNumber μ n i * (monic μ n).eval (zeros μ n i) ^ 2 <
      ∫ x, (monic μ n).eval x ^ 2 ∂μ :=
  sum_christoffelNumber_mul_eval_monic_sq_lt_integral_of_lt_encard hμ.integrable_pow
    (by simp [hμ.encard_support])

/-- **The Christoffel numbers are the values of the Christoffel function at the nodes**, that is the
reciprocals of the diagonal kernel (Andrews–Askey–Roy, Theorem 5.6.4): for the zeros `x_i` of
`p_{n+1}`, `w_i = 1 / K_n(x_i, x_i)` with the monic kernel `K_n`. -/
theorem christoffelNumber_eq (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (i : Fin (n + 1)) :
    christoffelNumber μ (n + 1) i = (cdKernel μ (monic μ) n (zeros μ (n + 1) i)
      (zeros μ (n + 1) i))⁻¹ :=
  christoffelNumber_eq_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support (n + 1)) i

/-- The squared length of the vector of orthonormal polynomial values at a Gauss node
is the reciprocal of its Christoffel number. -/
theorem sum_sq_eval_orthonormal_zeros (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, (eval (zeros μ n i) (orthonormal μ j)) ^ 2 =
      (christoffelNumber μ n i)⁻¹ :=
  sum_sq_eval_orthonormal_zeros_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

/-- The Christoffel numbers sum to the total mass: `Σ_i w_i = μ(ℝ)` for `n ≥ 1`. -/
theorem sum_christoffelNumber (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (hn : 0 < n) :
    ∑ i, christoffelNumber μ n i = μ.real Set.univ :=
  sum_christoffelNumber_of_le_encard hμ.integrable_pow hn (hμ.natCast_le_encard_support n)

/-! ### The Gauss measure -/

/-- The `n`-point *Gauss measure* of `μ`: the point masses at the nodes `zeros μ n i`, weighted
by `ENNReal.ofReal (christoffelNumber μ n i)`, the Christoffel numbers truncated at `0` (for an
arbitrary measure a Christoffel number may be negative). If `μ` has finite moments and its support
has at least `n` points, as for an orthogonality measure, the nodes are the `n` distinct real zeros
`x_i` of `monic μ n` (`eval_monic_zeros_of_le_encard`) and the Christoffel numbers `w_i` are
positive (`christoffelNumber_pos_of_le_encard`), so no truncation occurs, the Gauss measure is
`Σ_i w_i δ_{x_i}`, and integrating against it is the `n`-point Gauss quadrature rule
(`integral_gaussMeasure_of_le_encard`). -/
noncomputable def gaussMeasure (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (christoffelNumber μ n i) • Measure.dirac (zeros μ n i)

theorem gaussMeasure_def (μ : Measure ℝ) (n : ℕ) :
    gaussMeasure μ n =
      ∑ i, ENNReal.ofReal (christoffelNumber μ n i) • Measure.dirac (zeros μ n i) :=
  (rfl)

/-- The Gauss measure of a set is the total weight `ENNReal.ofReal (christoffelNumber μ n i)` of
the nodes `zeros μ n i` it contains; for an orthogonality measure these weights are the
Christoffel numbers themselves. -/
theorem gaussMeasure_apply (μ : Measure ℝ) (n : ℕ) (s : Set ℝ) :
    gaussMeasure μ n s =
      ∑ i, ENNReal.ofReal (christoffelNumber μ n i) * s.indicator 1 (zeros μ n i) := by
  simp [gaussMeasure_def, Measure.dirac_apply]

instance (μ : Measure ℝ) (n : ℕ) : IsFiniteMeasure (gaussMeasure μ n) :=
  ⟨by simp [gaussMeasure_apply, ENNReal.sum_lt_top]⟩

/-- The Gauss measure is concentrated on its nodes `zeros μ n i` (which, for an orthogonality
measure, are the zeros of `monic μ n`). -/
theorem ae_gaussMeasure_mem_range_zeros (μ : Measure ℝ) (n : ℕ) :
    ∀ᵐ x ∂gaussMeasure μ n, x ∈ Set.range (zeros μ n) := by
  rw [ae_iff, gaussMeasure_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Set.indicator_of_notMem (by simp), mul_zero]

/-- Every function is integrable for the Gauss measure, a finite sum of point masses. -/
@[simp]
theorem integrable_gaussMeasure {E : Type*} [SeminormedAddGroup E] (μ : Measure ℝ) (n : ℕ)
    (f : ℝ → E) : Integrable f (gaussMeasure μ n) := by
  rw [gaussMeasure_def]
  exact integrable_finsetSum_measure.2 fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

section FiniteMoments

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-- If `μ` has finite moments and its support has at least `n` points, integration against its
`n`-point Gauss measure is the Gauss quadrature rule: `∫ f d(Σ_i w_i δ_{x_i}) = Σ_i w_i f(x_i)`. -/
theorem integral_gaussMeasure_of_le_encard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (f : ℝ → E) :
    ∫ x, f x ∂gaussMeasure μ n = ∑ i, christoffelNumber μ n i • f (zeros μ n i) := by
  rw [gaussMeasure_def, ← Measure.sum_fintype,
    integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top) .of_finite, tsum_fintype]
  exact sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_ofReal (christoffelNumber_pos_of_le_encard hint hn i).le]

/-- If `μ` has finite moments and its support has at least `n` points, its `n`-point Gauss measure
has the same integrals as `μ` for the polynomials of degree less than `2n`. -/
theorem integral_eval_gaussMeasure_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂gaussMeasure μ n = ∫ x, q.eval x ∂μ := by
  simp_rw [integral_gaussMeasure_of_le_encard hint hn,
    integral_eq_sum_christoffelNumber_of_le_encard hint hn hq, smul_eq_mul]

/-- If `μ` has finite moments and its support has at least `n ≥ 1` points, its `n`-point Gauss
measure has the same total mass as `μ`. -/
theorem measureReal_gaussMeasure_univ_of_le_encard {n : ℕ} (hn0 : 0 < n)
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (gaussMeasure μ n).real Set.univ = μ.real Set.univ := by
  simpa using integral_eval_gaussMeasure_of_le_encard hint hn (q := 1) (by simp; omega)

/-- **The Gauss rule at the size of a finite support.** If `μ` has finite moments and its support
has exactly `n` points, its `n`-point Gauss measure is `μ` itself: the nodes are the points of the
support, and the two measures have the same moments of degree less than `2n`. -/
theorem gaussMeasure_eq_self_of_encard_eq {n : ℕ} (hn : μ.support.encard = n) :
    gaussMeasure μ n = μ := by
  have hfin := Set.finite_of_encard_eq_coe hn
  have hcard : hfin.toFinset.card = n := by
    rw [← Nat.cast_inj (R := ℕ∞), ← hfin.encard_eq_coe_toFinset_card, hn]
  have : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_of_forall_integrable_pow (g := id) hint
  refine Measure.ext_of_forall_lt_card_integral_pow_eq_of_support hfin.toFinset ?_ ?_ fun k hk ↦ ?_
  · rw [hfin.coe_toFinset]
    refine mem_ae_iff.1 ((ae_gaussMeasure_mem_range_zeros μ n).mono ?_)
    rintro _ ⟨i, rfl⟩
    exact (mem_roots_monic_iff_mem_support hint hn).1 (zeros_mem_roots_of_le_encard hint hn.ge i)
  · rw [hfin.coe_toFinset]
    exact Measure.measure_compl_support
  · simpa using integral_eval_gaussMeasure_of_le_encard hint hn.ge (q := X ^ k)
      (by rw [natDegree_X_pow]; omega)

/-- If `μ` has finite moments and its support has at least `n` points, the `n`-point Gauss measure
gives the node `x_i` the mass `w_i`. -/
theorem gaussMeasure_apply_singleton_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (i : Fin n) :
    gaussMeasure μ n {zeros μ n i} = ENNReal.ofReal (christoffelNumber μ n i) := by
  rw [gaussMeasure_apply, sum_eq_single i (fun j _ hji => by
    simp [(zeros_injective_of_le_encard hint hn).ne hji]) (by simp)]
  simp

/-- If `μ` has finite moments and its support has exactly `n` points, the Christoffel numbers of
the `n`-point rule are the masses of the points of the support. -/
theorem christoffelNumber_eq_measureReal_singleton_of_encard_eq {n : ℕ}
    (hn : μ.support.encard = n) (i : Fin n) :
    christoffelNumber μ n i = μ.real {zeros μ n i} := by
  have h := gaussMeasure_apply_singleton_of_le_encard hint hn.ge i
  rw [gaussMeasure_eq_self_of_encard_eq hint hn] at h
  rw [measureReal_def, h,
    ENNReal.toReal_ofReal (christoffelNumber_pos_of_le_encard hint hn.ge i).le]

/-- If `μ` has finite moments, is concentrated on `[a, b]`, and its support has more than `n`
points, its `n`-point Gauss measure is concentrated on `(a, b)`. -/
theorem ae_gaussMeasure_mem_Ioo_of_lt_encard {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) : ∀ᵐ x ∂gaussMeasure μ n, x ∈ Set.Ioo a b :=
  (ae_gaussMeasure_mem_range_zeros μ n).mono fun _ ⟨i, hi⟩ =>
    hi ▸ zeros_mem_Ioo_of_lt_encard hint hab hn i

end FiniteMoments

namespace IsOrthogonalityMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integration against the Gauss measure of an orthogonality measure is the Gauss quadrature
rule: `∫ f d(Σ_i w_i δ_{x_i}) = Σ_i w_i f(x_i)`. -/
theorem integral_gaussMeasure (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (f : ℝ → E) :
    ∫ x, f x ∂gaussMeasure μ n = ∑ i, christoffelNumber μ n i • f (zeros μ n i) :=
  integral_gaussMeasure_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) f

/-- The Gauss measure of an orthogonality measure has the same integrals as `μ` for the
polynomials of degree less than `2n`. -/
theorem integral_eval_gaussMeasure (hμ : IsOrthogonalityMeasure μ) {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂gaussMeasure μ n = ∫ x, q.eval x ∂μ :=
  integral_eval_gaussMeasure_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) hq

/-- For `n ≥ 1`, the Gauss measure of an orthogonality measure has the same total mass as `μ`. -/
theorem measureReal_gaussMeasure_univ (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (hn : 0 < n) :
    (gaussMeasure μ n).real Set.univ = μ.real Set.univ :=
  measureReal_gaussMeasure_univ_of_le_encard hμ.integrable_pow hn (hμ.natCast_le_encard_support n)

/-- If an orthogonality measure is concentrated on `[a, b]`, its Gauss measures are concentrated
on `(a, b)`. -/
theorem ae_gaussMeasure_mem_Ioo (hμ : IsOrthogonalityMeasure μ) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (n : ℕ) : ∀ᵐ x ∂gaussMeasure μ n, x ∈ Set.Ioo a b :=
  ae_gaussMeasure_mem_Ioo_of_lt_encard hμ.integrable_pow hab (by simp [hμ.encard_support])

end IsOrthogonalityMeasure

end TauCeti.OrthogonalPolynomials
