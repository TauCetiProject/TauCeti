/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Lagrange
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Moments.Bounded

/-!
# Linear forms of a uniform point of the simplex

Let `x` be uniform on the standard simplex with `n ≥ 1` coordinates, that is, Dirichlet distributed
with all concentrations equal to one, and let `b` be a real or complex vector. The moments of
`∑ i, b i * x i` are multiples of the complete homogeneous symmetric polynomials of `b`:
`E (∑ i, b i * x i) ^ k = k! (n - 1)! / (n - 1 + k)! h_k(b)`. Hence its moment-generating function
is the everywhere convergent series `∑ k, (n - 1)! / (n - 1 + k)! h_k(b) t ^ k`. If the `b i` are
distinct and `t ≠ 0`, this is the divided-difference expression
`(n - 1)! ∑ j, exp (t b_j) / ∏_{i ≠ j} (t (b_j - b_i))`.

## Main results

* `TauCeti.Probability.integral_sum_mul_pow_dirichletMeasure_one`: real and complex moments.
* `TauCeti.Probability.hasSum_integral_exp_sum_mul_dirichletMeasure_one` and
  `TauCeti.Probability.integral_exp_sum_mul_dirichletMeasure_one`: the series and closed form
  for real and complex coefficients.
* `TauCeti.Probability.hasSum_mgf_sum_mul_dirichletMeasure_one`: its moment-generating function as
  a power series, for every `b` and `t`.
* `TauCeti.Probability.mgf_sum_mul_dirichletMeasure_one`: the closed form for distinct `b i`.

## References

* P. J. Davis, *Interpolation and Approximation*, Dover, 1975, §3.6 and §4.2 (the
  Hermite-Genocchi formula for divided differences).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Nat

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Moments of a linear form of a uniform point of the simplex.** With `n` coordinates,
`E (∑ i, b i * x i) ^ k = k! (n - 1)! / (n - 1 + k)! * h_k(b)`, where `h_k` is the complete
homogeneous symmetric polynomial. -/
theorem integral_sum_mul_pow_dirichletMeasure_one {𝕜 : Type*} [RCLike 𝕜]
    (b : ι → 𝕜) (k : ℕ) :
    ∫ x, (∑ i, b i * (x i : 𝕜)) ^ k ∂dirichletMeasure (fun _ : ι ↦ 1) =
      k ! * ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)!) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι 𝕜 k) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have hmoment (q : ι → ℕ) (hq : q ∈ piAntidiag univ k) :
      ∫ x, ∏ i, x i ^ q i ∂dirichletMeasure (fun _ : ι ↦ 1) =
        n ! / (n + k)! * ∏ i, ((q i)! : ℝ) := by
    have hk : ∑ i, (q i : ℝ) = k := by exact_mod_cast (mem_piAntidiag.1 hq).1
    have hcard : ∑ _i : ι, (1 : ℝ) = n + 1 := by simp [hn]
    rw [integral_prod_pow_dirichletMeasure (fun _ ↦ one_pos), hk, hcard,
      Real.Gamma_nat_eq_factorial, add_right_comm, ← Nat.cast_add, Real.Gamma_nat_eq_factorial]
    simp [add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial]
  simp_rw [sum_pow_eq_sum_piAntidiag, mul_pow, prod_mul_distrib, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_prod]
  rw [integral_finsetSum _ fun q _ ↦
    ((integrable_prod_pow_dirichletMeasure _ q).ofReal.const_mul _).const_mul _]
  simp_rw [integral_const_mul, integral_ofReal]
  rw [hsymm_eq_sum_piAntidiag, map_sum, mul_sum, hn, Nat.add_sub_cancel]
  refine sum_congr rfl fun q hq ↦ ?_
  have hmult : (∏ i, ((q i)! : 𝕜)) * Nat.multinomial univ q = k ! := by
    rw [← (mem_piAntidiag.1 hq).1]
    exact_mod_cast Nat.multinomial_spec univ q
  rw [hmoment q hq, map_prod, ← hmult]
  push_cast
  simp only [map_pow, MvPolynomial.eval_X]
  ring

/-- **The exponential transform of a linear form of a uniform point of the simplex** with `n`
coordinates is `∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * t ^ k`, for real or complex `b` and `t`. -/
theorem hasSum_integral_exp_sum_mul_dirichletMeasure_one
    {𝕜 : Type*} [RCLike 𝕜] (b : ι → 𝕜) (t : 𝕜) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : 𝕜) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι 𝕜 k) * t ^ k)
      (∫ x, NormedSpace.exp (t * ∑ i, b i * (x i : 𝕜)) ∂dirichletMeasure fun _ : ι ↦ 1) := by
  let : MeasurableSpace 𝕜 := borel 𝕜
  let : BorelSpace 𝕜 := ⟨rfl⟩
  have hbound : ∀ᵐ x ∂dirichletMeasure (fun _ : ι ↦ 1),
      ‖∑ i, b i * (x i : 𝕜)‖ ≤ ∑ i, ‖b i‖ := by
    filter_upwards [ae_norm_le_one_dirichletMeasure] with x hx
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le x i).trans hx)
  refine ((by fun_prop : AEMeasurable _ _).hasSum_integral_exp_mul_of_norm_le hbound t).congr_fun
    fun k ↦ ?_
  rw [integral_sum_mul_pow_dirichletMeasure_one]
  field_simp

omit [Nonempty ι] in
/-- **The exponential transform of a linear form with distinct coefficients of a uniform point
of the simplex** with `n` coordinates is `(n - 1)! ∑ j, exp (t b_j) / ∏_{i ≠ j} (t (b_j - b_i))`
at `t ≠ 0`. For an empty index type the measure is zero and both sides vanish. -/
theorem integral_exp_sum_mul_dirichletMeasure_one
    {𝕜 : Type*} [RCLike 𝕜] {b : ι → 𝕜} (hb : Function.Injective b) {t : 𝕜}
    (ht : t ≠ 0) :
    (∫ x, NormedSpace.exp (t * ∑ i, b i * (x i : 𝕜)) ∂dirichletMeasure fun _ : ι ↦ 1) =
      (Fintype.card ι - 1)! *
        ∑ j, NormedSpace.exp (t * b j) / ∏ i ∈ univ.erase j, (t * (b j - b i)) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  set n := Fintype.card ι - 1 with hn
  have hprod (j : ι) : (∏ i ∈ univ.erase j, (t * (b j - b i)))⁻¹ =
      (t ^ n)⁻¹ * Lagrange.nodalWeight univ b j := by
    simp [Lagrange.nodalWeight, prod_mul_distrib, prod_inv_distrib, hn, mul_comm]
  -- The exponential series of the closed form; its first `n - 1` terms vanish.
  have hexp : HasSum (fun m : ℕ ↦ (n ! : 𝕜) * ((t ^ n)⁻¹ * (t ^ m / m !) *
      ∑ j, b j ^ m * Lagrange.nodalWeight univ b j))
      (n ! * ∑ j, NormedSpace.exp (t * b j) / ∏ i ∈ univ.erase j, (t * (b j - b i))) := by
    refine HasSum.mul_left _ ?_
    simp_rw [mul_sum, div_eq_mul_inv (NormedSpace.exp _), hprod]
    refine hasSum_sum fun j _ ↦ ?_
    have h := NormedSpace.expSeries_div_hasSum_exp (t * b j)
    refine (h.mul_right _).congr_fun fun m ↦ ?_
    ring
  rw [← hasSum_nat_add_iff' n, sum_eq_zero (s := range n), sub_zero] at hexp
  · refine (hasSum_integral_exp_sum_mul_dirichletMeasure_one b t).unique (hexp.congr_fun fun k ↦ ?_)
    have hk := aeval_hsymm_eq_sum_pow_mul_nodalWeight 𝕜 hb k
    rw [MvPolynomial.aeval_eq_eval] at hk
    rw [add_comm k, ← hk, ← hn, pow_add]
    field_simp
  · intro m hm
    rw [sum_pow_mul_nodalWeight 𝕜 hb, ite_eq_right (by simpa [← hn] using hm), mul_zero, mul_zero]

/-- **The moment-generating function of a linear form of a uniform point of the simplex** with `n`
coordinates is `∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * t ^ k`, for all real `b` and `t`. -/
theorem hasSum_mgf_sum_mul_dirichletMeasure_one (b : ι → ℝ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℝ) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι ℝ k) * t ^ k)
      (mgf (fun x ↦ ∑ i, b i * x i) (dirichletMeasure fun _ : ι ↦ 1) t) := by
  simpa only [mgf, Real.exp_eq_exp_ℝ, RCLike.ofReal_real_eq_id, id_eq] using
    hasSum_integral_exp_sum_mul_dirichletMeasure_one b t

omit [Nonempty ι] in
/-- **The moment-generating function of a linear form with distinct coefficients of a uniform point
of the simplex** with `n` coordinates is `(n - 1)! ∑ j, exp (t b_j) / ∏_{i ≠ j} (t (b_j - b_i))`
at `t ≠ 0`. For an empty index type the measure is zero and both sides vanish. -/
theorem mgf_sum_mul_dirichletMeasure_one {b : ι → ℝ} (hb : Function.Injective b) {t : ℝ}
    (ht : t ≠ 0) :
    mgf (fun x ↦ ∑ i, b i * x i) (dirichletMeasure fun _ : ι ↦ 1) t =
      (Fintype.card ι - 1)! *
        ∑ j, Real.exp (t * b j) / ∏ i ∈ univ.erase j, (t * (b j - b i)) := by
  simpa only [mgf, Real.exp_eq_exp_ℝ, RCLike.ofReal_real_eq_id, id_eq] using
    integral_exp_sum_mul_dirichletMeasure_one hb ht

end TauCeti.Probability
