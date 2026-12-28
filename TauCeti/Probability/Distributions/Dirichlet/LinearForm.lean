/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Lagrange
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Moments.Bounded

/-!
# Linear forms of a uniform point of the simplex

Let `x` be uniform on the standard simplex with `n ≥ 1` coordinates, that is, Dirichlet distributed
with all concentrations equal to one, and let `b` be a real vector. The moments of the linear form
`∑ i, b i * x i` are multiples of the complete homogeneous symmetric polynomials of `b`:
`E (∑ i, b i * x i) ^ k = k! (n - 1)! / (n - 1 + k)! h_k(b)`. Hence its moment-generating function
is the everywhere convergent series `∑ k, (n - 1)! / (n - 1 + k)! h_k(b) t ^ k`. If the `b i` are
distinct and `t ≠ 0`, this is the divided-difference expression
`(n - 1)! ∑ j, exp (t b_j) / ∏_{i ≠ j} (t (b_j - b_i))`.

## Main results

* `TauCeti.Probability.integral_sum_mul_pow_dirichletMeasure_one`: the moments of a linear form.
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
theorem integral_sum_mul_pow_dirichletMeasure_one (b : ι → ℝ) (k : ℕ) :
    ∫ x, (∑ i, b i * x i) ^ k ∂dirichletMeasure (fun _ : ι ↦ 1) =
      k ! * ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)!) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι ℝ k) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have hmoment (q : ι → ℕ) (hq : q ∈ piAntidiag univ k) :
      ∫ x, ∏ i, x i ^ q i ∂dirichletMeasure (fun _ : ι ↦ 1) =
        n ! / (n + k)! * ∏ i, ((q i)! : ℝ) := by
    have hk : ∑ i, (q i : ℝ) = k := by exact_mod_cast (mem_piAntidiag.1 hq).1
    have hcard : ∑ _i : ι, (1 : ℝ) = n + 1 := by simp [hn]
    rw [integral_prod_pow_dirichletMeasure (fun _ ↦ one_pos), hk, hcard,
      Real.Gamma_nat_eq_factorial, add_right_comm, ← Nat.cast_add, Real.Gamma_nat_eq_factorial]
    simp [add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial]
  simp_rw [sum_pow_eq_sum_piAntidiag, mul_pow, prod_mul_distrib]
  rw [integral_finsetSum _ fun q _ ↦
    ((integrable_prod_pow_dirichletMeasure _ q).const_mul _).const_mul _]
  simp_rw [integral_const_mul]
  rw [hsymm_eq_sum_piAntidiag, map_sum, mul_sum, hn, Nat.add_sub_cancel]
  refine sum_congr rfl fun q hq ↦ ?_
  have hmult : (∏ i, ((q i)! : ℝ)) * Nat.multinomial univ q = k ! := by
    rw [← (mem_piAntidiag.1 hq).1]
    exact_mod_cast Nat.multinomial_spec univ q
  rw [hmoment q hq, map_prod, ← hmult]
  simp only [map_pow, MvPolynomial.eval_X]
  ring

/-- **The moment-generating function of a linear form of a uniform point of the simplex** with `n`
coordinates is `∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * t ^ k`, for all real `b` and `t`. -/
theorem hasSum_mgf_sum_mul_dirichletMeasure_one (b : ι → ℝ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℝ) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι ℝ k) * t ^ k)
      (mgf (fun x ↦ ∑ i, b i * x i) (dirichletMeasure fun _ : ι ↦ 1) t) := by
  have hbound : ∀ᵐ x ∂dirichletMeasure (fun _ : ι ↦ 1), |∑ i, b i * x i| ≤ ∑ i, |b i| := by
    filter_upwards [ae_pos_dirichletMeasure, ae_sum_eq_one_dirichletMeasure] with x hx hx1
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_pos (hx i)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (hx1 ▸ single_le_sum (f := fun i ↦ x i) (fun j _ ↦ (hx j).le) (mem_univ i))
  refine ((by fun_prop : AEMeasurable _ _).hasSum_mgf_of_abs_le hbound t).congr_fun fun k ↦ ?_
  rw [integral_sum_mul_pow_dirichletMeasure_one]
  field_simp

omit [Nonempty ι] in
/-- **The moment-generating function of a linear form with distinct coefficients of a uniform point
of the simplex** with `n` coordinates is `(n - 1)! ∑ j, exp (t b_j) / ∏_{i ≠ j} (t (b_j - b_i))`
at `t ≠ 0`. For an empty index type the measure is zero and both sides vanish. -/
theorem mgf_sum_mul_dirichletMeasure_one {b : ι → ℝ} (hb : Function.Injective b) {t : ℝ}
    (ht : t ≠ 0) :
    mgf (fun x ↦ ∑ i, b i * x i) (dirichletMeasure fun _ : ι ↦ 1) t =
      (Fintype.card ι - 1)! *
        ∑ j, Real.exp (t * b j) / ∏ i ∈ univ.erase j, (t * (b j - b i)) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [mgf]
  set n := Fintype.card ι - 1 with hn
  have hprod (j : ι) : (∏ i ∈ univ.erase j, (t * (b j - b i)))⁻¹ =
      (t ^ n)⁻¹ * Lagrange.nodalWeight univ b j := by
    simp [Lagrange.nodalWeight, prod_mul_distrib, prod_inv_distrib, hn, mul_comm]
  -- The exponential series of the closed form; its first `n - 1` terms vanish.
  have hexp : HasSum (fun m : ℕ ↦ (n ! : ℝ) * ((t ^ n)⁻¹ * (t ^ m / m !) *
      ∑ j, b j ^ m * Lagrange.nodalWeight univ b j))
      (n ! * ∑ j, Real.exp (t * b j) / ∏ i ∈ univ.erase j, (t * (b j - b i))) := by
    refine HasSum.mul_left _ ?_
    simp_rw [mul_sum, div_eq_mul_inv (Real.exp _), hprod]
    refine hasSum_sum fun j _ ↦ ?_
    have h := NormedSpace.expSeries_div_hasSum_exp (t * b j)
    rw [← Real.exp_eq_exp_ℝ] at h
    refine (h.mul_right _).congr_fun fun m ↦ ?_
    ring
  rw [← hasSum_nat_add_iff' n, sum_eq_zero (s := range n), sub_zero] at hexp
  · refine (hasSum_mgf_sum_mul_dirichletMeasure_one b t).unique (hexp.congr_fun fun k ↦ ?_)
    have hk := aeval_hsymm_eq_sum_pow_mul_nodalWeight ℝ hb k
    rw [MvPolynomial.aeval_eq_eval] at hk
    rw [add_comm k, ← hk, ← hn, pow_add]
    field_simp
  · intro m hm
    rw [sum_pow_mul_nodalWeight ℝ hb, ite_eq_right (by simpa [← hn] using hm), mul_zero, mul_zero]

end TauCeti.Probability
