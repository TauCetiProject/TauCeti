/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.IntegrableExpMul
public import TauCeti.Probability.Distributions.PoissonBinomial.Moments
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Transforms of the Poisson-binomial distribution

This file computes the moment-generating and characteristic functions of the real cast of a
Poisson-binomial count. Both factor as products of the corresponding Bernoulli transforms, and
the exponential-integrability domain is all of `ℝ` because the law has finite support.

## Main results

* `integrableExpSet_id_map_cast_poissonBinomialMeasure` gives the exact exponential-integrability
  domain;
* `mgf_id_map_cast_poissonBinomialMeasure` gives the moment-generating function;
* `cgf_id_map_cast_poissonBinomialMeasure` gives the cumulant-generating function;
* `charFun_map_cast_poissonBinomialMeasure` gives the characteristic function.
* `tendsto_prod_one_sub_add_mul_exp` extends the product limit to converging frequencies.

## References

* Y. H. Wang, “On the number of successes in independent trials”, *Statistica Sinica* 3 (1993),
  295–312.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory unitInterval

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- Every real exponential is integrable against a real-cast Poisson-binomial law. -/
@[simp]
theorem integrableExpSet_id_map_cast_poissonBinomialMeasure (p : ι → unitInterval) :
    integrableExpSet id ((poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_univ, iff_true]
  exact integrable_map_cast_poissonBinomialMeasure (fun x : ℝ ↦ Real.exp (t * id x)) p

/-- The moment-generating function of a real-cast Poisson-binomial law is the product of its
Bernoulli moment-generating functions. -/
@[simp]
theorem mgf_id_map_cast_poissonBinomialMeasure (p : ι → unitInterval) (t : ℝ) :
    mgf id ((poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      ∏ i, (1 - (p i : ℝ) + (p i : ℝ) * Real.exp t) := by
  rw [mgf_id_map_natCast, pgf_poissonBinomialMeasure]

/-- The cumulant-generating function of a real-cast Poisson-binomial law is the sum of its
Bernoulli cumulant-generating functions. -/
@[simp]
theorem cgf_id_map_cast_poissonBinomialMeasure (p : ι → unitInterval) (t : ℝ) :
    cgf id ((poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      ∑ i, Real.log (1 - (p i : ℝ) + (p i : ℝ) * Real.exp t) := by
  rw [cgf, mgf_id_map_cast_poissonBinomialMeasure, Real.log_prod]
  intro i _
  have hpos := mgf_id_bernoulliMeasure_pos (p i) t
  rw [mgf_id_bernoulliMeasure] at hpos
  exact hpos.ne'

/-- The characteristic function of a real-cast Poisson-binomial law is the product of its
Bernoulli characteristic functions. -/
@[simp]
theorem charFun_map_cast_poissonBinomialMeasure (p : ι → unitInterval) (t : ℝ) :
    charFun ((poissonBinomialMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      ∏ i, (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * t)) := by
  rw [← map_sum_natCast_pi_bernoulliMeasure p]
  let P := Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)
  let X : ι → (ι → ℕ) → ℝ := fun i x ↦ x i
  have hindep : iIndepFun X P :=
    (iIndepFun_pi (X := fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦
      Measurable.of_discrete.aemeasurable)
  have hchar := congrFun (hindep.charFun_map_fun_sum_eq_prod fun _ ↦
    Measurable.of_discrete.aemeasurable) t
  rw [hchar]
  rw [Fintype.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  have hcast : HasLaw (X i) Ber((1 : ℝ), 0, p i) P := by
    simpa [P, X] using hasLaw_cast_eval_bernoulliMeasure p i
  rw [hcast.map_eq, charFun_bernoulliMeasure]

open Complex Filter Topology

omit [Fintype ι] in
/-- The finite products of Bernoulli characteristic functions converge to the infinite product, also
along converging arguments. -/
theorem tendsto_prod_one_sub_add_mul_exp {p : ι → unitInterval}
    (hs : Summable fun i ↦ (p i : ℝ))
    {u : Finset ι → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun s ↦ ∏ i ∈ s, (1 - (p i : ℂ) + p i * cexp (Complex.I * u s))) atTop
      (𝓝 (∏' i, (1 - (p i : ℂ) + p i * cexp (Complex.I * t)))) := by
  classical
  let g (x : ℝ) (i : ι) := (p i : ℂ) * (cexp (Complex.I * x) - 1)
  let f (s : Finset ι) (i : ι) := if i ∈ s then g (u s) i else 0
  have hlim (i : ι) : Tendsto (f · i) atTop (𝓝 (g t i)) := by
    refine (((by fun_prop : Continuous fun x ↦ g x i).tendsto t).comp hu).congr' ?_
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs'
    exact (ite_eq_left (hs' (Finset.mem_singleton_self i))).symm
  have hb (s : Finset ι) (i : ι) : ‖f s i‖ ≤ (p i : ℝ) * 2 := by
    unfold f
    split
    · unfold g
      rw [norm_mul, norm_real, Real.norm_of_nonneg (unitInterval.nonneg _)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (unitInterval.nonneg _)
      rw [mul_comm, norm_exp_ofReal_mul_I, norm_one, one_add_one_eq_two]
    · rw [norm_zero]
      exact mul_nonneg (unitInterval.nonneg _) zero_le_two
  have h := tendsto_tprod_one_add_of_dominated_convergence (hs.mul_right 2) hlim
    (Eventually.of_forall hb)
  have heq (x : ℝ) (i : ι) : 1 + g x i = 1 - (p i : ℂ) + p i * cexp (Complex.I * x) := by
    unfold g
    ring
  simp only [heq] at h
  refine h.congr fun s ↦ ?_
  rw [tprod_eq_prod (s := s) (fun i hi ↦ by simp [f, hi])]
  exact Finset.prod_congr rfl fun i hi ↦ by simp only [f, ite_eq_left hi, heq]

end TauCeti.Probability
