/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.Bernstein
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Binomial.Measurability

/-!
# Mixed binomial laws and their success frequencies

Let `Z` be a random success probability and let `X n` count the successes in `n` trials which,
given `Z`, are independent with success probability `Z`. The law of `X n` is the mixture of the
binomial laws `Bin(n, Z)`: its mass at `k` is the mean of `C(n, k) Z ^ k (1 - Z) ^ (n - k)`, and the
frequency `X n / n` converges in distribution to `Z`.

The expectation of `f (k / n)` under `Bin(n, p)` is the value at `p` of the `n`th Bernstein
polynomial of `f`, so for a fixed success probability the convergence is Bernstein's theorem.
Mixtures follow by dominated convergence. The success counts for different `n` need not live on a
common probability space, and nothing is assumed about their joint law.

## Main statements

* `TauCeti.Probability.bind_binomial_real_singleton`: the point masses of a mixed binomial law.
* `TauCeti.Probability.tendsto_integral_div_binomial`: for `f` continuous on `[0, 1]`, the
  expectation of `f (k / n)` under `Bin(n, p)` converges to `f p`.
* `TauCeti.Probability.tendstoInDistribution_div_of_hasLaw_bind_binomial`: the success frequencies
  of mixed binomial laws converge in distribution to the random success probability.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd ed.,
  Wiley, 1971, Chapter VII, Sections 2 and 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace TauCeti.Probability

/-- The mass at `k` of a mixture of binomial laws with `n` trials and success probabilities `q θ` is
the integral of `C(n, k) (q θ) ^ k (1 - q θ) ^ (n - k)` over the mixing measure. -/
theorem bind_binomial_real_singleton {Θ : Type*} [MeasurableSpace Θ] {π : Measure Θ} {q : Θ → I}
    (hq : AEMeasurable q π) (n k : ℕ) :
    (π.bind fun θ ↦ binomial n (q θ)).real {k} =
      ∫ θ, (n.choose k : ℝ) * (q θ : ℝ) ^ k * (1 - q θ) ^ (n - k) ∂π := by
  have hm : AEMeasurable (fun θ ↦ binomial n (q θ)) π :=
    (by fun_prop : Measurable fun p : I ↦ binomial n p).comp_aemeasurable hq
  rw [Measure.bind_apply_real hm .of_discrete (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  simp only [binomial_real_singleton]

/-- **Bernstein's theorem in probabilistic form.** If `f` is continuous on `[0, 1]`, the
expectation of `f (k / n)` for a binomial count `k` with `n` trials and success probability `p`
converges to `f p` as `n → ∞`. -/
theorem tendsto_integral_div_binomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1)) (p : I) :
    Tendsto (fun n : ℕ ↦ ∫ k, f ((k : ℝ) / n) ∂binomial n p) atTop (𝓝 (f p)) := by
  let g : C(I, E) := ⟨fun x ↦ f x, hf.comp_continuous continuous_subtypeVal Subtype.property⟩
  have h : Tendsto (fun n ↦ bernsteinApproximation n g p) atTop (𝓝 (g p)) :=
    ((continuous_eval_const p).tendsto g).comp (bernsteinApproximation_uniform g)
  refine h.congr fun n ↦ ?_
  simp [integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_range, bernsteinApproximation.apply,
    bernstein_apply, bernstein.z, g]

/-- **Success frequencies of mixed binomial laws.** Let `Z` be a random variable with values in
`[0, 1]`, and let the law of `X n` be the mixture of the binomial laws with `n` trials and success
probability `Z`. Then `X n / n` converges in distribution to `Z`. -/
theorem tendstoInDistribution_div_of_hasLaw_bind_binomial {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℕ} {Z : Ω' → I}
    (hX : ∀ n, HasLaw (X n) (P'.bind fun ω ↦ binomial n (Z ω)) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution (fun n ω ↦ (X n ω : ℝ) / n) atTop (fun ω ↦ (Z ω : ℝ)) P P' := by
  have hK (n : ℕ) : AEMeasurable (fun ω ↦ binomial n (Z ω)) P' :=
    (by fun_prop : Measurable fun p : I ↦ binomial n p).comp_aemeasurable hZ
  have hbind (n : ℕ) : IsProbabilityMeasure (P'.bind fun ω ↦ binomial n (Z ω)) :=
    (hX n).isProbabilityMeasure_iff.1 inferInstance
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n : ℕ ↦ (measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ) / n)).comp_aemeasurable
      (hX n).aemeasurable) (measurable_subtypeVal.comp_aemeasurable hZ)).2 fun f ↦ ?_
  -- The expectation of `f (X n / n)` is the average over `Z` of its binomial expectations.
  have hf (n : ℕ) : Integrable (fun k : ℕ ↦ f ((k : ℝ) / n)) (P'.bind fun ω ↦ binomial n (Z ω)) :=
    .of_bound .of_discrete ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
  have hint (n : ℕ) : ∫ ω, f ((X n ω : ℝ) / n) ∂P n =
      ∫ ω, ∫ k, f ((k : ℝ) / n) ∂binomial n (Z ω) ∂P' :=
    ((hX n).integral_comp .of_discrete).trans (Measure.integral_bind (hK n) (hf n))
  refine Tendsto.congr (fun n ↦ (hint n).symm) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ Measure.aestronglyMeasurable_integral_bind (hK n) (hf n).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun ω ↦ tendsto_integral_div_binomial f.continuous.continuousOn (Z ω))
  simpa using norm_integral_le_of_norm_le_const (μ := binomial n (Z ω))
    (ae_of_all _ fun k : ℕ ↦ f.norm_coe_le_norm ((k : ℝ) / n))

end TauCeti.Probability
