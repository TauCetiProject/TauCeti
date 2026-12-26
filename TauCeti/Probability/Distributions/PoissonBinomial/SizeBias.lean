/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Support

/-!
# Size biasing a sum of independent Bernoulli variables

Let `B₁, …, Bₙ` be independent Bernoulli variables with success probabilities `pᵢ`, and let
`S = ∑ᵢ Bᵢ`, a Poisson-binomial count. For every measurable `f : ℝ → ℝ`,

  `E[S f(S)] = ∑ᵢ pᵢ E[f(S - Bᵢ + 1)]`.

So the size-biased law of `S`, the law with density proportional to the count, is realized by
choosing an index `i` with probability `pᵢ / ∑ⱼ pⱼ`, independently of the variables, and replacing
`Bᵢ` by `1`. This is the coupling behind the normal approximation
`TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_le_sqrt_add`.

## Main results

* `TauCeti.Probability.integral_sum_mul_comp_sum_of_hasLaw_bernoulliMeasure`: the size-bias
  identity for a sum of independent Bernoulli variables.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Corollary 3.15, p. 25.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]
  {p : ι → unitInterval} {B : ι → Ω → ℝ}

/-- A function of a sum of Bernoulli variables is almost surely bounded, since the sum takes only
the values `0, …, n`. -/
private theorem ae_abs_comp_sum_le (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P) (f : ℝ → ℝ) :
    ∀ᵐ ω ∂P, |f (∑ i, B i ω)| ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1), |f k| := by
  classical
  filter_upwards [ae_all_iff.2 fun i => (hB i).ae_eq_or_eq_of_bernoulliMeasure] with ω hω
  have hsum : ∑ i, B i ω = (Finset.univ.filter fun i => B i ω = 1).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rcases hω i with h | h <;> simp [h]
  rw [hsum]
  exact Finset.single_le_sum (f := fun k : ℕ => |f k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _)))

/-- **Size biasing a sum of independent Bernoulli variables.** If the `Bᵢ` are independent
Bernoulli variables with success probabilities `pᵢ` and `S = ∑ᵢ Bᵢ`, then
`E[S f(S)] = ∑ᵢ pᵢ E[f(S - Bᵢ + 1)]` for every measurable `f`: weighting by the count amounts to
replacing one of the variables, chosen with probability proportional to `pᵢ`, by `1`. -/
theorem integral_sum_mul_comp_sum_of_hasLaw_bernoulliMeasure (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, (∑ i, B i ω) * f (∑ i, B i ω) ∂P =
      ∑ i, (p i : ℝ) * ∫ ω, f (∑ j, B j ω - B i ω + 1) ∂P := by
  classical
  have hm (i : ι) : AEMeasurable (B i) P := (hB i).aemeasurable
  have hS : AEMeasurable (fun ω => ∑ i, B i ω) P := Finset.aemeasurable_fun_sum _ fun i _ => hm i
  have hint (i : ι) : Integrable (fun ω => B i ω * f (∑ j, B j ω)) P :=
    ((hB i).integrable_fun_comp (f := id) (integrable_bernoulliMeasure _ _ _ _)).mul_bdd
      (hf.comp_aemeasurable hS).aestronglyMeasurable (ae_abs_comp_sum_le hB f)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- `Bᵢ` is independent of the sum of the others, and `Bᵢ f(S) = Bᵢ f(S - Bᵢ + 1)`
  have hind : IndepFun (B i) (fun ω => ∑ j, B j ω - B i ω) P := by
    have h := (hindep.indepFun_finsetSum_of_notMem₀ hm (Finset.notMem_erase i Finset.univ)).symm
    convert h using 1
    ext ω
    rw [Finset.sum_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  have hae : (fun ω => B i ω * f (∑ j, B j ω)) =ᵐ[P]
      fun ω => B i ω * f (∑ j, B j ω - B i ω + 1) := by
    filter_upwards [(hB i).ae_eq_or_eq_of_bernoulliMeasure] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [integral_congr_ae hae, ← integral_of_hasLaw_bernoulliMeasure (hB i)]
  have hind' := hind.comp measurable_id (hf.comp (measurable_id.add_const 1))
  exact hind'.integral_fun_mul_eq_mul_integral (hm i).aestronglyMeasurable
    (hf.comp_aemeasurable ((hS.sub (hm i)).add_const 1)).aestronglyMeasurable

end TauCeti.Probability
