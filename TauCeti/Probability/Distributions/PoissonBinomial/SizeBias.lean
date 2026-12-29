/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Support

/-!
# Size biasing a sum of independent Bernoulli variables

Let `B₁, …, Bₙ` be independent Bernoulli variables with success probabilities `pᵢ`, and let
`S = ∑ᵢ Bᵢ`, a Poisson-binomial count. For every function `f` on `ℝ` with values in a real normed
space,

  `E[S f(S)] = ∑ᵢ pᵢ E[f(S - Bᵢ + 1)]`.

No measurability of `f` is needed, since almost surely only its values at `0, …, n` matter.

So the size-biased law of `S`, the law with density proportional to the count, is realized by
choosing an index `i` with probability `pᵢ / ∑ⱼ pⱼ`, independently of the variables, and replacing
`Bᵢ` by `1`. This is the coupling behind the normal approximation
`TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_le_sqrt_add`.

## Main results

* `ProbabilityTheory.iIndepFun.integral_sum_smul_comp_sum_of_hasLaw_bernoulliMeasure`: the
  size-bias identity for a sum of independent Bernoulli variables.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Corollary 3.15, p. 25.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]
  {p : ι → unitInterval} {B : ι → Ω → ℝ}

/-- A partial sum of Bernoulli variables almost surely takes one of the values `0, …, n`. -/
private theorem ae_exists_sum_eq_natCast (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P)
    (s : Finset ι) :
    ∀ᵐ ω ∂P, ∃ k ∈ Finset.range (Fintype.card ι + 1), ∑ i ∈ s, B i ω = (k : ℝ) := by
  classical
  filter_upwards [ae_all_iff.2 fun i => (hB i).ae_eq_or_eq_of_bernoulliMeasure] with ω hω
  refine ⟨(s.filter fun i => B i ω = 1).card,
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _)), ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rcases hω i with h | h <;> simp [h]

/-- **Size biasing a sum of independent Bernoulli variables.** If the `Bᵢ` are independent
Bernoulli variables with success probabilities `pᵢ` and `S = ∑ᵢ Bᵢ`, then
`E[S f(S)] = ∑ᵢ pᵢ E[f(S - Bᵢ + 1)]` for every function `f` with values in a real normed space:
weighting by the count amounts to replacing one of the variables, chosen with probability
proportional to `pᵢ`, by `1`. -/
theorem _root_.ProbabilityTheory.iIndepFun.integral_sum_smul_comp_sum_of_hasLaw_bernoulliMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P) (f : ℝ → E) :
    ∫ ω, (∑ i, B i ω) • f (∑ i, B i ω) ∂P =
      ∑ i, (p i : ℝ) • ∫ ω, f (∑ j, B j ω - B i ω + 1) ∂P := by
  classical
  have herase (i : ι) (ω : Ω) : ∑ j, B j ω - B i ω = ∑ j ∈ Finset.univ.erase i, B j ω := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  -- only the values of `f` on `ℕ` matter, so `f` may be replaced by `x ↦ f ⌊x⌋₊`
  wlog hf : StronglyMeasurable f generalizing f with H
  · have h := H (fun x => f (⌊x⌋₊ : ℝ))
      ((StronglyMeasurable.of_discrete (f := fun k : ℕ => f k)).comp_measurable
        Nat.measurable_floor)
    convert h using 1
    · refine integral_congr_ae ((ae_exists_sum_eq_natCast hB Finset.univ).mono ?_)
      rintro ω ⟨k, -, hk⟩
      simp [hk]
    · refine Finset.sum_congr rfl fun i _ => congrArg _ (integral_congr_ae
        ((ae_exists_sum_eq_natCast hB (Finset.univ.erase i)).mono ?_))
      rintro ω ⟨k, -, hk⟩
      simp only [herase, hk, ← Nat.cast_add_one, Nat.floor_natCast]
  have hm (i : ι) : AEMeasurable (B i) P := (hB i).aemeasurable
  have hS : AEMeasurable (fun ω => ∑ i, B i ω) P := Finset.aemeasurable_fun_sum _ fun i _ => hm i
  have hbound : ∀ᵐ ω ∂P, ‖f (∑ i, B i ω)‖ ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1), ‖f k‖ := by
    filter_upwards [ae_exists_sum_eq_natCast hB Finset.univ] with ω ⟨k, hk, h⟩
    rw [h]
    exact Finset.single_le_sum (f := fun k : ℕ => ‖f k‖) (fun _ _ => norm_nonneg _) hk
  have hint (i : ι) : Integrable (fun ω => B i ω • f (∑ j, B j ω)) P :=
    ((hB i).integrable_fun_comp (f := id) (integrable_bernoulliMeasure _ _ _ _)).smul_bdd _
      (hf.aestronglyMeasurable.comp_aemeasurable hS) hbound
  simp_rw [Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- `Bᵢ` is independent of the sum of the others, and `Bᵢ f(S) = Bᵢ f(S - Bᵢ + 1)`
  have hind : IndepFun (B i) (fun ω => ∑ j, B j ω - B i ω) P := by
    simpa only [herase, Finset.sum_fn] using
      (hindep.indepFun_finsetSum_of_notMem₀ hm (Finset.notMem_erase i Finset.univ)).symm
  have hae : (fun ω => B i ω • f (∑ j, B j ω)) =ᵐ[P]
      fun ω => B i ω • f (∑ j, B j ω - B i ω + 1) := by
    filter_upwards [(hB i).ae_eq_or_eq_of_bernoulliMeasure] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [integral_congr_ae hae, ← integral_of_hasLaw_bernoulliMeasure (hB i)]
  exact hind.integral_fun_comp_smul_comp (f := id) (g := fun x => f (x + 1)) (hm i)
    (hS.sub (hm i)) aestronglyMeasurable_id
    (hf.comp_measurable (measurable_id.add_const 1)).aestronglyMeasurable

end TauCeti.Probability
