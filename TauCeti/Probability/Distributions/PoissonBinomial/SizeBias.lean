/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Support
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Moments.Variance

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

For `n` variables with the same success probability `p` the index `I` is uniform. The increment of
the coupling is `1 - B_I`. Its conditional mean given `S` is `1 - S / n`, with variance
`p (1 - p) / n`, and its second moment is `1 - p`.

## Main results

* `ProbabilityTheory.iIndepFun.integral_sum_smul_comp_sum_of_hasLaw_bernoulliMeasure`: the
  size-bias identity for a sum of independent Bernoulli variables.
* `ProbabilityTheory.iIndepFun.integral_sum_mul_comp_sum_prod_uniformOn_univ`: the size-bias
  identity for a common success probability, with a uniform index on the product space.
* `ProbabilityTheory.iIndepFun.variance_condExp_one_sub_eval_uniformOn_univ` and
  `TauCeti.Probability.integral_one_sub_eval_sq_prod_uniformOn_univ`: the variance of the
  conditional mean of the increment, and its second moment.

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

section UniformIndex

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : unitInterval}

/-- The mean of `h I` for an independent uniform index `I` is the average of the means of the
`h i`. -/
private theorem integral_eval_prod_uniformOn_univ [IsProbabilityMeasure P] {h : ι → Ω → ℝ}
    (hint : ∀ i, Integrable (h i) P) :
    ∫ z, h z.2 z.1 ∂P.prod (uniformOn (Set.univ : Set ι)) =
      (∑ i, ∫ ω, h i ω ∂P) / Fintype.card ι := by
  have hg : Integrable (fun z : Ω × ι => h z.2 z.1) (P.prod (uniformOn Set.univ)) :=
    memLp_one_iff_integrable.1 (memLp_eval_of_finite (h := fun i z => h i z.1)
      measurable_snd.aemeasurable fun i => memLp_one_iff_integrable.2 ((hint i).comp_fst _))
  rw [integral_prod_symm _ hg, integral_uniformOn_univ, smul_eq_mul, inv_mul_eq_div]

/-- **The size-bias coupling with a uniform index.** Let `S = ∑ᵢ Bᵢ` be a sum of independent
Bernoulli variables with the same success probability, and let `I` be a uniform index independent
of them. Then `S - B_I + 1` has the size-biased law of `S`: `E[S f(S)] = E S · E[f(S - B_I + 1)]`
for every bounded measurable `f`. -/
theorem _root_.ProbabilityTheory.iIndepFun.integral_sum_mul_comp_sum_prod_uniformOn_univ
    (hindep : iIndepFun B P) (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ z, (∑ i, B i z.1) * f (∑ i, B i z.1) ∂P.prod (uniformOn (Set.univ : Set ι)) =
      (∫ z, ∑ i, B i z.1 ∂P.prod (uniformOn (Set.univ : Set ι))) *
        ∫ z, f (∑ j, B j z.1 - B z.2 z.1 + 1) ∂P.prod (uniformOn (Set.univ : Set ι)) := by
  cases isEmpty_or_nonempty ι
  · simp [Measure.eq_zero_of_isEmpty]
  have := hindep.isProbabilityMeasure
  have hS : AEMeasurable (fun ω => ∑ i, B i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hB i).aemeasurable
  have hfst (g : Ω → ℝ) :
      ∫ z, g z.1 ∂P.prod (uniformOn (Set.univ : Set ι)) = ∫ ω, g ω ∂P := by
    simp [integral_fun_fst]
  have hmean : ∫ ω, ∑ i, B i ω ∂P = Fintype.card ι * p := by
    have hint (i : ι) : Integrable (B i) P :=
      (hB i).integrable_fun_comp (f := id) (integrable_bernoulliMeasure _ _ _ _)
    rw [integral_finsetSum _ fun i _ => hint i]
    simp [integral_of_hasLaw_bernoulliMeasure (hB _)]
  have hint (i : ι) : Integrable (fun ω => f (∑ j, B j ω - B i ω + 1)) P :=
    .of_bound (hf.comp_aemeasurable
      ((hS.sub (hB i).aemeasurable).add_const 1)).aestronglyMeasurable C (.of_forall fun _ => hC _)
  have h := hindep.integral_sum_smul_comp_sum_of_hasLaw_bernoulliMeasure hB f
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [hfst fun ω => (∑ i, B i ω) * f (∑ i, B i ω), hfst fun ω => ∑ i, B i ω, hmean, h,
    integral_eval_prod_uniformOn_univ hint]
  field_simp

/-- Let `S = ∑ᵢ Bᵢ` be a sum of `n` independent Bernoulli variables with success probability `p`,
and let `I` be a uniform index independent of them. The increment `1 - B_I` of the size-bias
coupling has conditional mean `1 - S / n` given `S`, and the variance of this conditional mean is
`p (1 - p) / n`. -/
theorem _root_.ProbabilityTheory.iIndepFun.variance_condExp_one_sub_eval_uniformOn_univ
    (hindep : iIndepFun B P) (hBm : ∀ i, Measurable (B i)) (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) :
    Var[(P.prod (uniformOn (Set.univ : Set ι)))[fun z => 1 - B z.2 z.1 |
        MeasurableSpace.comap (fun z : Ω × ι => ∑ i, B i z.1) inferInstance];
        P.prod (uniformOn (Set.univ : Set ι))] = p * (1 - p) / Fintype.card ι := by
  cases isEmpty_or_nonempty ι
  · simp [Measure.eq_zero_of_isEmpty]
  have := hindep.isProbabilityMeasure
  have hL (i : ι) : MemLp (B i) 2 P :=
    (hB i).memLp_comp (f := id) ((memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_bernoulliMeasure _ _ _ _))
  have hint (i : ι) : Integrable (B i) P := (hL i).integrable one_le_two
  have hBI : Integrable (fun z : Ω × ι => B z.2 z.1) (P.prod (uniformOn Set.univ)) :=
    memLp_one_iff_integrable.1 (memLp_eval_of_finite (h := fun i z => B i z.1)
      measurable_snd.aemeasurable fun i => memLp_one_iff_integrable.2 ((hint i).comp_fst _))
  have hle : MeasurableSpace.comap (fun z : Ω × ι => ∑ i, B i z.1) inferInstance ≤
      (inferInstance : MeasurableSpace (Ω × ι)) :=
    ((Finset.measurable_fun_sum _ fun i _ => hBm i).comp measurable_fst).comap_le
  have hcond : (P.prod (uniformOn (Set.univ : Set ι)))[fun z => 1 - B z.2 z.1 |
        MeasurableSpace.comap (fun z : Ω × ι => ∑ i, B i z.1) inferInstance]
      =ᵐ[P.prod (uniformOn Set.univ)] fun z => 1 - ∑ i, (Fintype.card ι : ℝ)⁻¹ * B i z.1 := by
    refine (condExp_sub (integrable_const 1) hBI _).trans ?_
    filter_upwards [condExp_eval_uniformOn_univ_ae_eq_sum_div_card hBm hint] with z hz
    rw [Pi.sub_apply, hz, condExp_const hle, ← Finset.mul_sum, inv_mul_eq_div]
  rw [variance_congr hcond, variance_const_sub
      ((Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hL i).aestronglyMeasurable.const_mul _).comp_fst),
    measurePreserving_fst.variance_fun_comp
      (f := fun ω => ∑ i, (Fintype.card ι : ℝ)⁻¹ * B i ω)
      (Finset.aemeasurable_fun_sum _ fun i _ => (hB i).aemeasurable.const_mul _),
    variance_weighted_coordinate_sum _ (fun i _ => hL i) fun i _ j _ hij => hindep.indepFun hij]
  simp only [variance_of_hasLaw_bernoulliMeasure (hB _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

omit [Fintype ι] in
/-- The increment `1 - B_I` of the size-bias coupling of a sum of Bernoulli variables with success
probability `p`, for an independent uniform index `I`, has second moment `1 - p`. The variables
`Bᵢ` need not be independent of each other. -/
theorem integral_one_sub_eval_sq_prod_uniformOn_univ [Finite ι] [Nonempty ι]
    [IsProbabilityMeasure P]
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) :
    ∫ z, (1 - B z.2 z.1) ^ 2 ∂P.prod (uniformOn (Set.univ : Set ι)) = (1 - p : ℝ) := by
  have := Fintype.ofFinite ι
  have hsq (i : ι) : ∫ ω, (1 - B i ω) ^ 2 ∂P = (1 - p : ℝ) := by
    have h := (hB i).integral_comp (f := fun x => (1 - x) ^ 2)
      (integrable_bernoulliMeasure _ _ _ _).aestronglyMeasurable
    rw [integral_bernoulliMeasure] at h
    simpa using h
  rw [integral_eval_prod_uniformOn_univ (h := fun i ω => (1 - B i ω) ^ 2) fun i =>
    (hB i).integrable_fun_comp (f := fun x => (1 - x) ^ 2) (integrable_bernoulliMeasure _ _ _ _)]
  simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end UniformIndex

end TauCeti.Probability
