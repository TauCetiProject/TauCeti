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
import TauCeti.Probability.Distributions.Uniform.Finite.RandomIndex
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Moments.Variance

/-!
# Size biasing a sum of independent Bernoulli variables

Let `B₁, …, Bₙ` be independent Bernoulli variables with success probabilities `pᵢ`, and let
`S = ∑ᵢ Bᵢ`, a Poisson-binomial count. For every function `f` on `ℝ` with values in a real normed
space,

  `E[S f(S)] = ∑ᵢ pᵢ E[f(S - Bᵢ + 1)]`.

No measurability of `f` is needed, since almost surely only its values at `0, …, n` matter.

So when the mean `∑ⱼ pⱼ` is positive, the size-biased law of `S`, the law with density proportional
to the count, is realized by choosing an index `i` with probability `pᵢ / ∑ⱼ pⱼ`, independently of
the variables, and replacing `Bᵢ` by `1`. This is the coupling behind the normal approximation
`TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_le_sqrt_add`.

For `n` variables with the same success probability `p` the identity reads
`E[S f(S)] = E S · E[f(S - B_I + 1)]`, with a uniform index `I` independent of the variables. It
holds for all `n` and `p`; when `n p > 0`, dividing by the mean `n p` gives the size-biased law of
`S`, and `1 - B_I` is the increment of the coupling. Whatever the mean, the conditional mean of
`1 - B_I` given `S` has variance `p (1 - p) / n` for pairwise independent variables, and the second
moment of `1 - B_I` is `1 - p` without any independence.

## Main results

* `ProbabilityTheory.iIndepFun.integral_sum_smul_comp_sum_of_hasLaw_bernoulliMeasure`: the
  size-bias identity for a sum of independent Bernoulli variables.
* `TauCeti.Probability.integral_sum_of_hasLaw_bernoulliMeasure`: the mean of the sum.
* `ProbabilityTheory.iIndepFun.integral_sum_smul_comp_sum_prod_uniformOn_univ`: the size-bias
  identity for a common success probability, with a uniform index on the product space.
* `TauCeti.Probability.variance_condExp_one_sub_eval_prod_uniformOn_univ` and
  `TauCeti.Probability.integral_one_sub_eval_sq_prod_uniformOn_univ`: the variance of the
  conditional mean of `1 - B_I` given `S`, and the second moment of `1 - B_I`.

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

/-- The mean of a sum of Bernoulli variables is the sum of the success probabilities. The variables
need not be independent. -/
theorem integral_sum_of_hasLaw_bernoulliMeasure (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P) :
    ∫ ω, ∑ i, B i ω ∂P = ∑ i, (p i : ℝ) := by
  rw [integral_finsetSum _ fun i _ =>
    memLp_one_iff_integrable.1 ((hB i).memLp_bernoulliMeasure 1)]
  exact Finset.sum_congr rfl fun i _ => integral_of_hasLaw_bernoulliMeasure (hB i)

omit [Fintype ι] in
/-- Every function of a partial sum of Bernoulli variables is integrable, since the sum takes
finitely many values. -/
private theorem integrable_comp_sum [Finite ι] [IsFiniteMeasure P] {E : Type*}
    [NormedAddCommGroup E] (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P) (s : Finset ι) (f : ℝ → E) :
    Integrable (fun ω => f (∑ i ∈ s, B i ω)) P := by
  have := Fintype.ofFinite ι
  have hs : AEMeasurable (fun ω => ∑ i ∈ s, B i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hB i).aemeasurable
  set S : Set ℝ := (fun k : ℕ => (k : ℝ)) '' Finset.range (Fintype.card ι + 1)
  have hSfin : S.Finite := (Finset.finite_toSet _).image _
  have hSae : ∀ᵐ x ∂P.map fun ω => ∑ i ∈ s, B i ω, x ∈ S :=
    (ae_map_iff hs hSfin.measurableSet).2 <| (ae_exists_sum_eq_natCast hB s).mono
      fun ω ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩
  have hf : Integrable f (P.map fun ω => ∑ i ∈ s, B i ω) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hSae]
    exact IntegrableOn.of_finite hSfin
  exact hf.comp_aemeasurable hs

section UniformIndex

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : unitInterval}

/-- **Size biasing with a uniform index.** Let `S = ∑ᵢ Bᵢ` be a sum of independent Bernoulli
variables with the same success probability, and let `I` be a uniform index independent of them.
Then `E[S f(S)] = E S · E[f(S - B_I + 1)]` for every function `f` with values in a real normed
space. If the success probability is positive and there is at least one variable, then `E S > 0`,
and the identity says that `S - B_I + 1` has the size-biased law of `S`. If `E S = 0`, both sides
vanish and `S` has no size-biased law. -/
theorem _root_.ProbabilityTheory.iIndepFun.integral_sum_smul_comp_sum_prod_uniformOn_univ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) (f : ℝ → E) :
    ∫ z, (∑ i, B i z.1) • f (∑ i, B i z.1) ∂P.prod (uniformOn (Set.univ : Set ι)) =
      (∫ z, ∑ i, B i z.1 ∂P.prod (uniformOn (Set.univ : Set ι))) •
        ∫ z, f (∑ j, B j z.1 - B z.2 z.1 + 1) ∂P.prod (uniformOn (Set.univ : Set ι)) := by
  classical
  cases isEmpty_or_nonempty ι
  · simp [Measure.eq_zero_of_isEmpty]
  have := hindep.isProbabilityMeasure
  have hint (i : ι) : Integrable (fun ω => f (∑ j, B j ω - B i ω + 1)) P := by
    simpa only [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right] using
      integrable_comp_sum hB (Finset.univ.erase i) fun x => f (x + 1)
  rw [integral_fun_fst (fun ω => (∑ i, B i ω) • f (∑ i, B i ω)),
    integral_fun_fst (fun ω => ∑ i, B i ω), integral_sum_of_hasLaw_bernoulliMeasure hB,
    hindep.integral_sum_smul_comp_sum_of_hasLaw_bernoulliMeasure hB f,
    integral_eval_prod_uniformOn_univ hint, ← Finset.smul_sum]
  simp only [probReal_univ, one_smul, smul_smul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  congr 1
  field_simp

/-- Let `S = ∑ᵢ Bᵢ` be a sum of `n` pairwise independent Bernoulli variables with success
probability `p`, and let `I` be a uniform index independent of them. Given `S`, the variable
`1 - B_I` has conditional mean `1 - S / n`, and the variance of this conditional mean is
`p (1 - p) / n`. If the `Bᵢ` are mutually independent and `n p > 0`, then `1 - B_I` is the increment
of the size-bias coupling of `S`. -/
theorem variance_condExp_one_sub_eval_prod_uniformOn_univ
    (hindep : Pairwise fun i j => IndepFun (B i) (B j) P) (hBm : ∀ i, Measurable (B i))
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) :
    Var[(P.prod (uniformOn (Set.univ : Set ι)))[fun z => 1 - B z.2 z.1 |
        MeasurableSpace.comap (fun z : Ω × ι => ∑ i, B i z.1) inferInstance];
        P.prod (uniformOn (Set.univ : Set ι))] = p * (1 - p) / Fintype.card ι := by
  cases isEmpty_or_nonempty ι
  · simp [Measure.eq_zero_of_isEmpty]
  have := (hB (Classical.arbitrary ι)).isProbabilityMeasure
  have hL (i : ι) : MemLp (B i) 2 P := (hB i).memLp_bernoulliMeasure 2
  have hint (i : ι) : Integrable (B i) P := (hL i).integrable one_le_two
  have hle : MeasurableSpace.comap (fun z : Ω × ι => ∑ i, B i z.1) inferInstance ≤
      (inferInstance : MeasurableSpace (Ω × ι)) :=
    ((Finset.measurable_fun_sum _ fun i _ => hBm i).comp measurable_fst).comap_le
  have hcond : (P.prod (uniformOn (Set.univ : Set ι)))[fun z => 1 - B z.2 z.1 |
        MeasurableSpace.comap (fun z : Ω × ι => ∑ i, B i z.1) inferInstance]
      =ᵐ[P.prod (uniformOn Set.univ)] fun z => 1 - ∑ i, (Fintype.card ι : ℝ)⁻¹ * B i z.1 := by
    refine (condExp_sub (integrable_const 1) (integrable_eval_prod_uniformOn_univ hint) _).trans ?_
    filter_upwards [condExp_eval_uniformOn_univ_ae_eq_sum_div_card hBm hint] with z hz
    rw [Pi.sub_apply, hz, condExp_const hle, ← Finset.mul_sum, inv_mul_eq_div]
  rw [variance_congr hcond, variance_const_sub
      ((Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hL i).aestronglyMeasurable.const_mul _).comp_fst),
    measurePreserving_fst.variance_fun_comp
      (f := fun ω => ∑ i, (Fintype.card ι : ℝ)⁻¹ * B i ω)
      (Finset.aemeasurable_fun_sum _ fun i _ => (hB i).aemeasurable.const_mul _),
    variance_weighted_coordinate_sum _ (fun i _ => hL i) fun i _ j _ hij => hindep hij]
  simp only [variance_of_hasLaw_bernoulliMeasure (hB _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

omit [Fintype ι] in
/-- Let the `Bᵢ` be finitely many Bernoulli variables with success probability `p`, not necessarily
independent, and let `I` be a uniform index independent of them. Then `E(1 - B_I)² = 1 - p`. If the
`Bᵢ` are independent and `p > 0`, then `1 - B_I` is the increment of the size-bias coupling of their
sum. -/
theorem integral_one_sub_eval_sq_prod_uniformOn_univ [Finite ι] [Nonempty ι]
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) :
    ∫ z, (1 - B z.2 z.1) ^ 2 ∂P.prod (uniformOn (Set.univ : Set ι)) = (1 - p : ℝ) := by
  have := Fintype.ofFinite ι
  have := (hB (Classical.arbitrary ι)).isProbabilityMeasure
  rw [integral_eval_prod_uniformOn_univ (h := fun i ω => (1 - B i ω) ^ 2) fun i =>
    ((memLp_const 1).sub ((hB i).memLp_bernoulliMeasure 2)).integrable_sq]
  simp only [(hB _).integral_one_sub_sq_bernoulliMeasure, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, smul_eq_mul]
  field_simp

end UniformIndex

end TauCeti.Probability
