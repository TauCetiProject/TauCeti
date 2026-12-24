/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomRecursiveTree.Growth
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.GeneratingFunction

/-!
# The depth of the latest vertex of a random recursive tree

Under the growth law with parameters `(α, θ)` (`TauCeti.RandomRecursiveTree.History.FollowsGrowth`)
the depth of the vertex `n + 1` has the generating function
`z ∏_{j < n} (1 + (1 - α)(z - 1) / (j + 1 + θ))`. Equivalently, it is one plus a sum of
independent Bernoulli variables with success probabilities `(1 - α) / (j + 1 + θ)`, `j < n`:
its depth minus one has the Poisson-binomial law with these parameters. This is a statement about
the law of the depth at each fixed size; it is the input for the central limit theorem for the
depth, with centring and scale `(1 - α) log n` and `√((1 - α) log n)`.

The proof follows the weighted profile `Fₙ = ∑_{i ≤ n} wᵢ(n) z ^ depth i`, where `wᵢ(n)` is the
attachment weight of `i` at time `n`. Since the new vertex receives the weight `1 - α` at depth
one below its parent, and its parent gains `α`, one step of the growth multiplies the mean of `Fₙ`
by `1 + (α + (1 - α) z) / (n + θ)`, while the mean of `z ^ depth (n + 1)` is `z` times the mean
of `Fₙ / (n + θ)`.

## Main results

* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.integral_pow_depth_succ`: the generating
  function of the depth of the vertex `n + 1`.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.hasLaw_depth_succ_sub_one`: the depth of the
  vertex `n + 1`, minus one, has the Poisson-binomial law with success probabilities
  `(1 - α) / (j + 1 + θ)`, `j < n`.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), Proposition 10.5 and
  Remark 10.1, for uniform attachment.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval

namespace TauCeti.RandomRecursiveTree

namespace History

variable {α θ z : ℝ} {μ : Measure History} {n : ℕ}

/-! ### The weighted depth profile -/

/-- The weighted depth profile `∑ i ≤ n, wᵢ(n) z ^ depth i` at time `n`. -/
private noncomputable def profile (α θ z : ℝ) (h : History) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), h.weight α θ n i * z ^ h.depth i

/-- Step `n + 1` adds the weight `α` at the depth of the parent and the weight `1 - α` one level
below it. -/
private theorem profile_succ (h : History) (n : ℕ) :
    profile α θ z h (n + 1) = profile α θ z h n + (α + (1 - α) * z) * z ^ h.depth (h n) := by
  have hnew : h.weight α θ (n + 1) (n + 1) = 1 - α := by
    simp [weight_of_ne_zero _ _ _ _ n.succ_ne_zero, children_eq_zero_of_le]
  have hle : ((h n : ℕ)) ∈ range (n + 1) := mem_range.mpr (h n).isLt
  rw [profile, sum_range_succ, hnew, depth_succ]
  simp only [weight_succ, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, hle,
    ↓reduceIte, profile]
  ring

private theorem profile_one (h : History) : profile α θ z h 1 = θ + α + (1 - α) * z := by
  rw [← zero_add 1, profile_succ, Fin.fin_one_eq_zero (h 0)]
  simp [profile]
  ring

/-- Changing the entry `n` of a history does not change the depth of a label `i ≤ n`. -/
private theorem depth_update (h : History) (n : ℕ) (j : Fin (n + 1)) {i : ℕ} (hi : i ≤ n) :
    depth (update h n j) i = h.depth i :=
  dependsOn_depth i fun k hk ↦ update_of_ne (by grind) _ _

private theorem dependsOn_profile (α θ z : ℝ) (n : ℕ) :
    DependsOn (fun h : History ↦ profile α θ z h n) (Set.Iio n) := by
  intro g h hgh
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show weight α θ g n i = weight α θ h n i from dependsOn_weight α θ n i hgh,
    show depth g i = depth h i from dependsOn_depth i fun k hk ↦ hgh k (by grind)]

/-- From the first step on, averaging `z ^ depth i` over the chances of the labels `i` gives the
profile divided by `n + θ`. -/
private theorem sum_chance_mul_pow_depth (h : History) (hn : n ≠ 0) :
    ∑ i : Fin (n + 1), h.chance α θ n i * z ^ h.depth i = profile α θ z h n / (n + θ) := by
  simp only [chance_of_ne_zero _ _ _ hn, div_mul_eq_mul_div, ← sum_div, profile]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ h.weight α θ n i * z ^ h.depth i)]

/-- The mean profile grows by the factor `1 + (α + (1 - α) z) / (n + θ)` at step `n ≥ 1`. -/
private theorem FollowsGrowth.integral_profile_succ [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hn : n ≠ 0) :
    ∫ h, profile α θ z h (n + 1) ∂μ =
      (1 + (α + (1 - α) * z) / (n + θ)) * ∫ h, profile α θ z h n ∂μ := by
  have hθ := hμ.natCast_add_ne_zero hn
  rw [hμ.integral_eq_integral_sum_chance_mul (n := n) (dependsOn_profile α θ z (n + 1)),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  have key (i : Fin (n + 1)) : profile α θ z (update g n i) (n + 1) =
      profile α θ z g n + (α + (1 - α) * z) * z ^ g.depth i := by
    rw [profile_succ, update_self, depth_update _ _ _ (Nat.lt_succ_iff.mp i.isLt),
      show profile α θ z (update g n i) n = profile α θ z g n from
        dependsOn_profile α θ z n fun k hk ↦ update_of_ne (by grind) _ _]
  simp only [key, mul_add, sum_add_distrib, ← sum_mul, sum_chance _ g hθ,
    mul_left_comm _ (α + _), ← mul_sum, sum_chance_mul_pow_depth g hn]
  field_simp

/-- The mean profile at time `n ≥ 1`. -/
private theorem FollowsGrowth.integral_profile [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hn : n ≠ 0) :
    ∫ h, profile α θ z h n ∂μ =
      (n + θ) * ∏ j ∈ range n, (1 + (1 - α) * (z - 1) / ((j : ℝ) + 1 + θ)) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    have hθ' := hμ.natCast_add_ne_zero n.succ_ne_zero
    push_cast at hθ' ⊢
    rcases eq_or_ne n 0 with rfl | hn'
    · simp only [profile_one, integral_const, probReal_univ, smul_eq_mul, one_mul,
        range_one, prod_singleton, Nat.cast_zero, zero_add] at hθ' ⊢
      field_simp
      ring
    · rw [hμ.integral_profile_succ hn', ih hn', prod_range_succ]
      have hθ := hμ.natCast_add_ne_zero hn'
      field_simp
      ring

/-! ### The depth of the latest vertex -/

/-- **The depth generating function.** Under a growth law with parameters `(α, θ)`, the depth
of the vertex `n + 1` has generating function
`z ∏_{j < n} (1 + (1 - α)(z - 1) / (j + 1 + θ))`. -/
theorem FollowsGrowth.integral_pow_depth_succ [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (n : ℕ) (z : ℝ) :
    ∫ h, z ^ h.depth (n + 1) ∂μ =
      z * ∏ j ∈ range n, (1 + (1 - α) * (z - 1) / ((j : ℝ) + 1 + θ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Fin.fin_one_eq_zero]
  have hθ := hμ.natCast_add_ne_zero hn
  have hstep (g : History) :
      ∑ i : Fin (n + 1), g.chance α θ n i * z ^ depth (update g n i) (n + 1) =
        z * (profile α θ z g n / (n + θ)) := by
    simp only [depth_succ, update_self, pow_succ, ← sum_chance_mul_pow_depth g hn, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [depth_update _ _ _ (Nat.lt_succ_iff.mp i.isLt)]
    ring
  rw [hμ.integral_eq_integral_sum_chance_mul (n := n)
      fun g h hgh ↦ by simp only [dependsOn_depth (n + 1) hgh],
    integral_congr_ae (Filter.Eventually.of_forall hstep), integral_const_mul, integral_div,
    hμ.integral_profile hn]
  field_simp

/-- **The depth of the latest vertex is a Poisson-binomial count.** Under a growth law with
parameters `(α, θ)`, the depth of the vertex `n + 1`, minus one, has the Poisson-binomial law of
`n` independent trials with success probabilities `p j = (1 - α) / (j + 1 + θ)`. These numbers
lie in `[0, 1]`, so that such `p` exist, whenever `α ≤ 1` and `-α ≤ θ`; this includes every
parameter covered by `existsUnique_followsGrowth`. -/
theorem FollowsGrowth.hasLaw_depth_succ_sub_one [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) {p : Fin n → I}
    (hp : ∀ j, (p j : ℝ) = (1 - α) / ((j : ℝ) + 1 + θ)) :
    HasLaw (fun h : History ↦ h.depth (n + 1) - 1) (poissonBinomialMeasure p) μ := by
  have hd := measurable_depth (n + 1)
  -- the law of the depth is the Poisson-binomial law shifted by one
  have hlaw : μ.map (fun h : History ↦ h.depth (n + 1)) =
      (poissonBinomialMeasure p).map (· + 1) := by
    refine measure_eq_of_pgf_eqOn fun z _ ↦ ?_
    -- the generating function of the Poisson-binomial law, in integral form
    have hpb := pgf_poissonBinomialMeasure p z
    simp only [pgf_def, id_eq] at hpb
    rw [pgf_map hd.aemeasurable, pgf_map (by fun_prop), pgf_def, pgf_def,
      hμ.integral_pow_depth_succ]
    simp only [pow_succ, integral_mul_const]
    rw [hpb, mul_comm]
    simp only [hp]
    rw [Fin.prod_univ_eq_prod_range
      (fun j ↦ 1 - (1 - α) / ((j : ℝ) + 1 + θ) + (1 - α) / ((j : ℝ) + 1 + θ) * z)]
    exact congrArg (· * z) (prod_congr rfl fun j _ ↦ by ring)
  refine ⟨(hd.sub_const 1).aemeasurable, ?_⟩
  have hcomp := Measure.map_map (μ := μ) (g := fun k : ℕ ↦ k - 1) (by fun_prop) hd
  rw [Function.comp_def] at hcomp
  rw [← hcomp, hlaw, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

end History

end TauCeti.RandomRecursiveTree
