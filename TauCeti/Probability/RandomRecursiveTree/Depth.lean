/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.RandomRecursiveTree.Growth
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Cdf
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.GeneratingFunction
import TauCeti.Probability.HasLaw

/-!
# Vertex depths in random recursive trees with affine attachment

Under `FollowsGrowth μ α θ` on `TauCeti.RandomRecursiveTree.History`, the depth `h.depth i` is the
graph distance from `i` to the root. The weighted profile `F_n(z) = ∑_{i ≤ n} w_i(n) z^{H_i}`
satisfies a linear expectation recurrence yielding `depth_pgf`:
`E[z^{H_{n + 1}}] = z ∏_{j < n} (1 + (1 - α) (z - 1) / (j + 1 + θ))`.
Comparing generating functions identifies `h.depth (n + 1)` in law with one plus a sum of `n`
independent Bernoulli variables of parameters `(1 - α) / (j + 1 + θ)`, giving exact mean and
variance formulas, `(1 - α) log (n + 1) + O(1)` asymptotics, and (for `α < 1`) central limit
theorems for the latest vertex (via Lindeberg--Feller) and a uniformly sampled vertex.

## Main definitions

* `TauCeti.RandomRecursiveTree.History.depthProb`: `(1 - α) / (j + 1 + θ)` clamped to `[0, 1]`.
* `TauCeti.RandomRecursiveTree.History.depthBernoulliMeasure`: product of `n` independent
  Bernoulli laws with parameters `depthProb α θ j`.
* `TauCeti.RandomRecursiveTree.History.standardized`: depth centered by `(1 - α) log n` and scaled
  by `√((1 - α) log n)`.

## Main results

* `TauCeti.RandomRecursiveTree.History.depth_pgf`: probability-generating function of `H_{n + 1}`.
* `TauCeti.RandomRecursiveTree.History.identDistrib_depth_succ`: Poisson-binomial law of `H_{n+1}`.
* `TauCeti.RandomRecursiveTree.History.integral_depth_succ`,
  `TauCeti.RandomRecursiveTree.History.variance_depth_succ`,
  `TauCeti.RandomRecursiveTree.History.exists_tendsto_integral_depth_sub_log`,
  `TauCeti.RandomRecursiveTree.History.exists_tendsto_variance_depth_sub_log`: exact formulas and
  logarithmic asymptotics for the mean and variance.
* `TauCeti.RandomRecursiveTree.History.depth_clt_latest`,
  `TauCeti.RandomRecursiveTree.History.depth_clt_uniform`,
  `TauCeti.RandomRecursiveTree.History.depth_clt`: central limit theorems for the latest and
  uniformly sampled vertices.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), Chapter X, Proposition 10.5
  and Remark 10.1.
* M. Drmota, *Random Trees. An Interplay between Combinatorics and Probability*, Springer, 2009,
  Chapter 6.
-/

public section

noncomputable section

open Finset Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace TauCeti.RandomRecursiveTree

namespace History

variable {α θ : ℝ} {μ : Measure History}

/-! ### Finite-prefix integration and parameter constraints -/

private def prefixOf (n : ℕ) (h : History) : (k : Fin n) → Fin (k.val + 1) := fun k ↦ h k.val

private def extendPrefix (n : ℕ) (y : (k : Fin n) → Fin (k.val + 1)) : History :=
  fun k ↦ if hk : k < n then y ⟨k, hk⟩ else 0

private theorem stem_extendPrefix (n : ℕ) (y : (k : Fin n) → Fin (k.val + 1)) :
    stem n (extendPrefix n y) = {h : History | prefixOf n h = y} := by
  ext h; simp only [mem_stem, Set.mem_ofPred_eq, funext_iff, prefixOf, extendPrefix]
  exact ⟨fun hh k ↦ by simpa [k.isLt] using hh k.val k.isLt,
    fun hh k hk ↦ by simpa [hk] using hh ⟨k, hk⟩⟩

private theorem measurable_prefixOf (n : ℕ) : Measurable (prefixOf n) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val

private theorem integrable_of_dependsOn [IsFiniteMeasure μ] {n : ℕ} {f : History → ℝ}
    (hf : DependsOn f (Set.Iio n)) : Integrable f μ := by
  have hcomp : f = (fun y ↦ f (extendPrefix n y)) ∘ prefixOf n := funext fun h ↦
    hf fun k hk ↦ by simp [extendPrefix, prefixOf, Set.mem_Iio.mp hk]
  rw [hcomp]
  exact (integrable_map_measure .of_discrete (measurable_prefixOf n).aemeasurable).mp .of_finite

private theorem integral_of_dependsOn [IsFiniteMeasure μ] {n : ℕ} {f : History → ℝ}
    (hf : DependsOn f (Set.Iio n)) :
    ∫ h, f h ∂μ = ∑ y : (k : Fin n) → Fin (k.val + 1),
      μ.real (stem n (extendPrefix n y)) * f (extendPrefix n y) := by
  have hcomp : f = fun h ↦ f (extendPrefix n (prefixOf n h)) := funext fun h ↦
    hf fun k hk ↦ by simp [extendPrefix, prefixOf, Set.mem_Iio.mp hk]
  conv_lhs => rw [hcomp]; dsimp only
  rw [← integral_map (f := fun y ↦ f (extendPrefix n y))
    (measurable_prefixOf n).aemeasurable .of_discrete, integral_fintype .of_finite]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply (measurable_prefixOf n)
    (measurableSet_singleton y), ← measureReal_def]
  exact congrArg (· * _) (congrArg μ.real (stem_extendPrefix n y).symm)

private theorem sum_measureReal_stem [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ y : (k : Fin n) → Fin (k.val + 1), μ.real (stem n (extendPrefix n y)) = 1 := by
  simpa using (integral_of_dependsOn (μ := μ) (n := n) (f := fun _ ↦ (1 : ℝ)) fun _ _ _ ↦ rfl).symm

/-- Under a growth law, integrating a function of the first `n + 1` entries averages the `n`-th
step against `h.chance α θ n`. -/
theorem FollowsGrowth.integral_dependsOn_succ [IsFiniteMeasure μ] (hg : FollowsGrowth μ α θ)
    {n : ℕ} {φ : History → Fin (n + 1) → ℝ}
    (hφ : ∀ i, DependsOn (fun h ↦ φ h i) (Set.Iio n)) :
    ∫ h, φ h (h n) ∂μ = ∫ h, (∑ i : Fin (n + 1), h.chance α θ n i * φ h i) ∂μ := by
  have hdepL : DependsOn (fun h : History ↦ φ h (h n)) (Set.Iio (n + 1)) := fun g h hgh ↦ by
    dsimp only; rw [hgh n (Nat.lt_succ_self n)]
    exact hφ (h n) fun k hk ↦ hgh k (lt_trans hk (Nat.lt_succ_self n))
  have hdepR : DependsOn (fun h : History ↦ ∑ i : Fin (n + 1), h.chance α θ n i * φ h i)
      (Set.Iio n) := fun g h hgh ↦ sum_congr rfl fun i _ ↦ by
    rw [show chance α θ g n i = chance α θ h n i from dependsOn_chance α θ n i hgh,
      show φ g i = φ h i from hφ i hgh]
  let e : ((k : Fin (n + 1)) → Fin (k.val + 1)) ≃
      (((k : Fin n) → Fin (k.val + 1)) × Fin (n + 1)) :=
    ⟨fun y ↦ (fun k ↦ y k.castSucc, y (Fin.last n)), fun p ↦ Fin.lastCases p.snd p.fst,
     fun y ↦ funext fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k,
     fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)⟩
  rw [integral_of_dependsOn hdepL, integral_of_dependsOn hdepR, ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ by
    rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    set g := extendPrefix (n + 1) (e.symm (y, i))
    have hgn : g n = i := by
      simp only [g, extendPrefix, Nat.lt_succ_self, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
      exact Fin.lastCases_last
    have hgy : ∀ k ∈ Set.Iio n, g k = extendPrefix n y k := fun k hk ↦ by
      simp only [g, extendPrefix, Set.mem_Iio.mp hk, Nat.lt_succ_of_lt (Set.mem_Iio.mp hk),
        ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
      exact Fin.lastCases_castSucc (⟨k, Set.mem_Iio.mp hk⟩ : Fin n)
    rw [followsGrowth_iff.mp hg n g,
      show stem n g = stem n (extendPrefix n y) by
        ext h; simp only [mem_stem]; exact forall₂_congr fun k hk ↦ by rw [hgy k hk],
      hgn, show chance α θ g n i = chance α θ (extendPrefix n y) n i from
        dependsOn_chance α θ n i hgy,
      show φ g i = φ (extendPrefix n y) i from hφ i hgy, mul_assoc]

/-- Under a probability measure following the growth law, `n + θ ≠ 0` for all `n ≥ 1`. -/
theorem FollowsGrowth.add_theta_ne_zero [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ)
    {n : ℕ} (hn : n ≠ 0) : (n : ℝ) + θ ≠ 0 := by
  intro h0
  have hzero (h : History) : μ.real (stem (n + 1) h) = 0 := by
    rw [followsGrowth_iff.mp hg n h, chance_of_ne_zero _ _ _ hn, h0, div_zero, mul_zero]
  have hsum := sum_measureReal_stem (μ := μ) (n + 1)
  simp only [hzero, sum_const_zero] at hsum; exact zero_ne_one hsum

/-- Vertex `2` has depth `2` (attaches to vertex `1`) with probability `(1 - α) / (1 + θ)`. -/
theorem measureReal_depth_two_eq_two [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) :
    μ.real {h : History | h.depth 2 = 2} = (1 - α) / (1 + θ) := by
  let h₁ : History := Function.update (fun _ ↦ 0) 1 ⟨1, by omega⟩
  have hset : {h : History | h.depth 2 = 2} = stem 2 h₁ := by
    ext h; simp only [Set.mem_ofPred_eq, mem_stem, h₁]
    refine ⟨fun hd k hk ↦ ?_,
      fun hs ↦ by simp [show h 1 = ⟨1, by omega⟩ by simpa using hs 1 (by omega)]⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm
    · simp only [Function.update_self]; have hlt := (h 1).isLt
      rcases (by omega : (h 1).val = 0 ∨ (h 1).val = 1) with hv | hv
      · simp [hv] at hd
      · exact Fin.ext hv
  rw [hset, followsGrowth_iff.mp hg 1 h₁, stem_one, probReal_univ, one_mul,
    chance_of_ne_zero _ _ _ one_ne_zero]
  simp only [h₁, Function.update_self, Nat.cast_one]
  rw [weight_of_ne_zero _ _ _ _ one_ne_zero, children_eq_zero_of_le _ le_rfl]; simp

/-- Any probability measure following the growth law satisfies `α ≤ 1`. -/
theorem FollowsGrowth.le_one [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) : α ≤ 1 := by
  by_contra hlt; push Not at hlt
  set m : ℕ := Nat.floor (max 0 (-θ)) + 1
  have hmθ : 0 < (m : ℝ) + θ := by
    linarith [le_max_right (0 : ℝ) (-θ), show max 0 (-θ) < (m : ℝ) by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max (0 : ℝ) (-θ))]
  obtain ⟨y, hy⟩ : ∃ y : (k : Fin m) → Fin (k.val + 1), 0 < μ.real (stem m (extendPrefix m y)) := by
    by_contra! hle; linarith [sum_measureReal_stem (μ := μ) m ▸ sum_nonpos fun y _ ↦ hle y]
  let h' : History := Function.update (extendPrefix m y) m (Fin.last m)
  have hstem : stem m h' = stem m (extendPrefix m y) := by
    ext g; simp only [mem_stem]; exact forall₂_congr fun k hk ↦ by simp [h', ne_of_lt hk]
  have hneg : h'.chance α θ m (h' m) < 0 := by
    rw [chance_of_ne_zero _ _ _ (Nat.succ_ne_zero _)]
    simp only [h', Function.update_self, Fin.val_last]
    rw [weight_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _), children_eq_zero_of_le _ le_rfl]
    simp only [Nat.cast_zero, mul_zero, add_zero]; exact div_neg_of_neg_of_pos (by linarith) hmθ
  exact not_lt.mpr measureReal_nonneg <| by
    rw [followsGrowth_iff.mp hg m h', hstem]; exact mul_neg_of_pos_of_neg hy hneg

/-- Under a probability measure following the growth law with `α < 1`, we have `-1 < θ`. -/
theorem FollowsGrowth.neg_one_lt_theta [IsProbabilityMeasure μ] (hα₁ : α < 1)
    (hg : FollowsGrowth μ α θ) : -1 < θ := by
  have hne : (1 : ℝ) + θ ≠ 0 := by simpa using hg.add_theta_ne_zero one_ne_zero
  have hnn : 0 ≤ (1 - α) / (1 + θ) := measureReal_depth_two_eq_two hg ▸ measureReal_nonneg
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (div_neg_of_pos_of_neg (by linarith) hlt) (not_lt.mpr hnn)
  · linarith

/-- Under a probability measure following the growth law with `α < 1`, we have `-α ≤ θ`. -/
theorem FollowsGrowth.neg_le_theta [IsProbabilityMeasure μ] (hα₁ : α < 1)
    (hg : FollowsGrowth μ α θ) : -α ≤ θ := by
  have hθ₁ : 0 < 1 + θ := by linarith [hg.neg_one_lt_theta hα₁]
  have hnn : 0 ≤ (θ + α) / (1 + θ) := by
    have h := followsGrowth_iff.mp hg 1 (fun _ ↦ 0)
    rw [stem_one, probReal_univ, one_mul,
      show chance α θ (fun _ ↦ 0) 1 0 = (θ + α) / (1 + θ) from chance_one_root _ _ _] at h
    exact h ▸ measureReal_nonneg
  linarith [show 0 ≤ θ + α by simpa [div_mul_cancel₀ _ hθ₁.ne'] using mul_nonneg hnn hθ₁.le]

/-- Under any probability measure following the growth law, `(1 - α) / (j + 1 + θ) ∈ [0, 1]`. -/
theorem FollowsGrowth.depthProb_mem_Icc [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ)
    (j : ℕ) : (1 - α) / ((j : ℝ) + 1 + θ) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hg.le_one.eq_or_lt with rfl | hα₁
  · simp
  · have hθ₁ := hg.neg_one_lt_theta hα₁; have hθ := hg.neg_le_theta hα₁
    have hden : 0 < (j : ℝ) + 1 + θ := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨div_nonneg (by linarith) hden.le,
      (div_le_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩

/-! ### Weighted profile and exact probability-generating function -/

private def weightedProfile (α θ : ℝ) (n : ℕ) (z : ℝ) (h : History) : ℝ :=
  ∑ i ∈ range (n + 1), h.weight α θ n i * z ^ h.depth i

private theorem dependsOn_weightedProfile (α θ : ℝ) (n : ℕ) (z : ℝ) :
    DependsOn (weightedProfile α θ n z) (Set.Iio n) := fun g h hgh ↦
  sum_congr rfl fun i hi ↦ by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hdi : depth g i = depth h i := dependsOn_depth i fun k hk ↦
      hgh k (Set.mem_Iio.mpr (lt_of_lt_of_le (Set.mem_Iio.mp hk) hi'))
    rw [show weight α θ g n i = weight α θ h n i from dependsOn_weight α θ n i hgh, hdi]

private theorem weightedProfile_one (α θ z : ℝ) (h : History) :
    weightedProfile α θ 1 z h = (1 + θ) + (1 - α) * (z - 1) := by
  simp [weightedProfile, sum_range_succ, weight_of_ne_zero _ _ _ _ one_ne_zero, children_succ]; ring

private theorem weight_succ (α θ : ℝ) (h : History) (n i : ℕ) :
    h.weight α θ (n + 1) i = h.weight α θ n i + if (h n : ℕ) = i then α else 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [weight_zero_right, children_succ]; split_ifs <;> push_cast <;> ring
  · simp only [weight_of_ne_zero _ _ _ _ hi, children_succ]; split_ifs <;> push_cast <;> ring

private theorem weightedProfile_succ (α θ : ℝ) (n : ℕ) (z : ℝ) (h : History) :
    weightedProfile α θ (n + 1) z h =
      weightedProfile α θ n z h + (α + (1 - α) * z) * z ^ h.depth (h n) := by
  rw [weightedProfile, sum_range_succ, weight_of_ne_zero _ _ _ _ (Nat.succ_ne_zero n),
    children_eq_zero_of_le _ le_rfl, depth_succ, pow_succ']
  have hprev : ∑ i ∈ range (n + 1), h.weight α θ (n + 1) i * z ^ h.depth i =
      weightedProfile α θ n z h + α * z ^ h.depth (h n) := by
    simp_rw [weight_succ, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [← weightedProfile, sum_ite_eq (range (n + 1)) (h n : ℕ)]; simp [mem_range, (h n).isLt]
  rw [hprev]; simp only [Nat.cast_zero, mul_zero, add_zero]; ring

private theorem integral_pow_depth_parent [IsFiniteMeasure μ] (hg : FollowsGrowth μ α θ)
    {n : ℕ} (hn : n ≠ 0) (z : ℝ) :
    ∫ h, z ^ h.depth (h n) ∂μ = (1 / ((n : ℝ) + θ)) * ∫ h, weightedProfile α θ n z h ∂μ := by
  have hφ (i : Fin (n + 1)) : DependsOn (fun h : History ↦ z ^ h.depth i.val) (Set.Iio n) :=
    fun g h hgh ↦ by
      dsimp only; rw [show depth g i.val = depth h i.val from dependsOn_depth i.val fun j hj ↦
        hgh j (Set.mem_Iio.mpr (lt_of_lt_of_le (Set.mem_Iio.mp hj) (Nat.lt_succ_iff.mp i.isLt)))]
  rw [hg.integral_dependsOn_succ hφ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  simp_rw [chance_of_ne_zero _ _ _ hn, weightedProfile,
    Fin.sum_univ_eq_sum_range (fun i ↦ h.weight α θ n i / ((n : ℝ) + θ) * z ^ h.depth i), mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem integral_weightedProfile_step [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ)
    {k : ℕ} (hk0 : k ≠ 0) (z : ℝ) :
    ∫ h, weightedProfile α θ (k + 1) z h ∂μ =
      (((k : ℝ) + 1 + θ) + (1 - α) * (z - 1)) / ((k : ℝ) + θ) *
        ∫ h, weightedProfile α θ k z h ∂μ := by
  have hdep2 : DependsOn (fun h : History ↦ (α + (1 - α) * z) * z ^ h.depth (h k))
      (Set.Iio (k + 1)) := fun g h hgh ↦ by
    dsimp only; rw [hgh k (Set.mem_Iio.mpr (Nat.lt_succ_self k)),
      show depth g (h k) = depth h (h k) from dependsOn_depth (h k) fun j hj ↦
        hgh j (Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp hj) (h k).isLt))]
  simp_rw [weightedProfile_succ]
  rw [integral_add (integrable_of_dependsOn (dependsOn_weightedProfile α θ k z))
      (integrable_of_dependsOn hdep2),
    integral_const_mul, integral_pow_depth_parent hg hk0 z]
  field_simp [hg.add_theta_ne_zero hk0]; ring

private theorem integral_weightedProfile_succ [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ)
    (m : ℕ) (z : ℝ) :
    ∫ h, weightedProfile α θ (m + 1) z h ∂μ =
      ((m + 1 : ℝ) + θ) * ∏ j ∈ range (m + 1), (1 + (1 - α) * (z - 1) / ((j : ℝ) + 1 + θ)) := by
  induction m with
  | zero =>
    have hne : (1 : ℝ) + θ ≠ 0 := by simpa using hg.add_theta_ne_zero one_ne_zero
    simp_rw [zero_add, weightedProfile_one]
    rw [integral_const, probReal_univ, one_smul, prod_range_one]
    simp only [Nat.cast_zero, zero_add]; field_simp [hne]
  | succ m ih =>
    have hkθ : ((m + 1 : ℕ) : ℝ) + θ ≠ 0 := hg.add_theta_ne_zero (Nat.succ_ne_zero m)
    have hk1θ : ((m + 2 : ℕ) : ℝ) + θ ≠ 0 := hg.add_theta_ne_zero (Nat.succ_ne_zero (m + 1))
    rw [integral_weightedProfile_step hg (Nat.succ_ne_zero m) z, ih, prod_range_succ (n := m + 1)]
    simp only [Nat.cast_succ] at hkθ hk1θ ⊢; field_simp [hkθ, hk1θ]

/-- **Probability-generating function of vertex depth.** Under a growth law `FollowsGrowth μ α θ`,
the depth of vertex `n + 1` has generating function
`z ∏_{j < n} (1 + (1 - α) (z - 1) / (j + 1 + θ))`. -/
theorem depth_pgf [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) (n : ℕ) (z : ℝ) :
    (∫ h, z ^ h.depth (n + 1) ∂μ) =
      z * ∏ j ∈ range n, (1 + (1 - α) * (z - 1) / ((j : ℝ) + 1 + θ)) := by
  rcases n with _ | m
  · simp
  · have hmθ : ((m + 1 : ℕ) : ℝ) + θ ≠ 0 := hg.add_theta_ne_zero (Nat.succ_ne_zero m)
    simp_rw [depth_succ, pow_succ']
    rw [integral_const_mul, integral_pow_depth_parent hg (Nat.succ_ne_zero m) z,
      integral_weightedProfile_succ hg m z]
    simp only [Nat.cast_succ] at hmθ ⊢; field_simp [hmθ]

/-! ### Sum of independent Bernoullis, exact mean, and exact variance -/

/-- The `j`-th Bernoulli success probability `(1 - α) / (j + 1 + θ)` clamped to `[0, 1]`. -/
def depthProb (α θ : ℝ) (j : ℕ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one ((1 - α) / ((j : ℝ) + 1 + θ))

/-- Under a growth law, `depthProb α θ j` equals `(1 - α) / (j + 1 + θ)` without clamping. -/
theorem coe_depthProb [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) (j : ℕ) :
    (depthProb α θ j : ℝ) = (1 - α) / ((j : ℝ) + 1 + θ) := by
  have hmem := hg.depthProb_mem_Icc j
  simp only [depthProb, Set.coe_projIcc, min_eq_right hmem.right, max_eq_right hmem.left]

/-- The product of `n` independent natural-valued Bernoulli laws with parameters
`depthProb α θ j`. -/
def depthBernoulliMeasure (α θ : ℝ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi fun j : Fin n ↦ bernoulliMeasure (1 : ℕ) 0 (depthProb α θ j.val)

instance instIsProbabilityMeasureDepthBernoulliMeasure (α θ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (depthBernoulliMeasure α θ n) := by
  unfold depthBernoulliMeasure; infer_instance

private theorem hasLaw_cast_eval_depthBernoulli (α θ : ℝ) (n : ℕ) (j : Fin n) :
    HasLaw (fun x : Fin n → ℕ ↦ (x j : ℝ))
      (bernoulliMeasure (1 : ℝ) 0 (depthProb α θ j.val)) (depthBernoulliMeasure α θ n) :=
  TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun j : Fin n ↦ depthProb α θ j.val) j

private theorem iIndepFun_cast_eval_depthBernoulli (α θ : ℝ) (n : ℕ) :
    iIndepFun (fun (j : Fin n) (x : Fin n → ℕ) ↦ (x j : ℝ)) (depthBernoulliMeasure α θ n) :=
  iIndepFun_pi (μ := fun j : Fin n ↦ bernoulliMeasure (1 : ℕ) 0 (depthProb α θ j.val))
    (X := fun _ (k : ℕ) ↦ (k : ℝ)) (fun _ ↦ Measurable.of_discrete.aemeasurable)

private theorem ae_bernoulliMeasure_eq_one_or_zero (p : Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂bernoulliMeasure (1 : ℝ) 0 p, x = 1 ∨ x = 0 := by
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p
    ((measurableSet_singleton 1).union (measurableSet_singleton 0)).compl (by simp) (by simp)

private theorem pgf_depthBernoulliMeasure [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ)
    (n : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf (fun x : Fin n → ℕ ↦ 1 + ∑ j : Fin n, x j)
      (depthBernoulliMeasure α θ n) z =
      z * ∏ j ∈ range n, (1 + (1 - α) * (z - 1) / ((j : ℝ) + 1 + θ)) := by
  have hind : iIndepFun (fun (j : Fin n) (x : Fin n → ℕ) ↦ x j) (depthBernoulliMeasure α θ n) :=
    iIndepFun_pi (μ := fun j : Fin n ↦ bernoulliMeasure (1 : ℕ) 0 (depthProb α θ j.val))
      (X := fun _ (k : ℕ) ↦ k) (fun _ ↦ aemeasurable_id)
  have hp := TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hind univ
    (fun j _ ↦ (measurable_pi_apply j).aemeasurable) hz
  rw [show (∑ j : Fin n, fun x : Fin n → ℕ ↦ x j) = fun x ↦ ∑ j : Fin n, x j by ext; simp] at hp
  rw [TauCeti.Probability.pgf_def]; simp_rw [pow_add, pow_one]
  rw [integral_const_mul, ← TauCeti.Probability.pgf_def, hp,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ 1 + (1 - α) * (z - 1) / ((j : ℝ) + 1 + θ))]
  refine congrArg (z * ·) <| prod_congr rfl fun j _ ↦ ?_
  have hlaw : HasLaw (fun x : Fin n → ℕ ↦ x j)
      (bernoulliMeasure (1 : ℕ) 0 (depthProb α θ j.val)) (depthBernoulliMeasure α θ n) :=
    (measurePreserving_eval
      (fun j : Fin n ↦ bernoulliMeasure (1 : ℕ) 0 (depthProb α θ j.val)) j).hasLaw
  rw [hlaw.pgf_bernoulliMeasure, coe_depthProb hg]; ring

/-- **Poisson-binomial representation of vertex depth.** Under a growth law `FollowsGrowth μ α θ`,
the depth of vertex `n + 1` has the same distribution as one plus the sum of `n` independent
Bernoulli random variables with parameters `(1 - α) / (j + 1 + θ)` for `0 ≤ j < n`. -/
theorem identDistrib_depth_succ [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) (n : ℕ) :
    IdentDistrib (fun h : History ↦ h.depth (n + 1))
      (fun x : Fin n → ℕ ↦ 1 + ∑ j : Fin n, x j) μ (depthBernoulliMeasure α θ n) := by
  refine TauCeti.Probability.identDistrib_of_pgf_eqOn (measurable_depth (n + 1)).aemeasurable
    (by fun_prop) fun z hz ↦ ?_
  rw [TauCeti.Probability.pgf_def, depth_pgf hg n z,
    pgf_depthBernoulliMeasure hg n (abs_le.mpr ⟨hz.left.le, hz.right.le⟩)]

private theorem identDistrib_depth_succ_real [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ)
    (n : ℕ) : IdentDistrib (fun h : History ↦ (h.depth (n + 1) : ℝ))
      (fun x : Fin n → ℕ ↦ (1 : ℝ) + ∑ j : Fin n, (x j : ℝ)) μ (depthBernoulliMeasure α θ n) := by
  simpa [Function.comp_def] using
    (identDistrib_depth_succ hg n).comp (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))

private theorem memLp_cast_eval_depthBernoulli (α θ : ℝ) (n : ℕ) (j : Fin n) :
    MemLp (fun x : Fin n → ℕ ↦ (x j : ℝ)) 2 (depthBernoulliMeasure α θ n) := by
  refine MemLp.of_bound
    (hasLaw_cast_eval_depthBernoulli α θ n j).aemeasurable.aestronglyMeasurable 1 ?_
  filter_upwards [(hasLaw_cast_eval_depthBernoulli α θ n j).ae
    (ae_bernoulliMeasure_eq_one_or_zero _)] with x hx
  rcases hx with hx | hx <;> simp [hx]

/-- Exact mean of the depth of vertex `n + 1`. -/
theorem integral_depth_succ [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) (n : ℕ) :
    (∫ h, (h.depth (n + 1) : ℝ) ∂μ) = 1 + ∑ j ∈ range n, (1 - α) / ((j : ℝ) + 1 + θ) := by
  have hint (j : Fin n) := (memLp_cast_eval_depthBernoulli α θ n j).integrable one_le_two
  rw [(identDistrib_depth_succ_real hg n).integral_eq,
    integral_add (integrable_const 1) (integrable_finsetSum univ fun j _ ↦ hint j),
    integral_const, probReal_univ, one_smul, integral_finsetSum univ fun j _ ↦ hint j]
  simp_rw [fun j ↦ TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
    (hasLaw_cast_eval_depthBernoulli α θ n j), coe_depthProb hg]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 - α) / ((j : ℝ) + 1 + θ)) n]

/-- Exact variance of the depth of vertex `n + 1`. -/
theorem variance_depth_succ [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) (n : ℕ) :
    Var[fun h : History ↦ (h.depth (n + 1) : ℝ); μ] =
      ∑ j ∈ range n, (1 - α) / ((j : ℝ) + 1 + θ) * (1 - (1 - α) / ((j : ℝ) + 1 + θ)) := by
  have hfun : (fun x : Fin n → ℕ ↦ (1 : ℝ) + ∑ j : Fin n, (x j : ℝ)) =
      fun x ↦ 1 + (∑ j : Fin n, fun x : Fin n → ℕ ↦ (x j : ℝ)) x := by ext; simp
  rw [(identDistrib_depth_succ_real hg n).variance_eq, hfun,
    variance_const_add (Finset.aestronglyMeasurable_sum univ fun j _ ↦
      (memLp_cast_eval_depthBernoulli α θ n j).aestronglyMeasurable),
    IndepFun.variance_sum (fun j _ ↦ memLp_cast_eval_depthBernoulli α θ n j)
      (fun i _ j _ hij ↦ (iIndepFun_cast_eval_depthBernoulli α θ n).indepFun hij)]
  simp_rw [fun j ↦ TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure
    (hasLaw_cast_eval_depthBernoulli α θ n j), coe_depthProb hg]
  exact Fin.sum_univ_eq_sum_range
    (fun j ↦ (1 - α) / ((j : ℝ) + 1 + θ) * (1 - (1 - α) / ((j : ℝ) + 1 + θ))) n

/-! ### Logarithmic asymptotics for mean and variance -/

private theorem summable_one_div_succ_sq : Summable fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2 :=
  ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
    Nat.succ_injective).congr fun _ ↦ by simp [one_div]

private theorem eventually_half_le_add_theta :
    ∀ᶠ j : ℕ in cofinite, ((j : ℝ) + 1) / 2 ≤ (j : ℝ) + 1 + θ := by
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * |θ|))] with j hj
  linarith [Nat.ceil_le.mp hj, neg_abs_le θ]

private theorem summable_inv_add_sub_inv (hθ : -1 < θ) :
    Summable fun j : ℕ ↦ 1 / ((j : ℝ) + 1 + θ) - 1 / ((j : ℝ) + 1) := by
  refine Summable.of_norm_bounded_eventually (summable_one_div_succ_sq.mul_left (2 * |θ|)) ?_
  filter_upwards [eventually_half_le_add_theta (θ := θ)] with j hhalf
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : 0 < (j : ℝ) + 1 + θ := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [show 1 / ((j : ℝ) + 1 + θ) - 1 / ((j : ℝ) + 1) =
      -θ / (((j : ℝ) + 1 + θ) * ((j : ℝ) + 1)) by field_simp; ring,
    Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (mul_pos h2 h1), div_le_iff₀ (mul_pos h2 h1)]
  calc |θ| = (2 * |θ|) * (1 / ((j : ℝ) + 1) ^ 2) * ((((j : ℝ) + 1) / 2) * ((j : ℝ) + 1)) := by
        field_simp
    _ ≤ (2 * |θ|) * (1 / ((j : ℝ) + 1) ^ 2) * (((j : ℝ) + 1 + θ) * ((j : ℝ) + 1)) := by gcongr

private theorem summable_inv_add_sq (hθ : -1 < θ) :
    Summable fun j : ℕ ↦ (1 / ((j : ℝ) + 1 + θ)) ^ 2 := by
  refine Summable.of_norm_bounded_eventually (summable_one_div_succ_sq.mul_left 4) ?_
  filter_upwards [eventually_half_le_add_theta (θ := θ)] with j hhalf
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : 0 < (j : ℝ) + 1 + θ := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, one_pow,
    show (4 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2) = 4 / ((j : ℝ) + 1) ^ 2 by ring,
    div_le_div_iff₀ (sq_pos_of_pos h2) (sq_pos_of_pos h1)]; nlinarith

private theorem exists_tendsto_sum_inv_add_sub_log_add_one (hθ : -1 < θ) :
    ∃ c : ℝ, Tendsto (fun n : ℕ ↦
      (∑ j ∈ range n, 1 / ((j : ℝ) + 1 + θ)) - Real.log ((n : ℝ) + 1)) atTop (𝓝 c) := by
  have hharm : Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, 1 / ((j : ℝ) + 1)) - Real.log ((n : ℝ) + 1))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log_add_one.congr fun _ ↦ by simp [harmonic, one_div]
  exact ⟨(∑' j : ℕ, (1 / ((j : ℝ) + 1 + θ) - 1 / ((j : ℝ) + 1))) + Real.eulerMascheroniConstant,
    (((summable_inv_add_sub_inv hθ).hasSum.tendsto_sum_nat).add hharm).congr
      fun _ ↦ by rw [sum_sub_distrib]; ring⟩

/-- The mean of `h.depth (n + 1)` satisfies `E[H_{n + 1}] = (1 - α) log (n + 1) + c + o(1)`. -/
theorem exists_tendsto_integral_depth_sub_log [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) :
    ∃ c : ℝ, Tendsto (fun n : ℕ ↦
      (∫ h, (h.depth (n + 1) : ℝ) ∂μ) - (1 - α) * Real.log ((n : ℝ) + 1)) atTop (𝓝 c) := by
  rcases hg.le_one.eq_or_lt with rfl | hα₁
  · refine ⟨1, by simp_rw [integral_depth_succ hg]; simp⟩
  · obtain ⟨c, hc⟩ := exists_tendsto_sum_inv_add_sub_log_add_one (hg.neg_one_lt_theta hα₁)
    exact ⟨1 + (1 - α) * c, (tendsto_const_nhds.add (hc.const_mul (1 - α))).congr fun n ↦ by
      rw [integral_depth_succ hg n]; simp only [div_eq_mul_inv, ← mul_sum]; ring⟩

/-- The variance of `h.depth (n + 1)` satisfies `Var[H_{n+1}] = (1 - α) log (n + 1) + c + o(1)`. -/
theorem exists_tendsto_variance_depth_sub_log [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) :
    ∃ c : ℝ, Tendsto (fun n : ℕ ↦
      Var[fun h : History ↦ (h.depth (n + 1) : ℝ); μ] - (1 - α) * Real.log ((n : ℝ) + 1))
      atTop (𝓝 c) := by
  rcases hg.le_one.eq_or_lt with rfl | hα₁
  · refine ⟨0, by simp_rw [variance_depth_succ hg]; simp⟩
  · have hθ₁ := hg.neg_one_lt_theta hα₁
    obtain ⟨c, hc⟩ := exists_tendsto_sum_inv_add_sub_log_add_one hθ₁
    have hsq : Summable fun j : ℕ ↦ ((1 - α) / ((j : ℝ) + 1 + θ)) ^ 2 :=
      ((summable_inv_add_sq hθ₁).mul_left ((1 - α) ^ 2)).congr fun _ ↦ by ring
    refine ⟨(1 - α) * c - ∑' j : ℕ, ((1 - α) / ((j : ℝ) + 1 + θ)) ^ 2,
      ((hc.const_mul (1 - α)).sub hsq.hasSum.tendsto_sum_nat).congr fun n ↦ ?_⟩
    rw [variance_depth_succ hg n, mul_sub, mul_sum, sub_right_comm, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-! ### Central limit theorems for the latest and uniformly sampled vertices -/

/-- Centering and scaling of vertex depth `h.depth i` by the size parameter `n`. -/
def standardized (α : ℝ) (n i : ℕ) (h : History) : ℝ :=
  ((h.depth i : ℝ) - (1 - α) * Real.log n) / Real.sqrt ((1 - α) * Real.log n)

/-- The standardized depth is measurable in the history. -/
theorem measurable_standardized (α : ℝ) (n i : ℕ) : Measurable (standardized α n i) :=
  ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_depth i) |>.sub
    measurable_const).div_const _

private theorem tendstoInDistribution_add_const {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {S : (n : ℕ) → Ω n → ℝ} {d : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hS : TendstoInDistribution S atTop (id : ℝ → ℝ) P ν) (hd : Tendsto d atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ S n ω + d n) atTop (id : ℝ → ℝ) P ν where
  forall_aemeasurable n := (hS.forall_aemeasurable n).add_const (d n)
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    have hSt := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hS.tendsto t
    simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at hSt ⊢
    have hchar (n : ℕ) : charFun ((P n).map fun ω ↦ S n ω + d n) t =
        Complex.exp ((t * d n : ℝ) * Complex.I) * charFun ((P n).map (S n)) t := by
      change charFun ((P n).map ((· + d n) ∘ S n)) t = _
      rw [← (measurable_add_const (d n)).aemeasurable.map_map_of_aemeasurable
          (hS.forall_aemeasurable n), charFun_apply_real, charFun_apply_real,
        integral_map (measurable_add_const (d n)).aemeasurable (by fun_prop), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
    simp_rw [hchar]
    have h0 : Tendsto (fun n ↦ ((t * d n : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0 |>.comp (by simpa using hd.const_mul t)).mul_const _
    simpa only [one_mul, Function.comp_def, Complex.exp_zero] using
      ((Complex.continuous_exp.tendsto 0).comp h0).mul hSt

private theorem tendsto_sqrt_beta_log_add_one (hα₁ : α < 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((1 - α) * Real.log ((n : ℝ) + 1))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop (by linarith))

private def depthRow (α θ : ℝ) (n : ℕ) (j : Fin n) (x : Fin n → ℕ) : ℝ :=
  ((x j : ℝ) - (depthProb α θ j.val : ℝ)) / Real.sqrt ((1 - α) * Real.log ((n : ℝ) + 1))

private theorem depthRow_abs_sub_le (α θ : ℝ) (n : ℕ) (j : Fin n) :
    ∀ᵐ x ∂depthBernoulliMeasure α θ n, |(x j : ℝ) - (depthProb α θ j.val : ℝ)| ≤ 1 := by
  filter_upwards [(hasLaw_cast_eval_depthBernoulli α θ n j).ae
    (ae_bernoulliMeasure_eq_one_or_zero _)] with x hx
  have hp := (depthProb α θ j.val).property
  rcases hx with hx | hx <;> rw [hx, abs_le] <;> constructor <;> linarith [hp.left, hp.right]

private theorem depthRow_var_tendsto [IsProbabilityMeasure μ] (hα₁ : α < 1)
    (hg : FollowsGrowth μ α θ) :
    Tendsto (fun n ↦ ∑ j : Fin n, Var[depthRow α θ n j; depthBernoulliMeasure α θ n])
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
  obtain ⟨c, hc⟩ := exists_tendsto_variance_depth_sub_log hg
  have hβ : 0 < 1 - α := by linarith
  have hratio := hc.div_atTop ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul_atTop hβ)
  refine (by simpa only [zero_add, NNReal.coe_one] using hratio.add_const (1 : ℝ) :
    Tendsto _ atTop (𝓝 ((1 : ℝ≥0) : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlogpos : 0 < (1 - α) * Real.log ((n : ℝ) + 1) :=
    mul_pos hβ (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1)))
  have hv (j : Fin n) : Var[depthRow α θ n j; depthBernoulliMeasure α θ n] =
      (depthProb α θ j.val : ℝ) * (1 - (depthProb α θ j.val : ℝ)) /
        ((1 - α) * Real.log ((n : ℝ) + 1)) := by
    have hlaw := hasLaw_cast_eval_depthBernoulli α θ n j
    rw [show depthRow α θ n j = fun x ↦ ((x j : ℝ) - (depthProb α θ j.val : ℝ)) *
        (Real.sqrt ((1 - α) * Real.log ((n : ℝ) + 1)))⁻¹ by ext; simp [depthRow, div_eq_mul_inv],
      variance_mul_const, variance_sub_const hlaw.aemeasurable.aestronglyMeasurable,
      TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hlaw, inv_pow,
      Real.sq_sqrt hlogpos.le, div_eq_mul_inv]
  simp_rw [hv, ← sum_div, coe_depthProb hg]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 - α) / ((j : ℝ) + 1 + θ) *
      (1 - (1 - α) / ((j : ℝ) + 1 + θ))) n, ← variance_depth_succ hg n]
  dsimp only [Function.comp_apply]; rw [sub_div, div_self hlogpos.ne', sub_add_cancel]

private theorem depthRow_lindeberg (hα₁ : α < 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ j : Fin n,
      (depthBernoulliMeasure α θ n)[{x | ε ≤ |depthRow α θ n j x|}.indicator
        (fun x ↦ depthRow α θ n j x ^ 2)]) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_const_nhds (x := (1 : ℝ)).div_atTop
    (tendsto_sqrt_beta_log_add_one hα₁)) (Iio_mem_nhds hε)] with n hn
  symm; refine sum_eq_zero fun j _ ↦ integral_eq_zero_of_ae ?_
  filter_upwards [depthRow_abs_sub_le α θ n j] with x hx
  have hlt : |depthRow α θ n j x| < ε := by
    rw [depthRow, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right hx (Real.sqrt_nonneg _)).trans_lt hn
  rw [Pi.zero_apply, Set.indicator_of_notMem (by simpa [not_le] using hlt)]

private theorem depthRow_clt [IsProbabilityMeasure μ] (hα₁ : α < 1) (hg : FollowsGrowth μ α θ) :
    TendstoInDistribution (fun n x ↦ ∑ j : Fin n, depthRow α θ n j x) atTop (id : ℝ → ℝ)
      (depthBernoulliMeasure α θ) (gaussianReal 0 1) := by
  have hindep n : iIndepFun (depthRow α θ n) (depthBernoulliMeasure α θ n) :=
    (iIndepFun_cast_eval_depthBernoulli α θ n).comp
      (fun j u ↦ (u - (depthProb α θ j.val : ℝ)) / Real.sqrt ((1 - α) * Real.log ((n : ℝ) + 1)))
      (fun _ ↦ (measurable_id.sub_const _).div_const _)
  have hL2 n (j : Fin n) : MemLp (depthRow α θ n j) 2 (depthBernoulliMeasure α θ n) := by
    refine MemLp.of_bound
      (((hasLaw_cast_eval_depthBernoulli α θ n j).aemeasurable.sub_const _).div_const
        _).aestronglyMeasurable (1 / Real.sqrt ((1 - α) * Real.log ((n : ℝ) + 1))) ?_
    filter_upwards [depthRow_abs_sub_le α θ n j] with x hx
    rw [Real.norm_eq_abs, depthRow, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hx (Real.sqrt_nonneg _)
  have hmean n (j : Fin n) : (depthBernoulliMeasure α θ n)[depthRow α θ n j] = 0 := by
    simp only [depthRow, integral_div]
    rw [integral_sub ((memLp_cast_eval_depthBernoulli α θ n j).integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (hasLaw_cast_eval_depthBernoulli α θ n j), sub_self, zero_div]
  exact (HasLaw.id (μ := gaussianReal 0 1)).tendstoInDistribution_sum_of_lindeberg
    hindep hL2 hmean (depthRow_var_tendsto hα₁ hg) (depthRow_lindeberg hα₁)

private theorem depth_clt_latest_succ [IsProbabilityMeasure μ] (hα₁ : α < 1)
    (hg : FollowsGrowth μ α θ) :
    TendstoInDistribution (fun n : ℕ ↦ standardized α (n + 1) (n + 1)) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 1) := by
  obtain ⟨c, hc⟩ := exists_tendsto_integral_depth_sub_log hg
  refine (tendstoInDistribution_add_const (depthRow_clt hα₁ hg)
    (hc.div_atTop (tendsto_sqrt_beta_log_add_one hα₁))).congr_map
    (fun n ↦ (measurable_standardized α (n + 1) (n + 1)).aemeasurable) aemeasurable_id
    (.of_forall fun n ↦ ?_) rfl
  let g : ℕ → ℝ := fun k ↦
    ((k : ℝ) - (1 - α) * Real.log ((n : ℝ) + 1)) / Real.sqrt ((1 - α) * Real.log ((n : ℝ) + 1))
  have hgmeas : Measurable g :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).sub measurable_const).div_const _
  rw [show (fun x : Fin n → ℕ ↦ (∑ j : Fin n, depthRow α θ n j x) +
      ((∫ h, (h.depth (n + 1) : ℝ) ∂μ) - (1 - α) * Real.log ((n : ℝ) + 1)) /
        Real.sqrt ((1 - α) * Real.log ((n : ℝ) + 1))) =
      g ∘ (fun x : Fin n → ℕ ↦ 1 + ∑ j : Fin n, x j) by
    funext x; simp only [g, Function.comp_apply, depthRow, integral_depth_succ hg n, ← sum_div,
      sum_sub_distrib, coe_depthProb hg, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 - α) / ((j : ℝ) + 1 + θ))]; ring,
    ← Measure.map_map hgmeas (by fun_prop), ← (identDistrib_depth_succ hg n).map_eq,
    Measure.map_map hgmeas (measurable_depth (n + 1))]
  congr 1; funext h; simp [g, standardized, Nat.cast_add, Nat.cast_one]

/-- **Central limit theorem for the latest vertex.** For `α < 1`, the standardized depth of the
latest vertex `n` converges in distribution to the standard Gaussian law. -/
theorem depth_clt_latest [IsProbabilityMeasure μ] (hα₁ : α < 1) (hg : FollowsGrowth μ α θ) :
    TendstoInDistribution (fun n : ℕ ↦ standardized α n n) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 1) where
  forall_aemeasurable n := (measurable_standardized α n n).aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := (tendsto_add_atTop_iff_nat 1).mp (depth_clt_latest_succ hα₁ hg).tendsto

/-- Pointwise convergence of the distribution functions of the standardized latest-vertex depth. -/
theorem tendsto_measureReal_standardized_le [IsProbabilityMeasure μ] (hα₁ : α < 1)
    (hg : FollowsGrowth μ α θ) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ μ.real {h : History | standardized α n n h ≤ y}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic y))) := by
  have hnull : (gaussianReal 0 1) (id ⁻¹' frontier (Set.Iic y)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero; simp
  exact ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    ((depth_clt_latest hα₁ hg).tendsto_measure_preimage_of_null_frontier hnull)).congr fun _ ↦ rfl

private theorem tendsto_log_div_log_mul {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (ε * (n : ℝ))) atTop (𝓝 1) := by
  have hden : Tendsto (fun n : ℕ ↦ 1 + Real.log ε / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine (by simpa only [inv_one] using hden.inv₀ one_ne_zero :
      Tendsto (fun n : ℕ ↦ (1 + Real.log ε / Real.log (n : ℝ))⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hln0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  rw [Real.log_mul hε.ne' hn0.ne']; field_simp [hln0]; ring

private theorem uniform_threshold_error_bound {β y ε : ℝ} {n i : ℕ} (hβ : 0 < β) (hε0 : 0 < ε)
    (hεn2 : 2 ≤ ε * (n : ℝ)) (hεi : ε * (n : ℝ) ≤ (i : ℝ)) (hin : i ≤ n) :
    |(β * (Real.log (n : ℝ) - Real.log (i : ℝ)) + y * Real.sqrt (β * Real.log (n : ℝ))) /
        Real.sqrt (β * Real.log (i : ℝ)) - y| ≤
      β * (-Real.log ε) / Real.sqrt (β * Real.log (ε * (n : ℝ))) +
        |y| * (Real.sqrt (Real.log (n : ℝ) / Real.log (ε * (n : ℝ))) - 1) := by
  have hni : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin
  have hle1 : Real.log (ε * (n : ℝ)) ≤ Real.log (i : ℝ) := Real.log_le_log (by linarith) hεi
  have hle2 : Real.log (i : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hni
  have hlogε : 0 < Real.log (ε * (n : ℝ)) := Real.log_pos (by linarith)
  have hlogi : 0 < Real.log (i : ℝ) := hlogε.trans_le hle1
  have hdiff : Real.log (n : ℝ) - Real.log (i : ℝ) ≤ -Real.log ε := by
    linarith [Real.log_mul hε0.ne' (by linarith : (n : ℝ) ≠ 0)]
  have hneglog : 0 ≤ -Real.log ε := by linarith
  have hratio : Real.sqrt (β * Real.log (n : ℝ)) / Real.sqrt (β * Real.log (i : ℝ)) =
      Real.sqrt (Real.log (n : ℝ) / Real.log (i : ℝ)) := by
    rw [← Real.sqrt_div (mul_pos hβ (hlogi.trans_le hle2)).le, mul_div_mul_left _ _ hβ.ne']
  rw [show (β * (Real.log (n : ℝ) - Real.log (i : ℝ)) + y * Real.sqrt (β * Real.log (n : ℝ))) /
      Real.sqrt (β * Real.log (i : ℝ)) - y =
      β * (Real.log (n : ℝ) - Real.log (i : ℝ)) / Real.sqrt (β * Real.log (i : ℝ)) +
        y * (Real.sqrt (Real.log (n : ℝ) / Real.log (i : ℝ)) - 1) by rw [← hratio]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hle2)) (Real.sqrt_nonneg _)),
    abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr ((one_le_div hlogi).mpr hle2)))]
  gcongr

private theorem uniform_threshold_squeeze {β y η ε : ℝ} (hβ : 0 < β) (hη : 0 < η) (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, ε * (n : ℝ) ≤ (i : ℝ) → i ≤ n → ∀ h : History,
      (standardized (1 - β) i i h ≤ y - η → standardized (1 - β) n i h ≤ y) ∧
      (standardized (1 - β) n i h ≤ y → standardized (1 - β) i i h ≤ y + η) := by
  have ht1 : Tendsto (fun n : ℕ ↦ β * (-Real.log ε) / Real.sqrt (β * Real.log (ε * (n : ℝ))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop <| Real.tendsto_sqrt_atTop.comp <| (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hε0)).const_mul_atTop hβ
  have ht2 : Tendsto (fun n : ℕ ↦
      |y| * (Real.sqrt (Real.log (n : ℝ) / Real.log (ε * (n : ℝ))) - 1)) atTop (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 1).comp
      (tendsto_log_div_log_mul hε0)).sub_const 1).const_mul |y|
  have hsum : Tendsto (fun n : ℕ ↦ β * (-Real.log ε) / Real.sqrt (β * Real.log (ε * (n : ℝ))) +
      |y| * (Real.sqrt (Real.log (n : ℝ) / Real.log (ε * (n : ℝ))) - 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using ht1.add ht2
  filter_upwards [hsum (Iio_mem_nhds hη),
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε0).eventually_ge_atTop 2] with n hn hεn2
  intro i hεi hin h
  have hni : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin
  have hsi : 0 < Real.sqrt (β * Real.log (i : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hβ (Real.log_pos (by linarith)))
  have hsn : 0 < Real.sqrt (β * Real.log (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hβ (Real.log_pos (by linarith)))
  have hiff : standardized (1 - β) n i h ≤ y ↔ standardized (1 - β) i i h ≤
      (β * (Real.log (n : ℝ) - Real.log (i : ℝ)) + y * Real.sqrt (β * Real.log (n : ℝ))) /
        Real.sqrt (β * Real.log (i : ℝ)) := by
    simp only [standardized, sub_sub_cancel, div_le_iff₀ hsn, div_le_iff₀ hsi,
      div_mul_cancel₀ _ hsi.ne']
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  have ⟨hlo, hhi⟩ := abs_lt.mp ((uniform_threshold_error_bound hβ hε0 hεn2 hεi hin).trans_lt hn)
  rw [hiff]; exact ⟨fun hl ↦ hl.trans (by linarith), fun hu ↦ hu.trans (by linarith)⟩

private theorem uniform_avg_error_le {n k : ℕ} {a : ℕ → ℝ} {L δ : ℝ} (hkn : k ≤ n + 1)
    (hhead : ∀ i ∈ range k, |a i - L| ≤ 1) (htail : ∀ i ∈ Ico k (n + 1), |a i - L| ≤ δ / 2)
    (hk : (k : ℝ) / ((n : ℝ) + 1) < δ / 2) :
    |(∑ i ∈ range (n + 1), a i) / ((n : ℝ) + 1) - L| < δ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ0 : 0 ≤ δ / 2 := (div_nonneg (Nat.cast_nonneg k) hn1.le).trans hk.le
  rw [show (∑ i ∈ range (n + 1), a i) / ((n : ℝ) + 1) - L =
      (∑ i ∈ range (n + 1), (a i - L)) / ((n : ℝ) + 1) by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, Nat.cast_add, Nat.cast_one,
      mul_div_cancel_left₀ _ hn1.ne'], abs_div, abs_of_pos hn1]
  have hbd : |∑ i ∈ range (n + 1), (a i - L)| ≤ (k : ℝ) + ((n : ℝ) + 1) * (δ / 2) :=
    (abs_sum_le_sum_abs _ _).trans <| by
      rw [← sum_range_add_sum_Ico _ hkn]
      refine (add_le_add (sum_le_sum hhead) (sum_le_sum htail)).trans ?_
      simp only [sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, mul_one]
      gcongr; exact_mod_cast Nat.sub_le (n + 1) k
  have := div_le_div_of_nonneg_right hbd hn1.le
  rw [add_div, mul_div_cancel_left₀ _ hn1.ne'] at this; linarith

private theorem ceil_mul_div_lt {δ : ℝ} {n : ℕ} (hδ : 0 < δ) (hn : Nat.ceil (4 / δ) < n) :
    ((Nat.ceil (min (1 / 2) (δ / 4) * (n : ℝ)) : ℕ) : ℝ) / ((n : ℝ) + 1) < δ / 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h4 : 1 / ((n : ℝ) + 1) < δ / 4 := by
    have hgt : 4 / δ < (n : ℝ) + 1 := by
      linarith [Nat.le_ceil (4 / δ), (Nat.cast_lt (α := ℝ)).mpr hn]
    rw [div_lt_div_iff₀ hn1 (by norm_num)]; rw [div_lt_iff₀ hδ] at hgt; linarith
  have hε0 : 0 ≤ min (1 / 2 : ℝ) (δ / 4) := le_min (by norm_num) (by positivity)
  have hceil : ((Nat.ceil (min (1 / 2) (δ / 4) * (n : ℝ)) : ℕ) : ℝ) / ((n : ℝ) + 1) <
      min (1 / 2) (δ / 4) * ((n : ℝ) / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by
    rw [← mul_div_assoc, ← add_div]
    exact div_lt_div_of_pos_right (Nat.ceil_lt_add_one (mul_nonneg hε0 (Nat.cast_nonneg n))) hn1
  have hle : min (1 / 2) (δ / 4) * ((n : ℝ) / ((n : ℝ) + 1)) ≤ min (1 / 2) (δ / 4) := by
    simpa using mul_le_mul_of_nonneg_left ((div_le_one hn1).mpr (by linarith)) hε0
  linarith [min_le_right (1 / 2 : ℝ) (δ / 4)]

private theorem exists_gaussianReal_cdf_bounds (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, (gaussianReal 0 1).real (Set.Iic (y + η)) <
        (gaussianReal 0 1).real (Set.Iic y) + δ / 2 ∧
      (gaussianReal 0 1).real (Set.Iic y) - δ / 2 < (gaussianReal 0 1).real (Set.Iic (y - η)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous fun x : ℝ ↦ (gaussianReal 0 1).real (Set.Iic x) := by
    simpa only [← cdf_eq_real] using Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  obtain ⟨η, hη, hΦ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (δ / 4) (by positivity)
  have hhi := hΦ (show dist (y + η / 2) y < η by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith)
  have hlo := hΦ (show dist (y - η / 2) y < η by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hη)]; linarith)
  exact ⟨η / 2, half_pos hη, by linarith [(abs_lt.mp (by rwa [Real.dist_eq] at hhi)).right],
    by linarith [(abs_lt.mp (by rwa [Real.dist_eq] at hlo)).left]⟩

private theorem abs_probReal_sub_le_one {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (s : Set Ω₁) (t : Set Ω₂) : |μ₁.real s - μ₂.real t| ≤ 1 := by
  have h1 := (measureReal_mono (μ := μ₁) (Set.subset_univ s)).trans_eq probReal_univ
  have h2 := (measureReal_mono (μ := μ₂) (Set.subset_univ t)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ₁) (s := s)],
    by linarith [measureReal_nonneg (μ := μ₂) (s := t)]⟩

/-- **Central limit theorem for a uniformly sampled vertex.** For `α < 1`, the averaged
distribution function of `standardized α n i` over `0 ≤ i ≤ n` converges pointwise to the standard
Gaussian distribution function. -/
theorem depth_clt_uniform [IsProbabilityMeasure μ] (hα₁ : α < 1) (hg : FollowsGrowth μ α θ)
    (y : ℝ) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ range (n + 1), μ.real {h : History | standardized α n i h ≤ y}) / ((n : ℝ) + 1))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic y))) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨η, hη, hΦhi, hΦlo⟩ := exists_gaussianReal_cdf_bounds y hδ
  set ε : ℝ := min (1 / 2) (δ / 4); have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp <| Filter.Eventually.and
    ((tendsto_measureReal_standardized_le hα₁ hg (y + η)) (Iio_mem_nhds hΦhi))
    ((tendsto_measureReal_standardized_le hα₁ hg (y - η)) (Ioi_mem_nhds hΦlo))
  filter_upwards [uniform_threshold_squeeze (β := 1 - α) (y := y) (η := η) (by linarith) hη hε0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε0).eventually_ge_atTop (M : ℝ),
    eventually_gt_atTop (Nat.ceil (4 / δ))] with n hsqn hMn hnδ
  set k : ℕ := Nat.ceil (ε * (n : ℝ))
  have hkn : k ≤ n + 1 :=
    (Nat.ceil_le.mpr (by nlinarith [min_le_left (1 / 2 : ℝ) (δ / 4)])).trans (Nat.le_succ n)
  have htail : ∀ i ∈ Ico k (n + 1), |μ.real {h : History | standardized α n i h ≤ y} -
      (gaussianReal 0 1).real (Set.Iic y)| ≤ δ / 2 := fun i hi ↦ by
    have hεi : ε * (n : ℝ) ≤ (i : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_Ico.mp hi).left)
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_Ico.mp hi).right
    have hMi : M ≤ i := Nat.cast_le.mp (hMn.trans hεi)
    have hlo := (hM i hMi).right.trans_le <|
      measureReal_mono (s₂ := {h : History | standardized α n i h ≤ y}) fun h hh ↦ by
        simpa [sub_sub_cancel] using (hsqn i hεi hin h).left (by simpa [sub_sub_cancel] using hh)
    have hhi := (measureReal_mono (s₁ := {h : History | standardized α n i h ≤ y}) fun h hh ↦ by
        simpa [sub_sub_cancel] using (hsqn i hεi hin h).right (by simpa [sub_sub_cancel] using hh)
      ).trans_lt (hM i hMi).left
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  exact uniform_avg_error_le hkn (fun _ _ ↦ abs_probReal_sub_le_one _ _) htail
    (ceil_mul_div_lt hδ hnδ)

/-- **Central limit theorems for the latest and a uniformly chosen vertex.** Under a growth law
with `α < 1`, both the depth of the latest vertex `n` and the depth of a uniformly chosen vertex
among `0, …, n`, centered by `(1 - α) log n` and scaled by `√((1 - α) log n)`, converge in
distribution to the standard Gaussian law. -/
theorem depth_clt [IsProbabilityMeasure μ] (hα₁ : α < 1) (hg : FollowsGrowth μ α θ) :
    TendstoInDistribution (fun n : ℕ ↦ standardized α n n) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 1) ∧
    ∀ y : ℝ, Tendsto (fun n : ℕ ↦
      (∑ i ∈ range (n + 1), μ.real {h : History | standardized α n i h ≤ y}) / ((n : ℝ) + 1))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic y))) :=
  ⟨depth_clt_latest hα₁ hg, depth_clt_uniform hα₁ hg⟩

/-! ### Concrete checks and sharpness examples -/

/-- At `n = 0`, the empty product in `depth_pgf` yields `z`, reflecting `H_1 = 1`. -/
example [IsProbabilityMeasure μ] (hg : FollowsGrowth μ α θ) (z : ℝ) :
    (∫ h, z ^ h.depth 1 ∂μ) = z := by rw [depth_pgf hg 0 z]; simp

/-- Under `(α, θ) = (1 / 2, 1 / 2)`, vertex `2` has depth `2` with probability `1 / 3`. -/
example [IsProbabilityMeasure μ] (hg : FollowsGrowth μ (1 / 2) (1 / 2)) :
    μ.real {h : History | h.depth 2 = 2} = 1 / 3 := by
  rw [measureReal_depth_two_eq_two hg]; norm_num

/-- Necessity of `α < 1` in `depth_clt`: at `(α, θ) = (1, 0)` a probability measure following the
growth law exists, yet the standardized depth vanishes identically and the averaged distribution
function at `0` stays equal to `1`, whereas `(gaussianReal 0 1).real (Iic 0) < 1`. -/
example : ∃ μ : Measure History, IsProbabilityMeasure μ ∧ FollowsGrowth μ 1 0 ∧
    ¬ Tendsto (fun n : ℕ ↦
      (∑ i ∈ range (n + 1), μ.real {h : History | standardized 1 n i h ≤ 0}) / ((n : ℝ) + 1))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic 0))) := by
  obtain ⟨μ, ⟨hprob, hgrowth⟩, _⟩ :=
    existsUnique_followsGrowth (α := 1) (θ := 0) (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine ⟨μ, hprob, hgrowth, fun hlim ↦ ?_⟩
  have hconst : (fun n : ℕ ↦ (∑ i ∈ range (n + 1),
      μ.real {h : History | standardized 1 n i h ≤ 0}) / ((n : ℝ) + 1)) = fun _ ↦ (1 : ℝ) := by
    funext n; simp [standardized, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
  rw [hconst, tendsto_const_nhds_iff] at hlim
  have hpos : (gaussianReal 0 1) (Set.Ioi 0) ≠ 0 := fun h0' ↦ by
    simpa [Real.volume_Ioi] using (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0'
  have h1 : 0 < (gaussianReal 0 1).real (Set.Ioi 0) := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  have hc := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0 : ℝ)))
  rw [Set.compl_Iic] at hc; linarith

/-- Necessity of `FollowsGrowth` in `depth_pgf`: under the Dirac measure on the all-root star
history, `H_2 = 1` almost surely, so the formula at `(α, θ) = (0, 1)`, `n = 1`, `z = 2` fails. -/
example : ∃ μ : Measure History, IsProbabilityMeasure μ ∧
    (∫ h, (2 : ℝ) ^ h.depth 2 ∂μ) ≠
      2 * ∏ j ∈ range 1, (1 + (1 - (0 : ℝ)) * (2 - 1) / ((j : ℝ) + 1 + 1)) := by
  let h0 : History := fun _ ↦ 0
  refine ⟨Measure.dirac h0, inferInstance, ?_⟩
  have hd : h0.depth 2 = 1 := by simp [h0]
  rw [integral_dirac]; simp only [hd, pow_one, prod_range_one, Nat.cast_zero, zero_add]; norm_num

/-- Necessity of `IsProbabilityMeasure` in `depth_pgf`: the zero measure satisfies `FollowsGrowth`
for every `(α, θ)`, yet `depth_pgf` fails at `n = 0, z = 1`. -/
example : FollowsGrowth (0 : Measure History) 0 1 ∧
    (∫ h, (1 : ℝ) ^ h.depth 1 ∂(0 : Measure History)) ≠
      1 * ∏ j ∈ range 0, (1 + (1 - (0 : ℝ)) * (1 - 1) / ((j : ℝ) + 1 + 1)) :=
  ⟨followsGrowth_iff.mpr fun _ _ ↦ by simp, by simp⟩

end History

end TauCeti.RandomRecursiveTree
