/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomRecursiveTree.Depth.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecificLimits.Cesaro.Floor
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.PoissonBinomial.CentralLimit
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.HasLaw

/-!
# The central limit theorem for depths in random recursive trees

Let a random recursive tree grow with parameters `(α, θ)`, `α < 1`
(`TauCeti.RandomRecursiveTree.History.FollowsGrowth`). Both the depth of the latest vertex `n` and
the depth of a uniformly sampled vertex among `0, …, n` satisfy a central limit theorem with
centring `(1 - α) log n` and scale `√((1 - α) log n)`. In particular the typical depth is
`(1 - α) log n` for either way of sampling, whatever the value of `θ`.

The depth of the vertex `k ≥ 1`, minus one, is a Poisson-binomial count with success probabilities
`(1 - α) / (j + 1 + θ)`, `j < k - 1`. Its mean and variance are both `(1 - α) log k + O(1)`, the
constant for the mean being a value of the digamma function. The Poisson-binomial central limit
theorem therefore gives the limit law for the depth of any vertex `k n` whose label satisfies
`log (k n) = log n + o(√(log n))`. This includes `k n = n`, and also `k n = ⌊(n + 1) u⌋` for
fixed `u ∈ (0, 1)`. Averaging over `u` gives the result for a uniformly sampled vertex.

## Main results

* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.tendstoInDistribution_depth_of_tendsto_log`:
  the central limit theorem for the depth of the vertex `k n`, when
  `(log (k n) - log n) / √(log n) → 0`.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.tendstoInDistribution_depth`: the central
  limit theorem for the depth of the latest vertex.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.tendsto_average_measureReal_depth_le`: the
  averages over the vertices `0, …, n` of the distribution functions of the standardized depths
  converge to the Gaussian distribution function.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.tendstoInDistribution_depth_of_uniformOn`:
  the central limit theorem for the depth of a uniformly sampled vertex, independent of the tree.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), Proposition 10.5 and
  Remark 10.1, for the depth of the latest vertex under uniform attachment.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology unitInterval

namespace TauCeti.RandomRecursiveTree

namespace History

variable {α θ : ℝ} {μ : Measure History}

/-! ### Means and variances -/

/-- The success probability `(1 - α) / (j + 1 + θ)` of the trial `j` in the Poisson-binomial
representation of the depth. -/
private noncomputable def depthProb (hα : α < 1) (hθ : -α ≤ θ) (j : ℕ) : I :=
  ⟨(1 - α) / (j + 1 + θ), by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩⟩

private theorem coe_depthProb (hα : α < 1) (hθ : -α ≤ θ) (j : ℕ) :
    (depthProb hα hθ j : ℝ) = (1 - α) * (1 + θ + j)⁻¹ := by
  simp only [depthProb, div_eq_mul_inv]
  ring_nf

/-- The mean of the Poisson-binomial count of `n` trials is `(1 - α) log n + O(1)`. -/
private theorem tendsto_sum_depthProb_sub (hα : α < 1) (hθ : -α ≤ θ) :
    Tendsto (fun n : ℕ ↦ ∑ j : Fin n, (depthProb hα hθ j : ℝ) - (1 - α) * Real.log n) atTop
      (𝓝 ((1 - α) * -Real.digamma (1 + θ))) := by
  refine ((Real.tendsto_sum_range_inv_add_sub_log (x := 1 + θ) fun n ↦ ?_).const_mul
    (1 - α)).congr fun n ↦ ?_
  · have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · rw [Fin.sum_univ_eq_sum_range (fun j ↦ (depthProb hα hθ j : ℝ))]
    simp only [coe_depthProb, ← mul_sum, mul_sub]

/-- The variance of the Poisson-binomial count of `n` trials is `(1 - α) log n + O(1)`. -/
private theorem exists_tendsto_sum_depthProb_mul_sub (hα : α < 1) (hθ : -α ≤ θ) :
    ∃ c, Tendsto (fun n : ℕ ↦ ∑ j : Fin n, (depthProb hα hθ j : ℝ) * (1 - depthProb hα hθ j) -
      (1 - α) * Real.log n) atTop (𝓝 c) := by
  have hsq : Summable fun j : ℕ ↦ (depthProb hα hθ j : ℝ) ^ 2 := by
    refine (((Real.summable_one_div_nat_add_rpow (1 + θ) 2).2 one_lt_two).mul_left
      ((1 - α) ^ 2)).congr fun j ↦ ?_
    rw [coe_depthProb, mul_pow, inv_pow, one_div, Real.rpow_two, sq_abs, add_comm (j : ℝ)]
  refine ⟨_, ((tendsto_sum_depthProb_sub hα hθ).sub hsq.hasSum.tendsto_sum_nat).congr fun n ↦ ?_⟩
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (depthProb hα hθ j : ℝ) ^ 2)]
  simp only [mul_sub, mul_one, ← pow_two, sum_sub_distrib]
  ring

/-! ### Change of the size parameter -/

private theorem tendsto_sqrt_log_natCast : Tendsto (fun n : ℕ ↦ √(Real.log n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Labels with `log (k n) = log n + o(√(log n))` tend to infinity. -/
private theorem tendsto_atTop_of_tendsto_log {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (Real.log (k n) - Real.log n) / √(Real.log n)) atTop (𝓝 0)) :
    Tendsto k atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono (fun n ↦ Real.log_le_self (k n).cast_nonneg) ?_
  refine (tendsto_sqrt_log_natCast.atTop_mul_atTop₀
    (tendsto_sqrt_log_natCast.atTop_add hk)).congr' ?_
  filter_upwards [tendsto_sqrt_log_natCast.eventually_gt_atTop 0] with n hn
  have hsq : √(Real.log n) * √(Real.log n) = Real.log n :=
    Real.mul_self_sqrt (Real.sqrt_pos.1 hn).le
  rw [mul_add, mul_div_cancel₀ _ hn.ne', hsq]
  ring

/-- If `S m = b log m + O(1)` and `log (k n) = log n + o(√(log n))`, then
`S (k n - 1) = b log n + o(√(log n))`. -/
private theorem tendsto_comp_sub_one_sub_div {S : ℕ → ℝ} {b c : ℝ}
    (hS : Tendsto (fun m : ℕ ↦ S m - b * Real.log m) atTop (𝓝 c)) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (Real.log (k n) - Real.log n) / √(Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (S (k n - 1) - b * Real.log n) / √(Real.log n)) atTop (𝓝 0) := by
  have hk' := tendsto_atTop_of_tendsto_log hk
  have hm : Tendsto (fun n ↦ k n - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hk'
  have hstep : Tendsto (fun n ↦ Real.log (k n) - Real.log (k n - 1 : ℕ)) atTop (𝓝 0) := by
    refine ((Real.tendsto_log_comp_add_sub_log 1).comp
      (tendsto_natCast_atTop_atTop.comp hm)).congr' ?_
    filter_upwards [hk'.eventually_ge_atTop 1] with n hn
    simp [Nat.cast_sub hn]
  have h := (((hS.comp hm).sub (hstep.const_mul b)).div_atTop tendsto_sqrt_log_natCast).add
    (hk.const_mul b)
  rw [mul_zero, add_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- If `V m = b log m + O(1)` and `log (k n) = log n + o(√(log n))`, then
`√(V (k n - 1)) ∼ √(b log n)`. -/
private theorem tendsto_sqrt_comp_sub_one_div_sqrt {V : ℕ → ℝ} {b c : ℝ} (hb : 0 < b)
    (hV : Tendsto (fun m : ℕ ↦ V m - b * Real.log m) atTop (𝓝 c)) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (Real.log (k n) - Real.log n) / √(Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ √(V (k n - 1)) / √(b * Real.log n)) atTop (𝓝 1) := by
  have h := (((tendsto_comp_sub_one_sub_div hV hk).div_atTop
    (tendsto_sqrt_log_natCast.const_mul_atTop hb)).const_add 1).sqrt
  rw [add_zero, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_sqrt_log_natCast.eventually_gt_atTop 0] with n hn
  have hlog := Real.sqrt_pos.1 hn
  have hblog := mul_pos hb hlog
  rw [← Real.sqrt_div' _ hblog.le, div_div, mul_left_comm, Real.mul_self_sqrt hlog.le, sub_div,
    div_self hblog.ne', add_sub_cancel]

/-- If `M m = b log m + O(1)` and `log (k n) = log n + o(√(log n))`, then
`1 + M (k n - 1) - b log n` is negligible compared to `√(b log n)`. -/
private theorem tendsto_one_add_comp_sub_one_sub_div_sqrt {M : ℕ → ℝ} {b c : ℝ} (hb : 0 ≤ b)
    (hM : Tendsto (fun m : ℕ ↦ M m - b * Real.log m) atTop (𝓝 c)) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (Real.log (k n) - Real.log n) / √(Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 + M (k n - 1) - b * Real.log n) / √(b * Real.log n)) atTop (𝓝 0) := by
  have h := ((tendsto_sqrt_log_natCast.const_div_atTop 1).add
    (tendsto_comp_sub_one_sub_div hM hk)).div_const √b
  rw [add_zero, zero_div] at h
  refine h.congr fun n ↦ ?_
  rw [Real.sqrt_mul hb, ← add_div, div_div, mul_comm √b, add_sub_assoc]

/-- The depth of a label, standardized by the size parameter `n`, is measurable. -/
private theorem measurable_standardized_depth (α : ℝ) (n i : ℕ) : Measurable fun h : History ↦
    ((h.depth i : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n) :=
  (measurable_from_nat (f := fun d : ℕ ↦
    ((d : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n))).comp (measurable_depth i)

/-! ### The central limit theorems -/

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → ℝ}

/-- **The central limit theorem for depths along a sequence of labels.** Under a growth law with
parameters `(α, θ)`, `α < 1`, let `k n` be labels with `log (k n) = log n + o(√(log n))`. Then the
depth of the vertex `k n`, centred by `(1 - α) log n` and divided by `√((1 - α) log n)`, converges
in distribution to the standard Gaussian law. -/
theorem FollowsGrowth.tendstoInDistribution_depth_of_tendsto_log [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hα : α < 1) (hY : HasLaw Y (gaussianReal 0 1) P') {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (Real.log (k n) - Real.log n) / √(Real.log n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) (h : History) ↦
        ((h.depth (k n) : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n))
      atTop Y (fun _ ↦ μ) P' := by
  have hθ := hμ.neg_le_of_lt_one hα
  have hβ : 0 < 1 - α := by linarith
  have hk' := tendsto_atTop_of_tendsto_log hk
  have hm : Tendsto (fun n ↦ k n - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hk'
  -- the mean `M m` and the variance `V m` of the count of `m` trials
  set M : ℕ → ℝ := fun m ↦ ∑ j : Fin m, (depthProb hα hθ j : ℝ)
  set V : ℕ → ℝ := fun m ↦ ∑ j : Fin m, (depthProb hα hθ j : ℝ) * (1 - depthProb hα hθ j)
  obtain ⟨c, hV⟩ : ∃ c, Tendsto (fun m : ℕ ↦ V m - (1 - α) * Real.log m) atTop (𝓝 c) :=
    exists_tendsto_sum_depthProb_mul_sub hα hθ
  have hVtop : Tendsto V atTop atTop :=
    (hV.add_atTop ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hβ)).congr fun m ↦ by simp
  -- the Poisson-binomial central limit theorem along the numbers `k n - 1` of trials
  have hclt := (hY.tendstoInDistribution_poissonBinomialMeasure
    (p := fun n (j : Fin n) ↦ depthProb hα hθ j) (P := fun _ ↦ μ)
    (fun n ↦ hμ.hasLaw_depth_succ_sub_one fun j ↦ rfl) hVtop).comp_tendsto hm
  -- the standardization by `(1 - α) log n` differs by a factor tending to `1` and a shift
  -- tending to `0`
  have ha := tendsto_sqrt_comp_sub_one_div_sqrt hβ hV hk
  have hb := tendsto_one_add_comp_sub_one_sub_div_sqrt hβ.le (tendsto_sum_depthProb_sub hα hθ) hk
  have hslutsky := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun q : ℝ × ℝ × ℝ ↦ q.2.1 * q.1 + q.2.2) (by fun_prop)
    (ha.prodMk_nhds hb).tendstoInMeasure_const fun _ ↦ aemeasurable_const
  refine hslutsky.congr' (fun n ↦ (measurable_standardized_depth α n (k n)).aemeasurable) ?_
    (.of_forall fun ω ↦ by simp)
  filter_upwards [hk'.eventually_ge_atTop 1, (hVtop.comp hm).eventually_gt_atTop 0] with n hn hVn
  refine .of_forall fun h ↦ ?_
  have hd : 1 ≤ h.depth (k n) := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, depth_eq_zero_iff]
    omega
  have hsV : √(V (k n - 1)) ≠ 0 := (Real.sqrt_pos.2 hVn).ne'
  simp only [Nat.sub_add_cancel hn, Nat.cast_sub hd, Nat.cast_one]
  rw [div_mul_div_comm, mul_comm √(V (k n - 1)), mul_div_mul_right _ _ hsV, ← add_div]
  congr 1
  ring

/-- **The central limit theorem for the depth of the latest vertex.** Under a growth law with
parameters `(α, θ)`, `α < 1`, the depth of the vertex `n`, centred by `(1 - α) log n` and divided
by `√((1 - α) log n)`, converges in distribution to the standard Gaussian law. -/
theorem FollowsGrowth.tendstoInDistribution_depth [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hα : α < 1) (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) (h : History) ↦
        ((h.depth n : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n))
      atTop Y (fun _ ↦ μ) P' :=
  hμ.tendstoInDistribution_depth_of_tendsto_log hα hY (k := id) (by simp)

/-- The labels `⌊(n + 1) u⌋` at a fixed macroscopic position `u > 0` satisfy
`log ⌊(n + 1) u⌋ = log n + O(1)`. -/
private theorem tendsto_log_floor_sub_log_div {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦ (Real.log ⌊((n + 1 : ℕ) : ℝ) * u⌋₊ - Real.log n) / √(Real.log n))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hfloor := ((tendsto_nat_floor_mul_div_atTop hu.le).comp hn).log hu.ne'
  have hsucc := (Real.tendsto_log_comp_add_sub_log 1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ((hfloor.add hsucc).div_atTop tendsto_sqrt_log_natCast).congr' ?_
  filter_upwards [(tendsto_nat_floor_atTop.comp (hn.atTop_mul_const hu)).eventually_ge_atTop 1]
    with n hfl
  simp only [Function.comp_apply] at hfl ⊢
  rw [mul_comm u, Real.log_div (by positivity) (by positivity)]
  push_cast
  ring

/-- **The averaged central limit theorem for depths.** Under a growth law with parameters
`(α, θ)`, `α < 1`, the average over the labels `i = 0, …, n` of the probabilities that the depth of
`i`, centred by `(1 - α) log n` and divided by `√((1 - α) log n)`, is at most `y` converges to the
standard Gaussian distribution function at `y`. -/
theorem FollowsGrowth.tendsto_average_measureReal_depth_le [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hα : α < 1) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n + 1), μ.real {h : History |
        ((h.depth i : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n) ≤ y}) / (n + 1))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic y))) := by
  have hatom : NullSingletonClass ((gaussianReal 0 1).map id) := by
    rw [Measure.map_id]
    exact nullSingletonClass_gaussianReal one_ne_zero
  have h := tendsto_inv_smul_sum_range_of_tendsto_floor (l := atTop) (N := fun n : ℕ ↦ n + 1)
    (f := fun n i ↦ μ.real {h : History |
      ((h.depth i : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n) ≤ y})
    (g := fun _ ↦ (gaussianReal 0 1).real (Set.Iic y)) (C := 1)
    (.of_forall fun n ↦ n.succ_ne_zero)
    (.of_forall fun _ _ _ ↦
      (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one) ?_
  · simpa [div_eq_inv_mul] using h
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu := hμ.tendstoInDistribution_depth_of_tendsto_log hα HasLaw.id
    (tendsto_log_floor_sub_log_div hu.1)
  have hcdf := hu.tendsto_cdf y
  rw [Measure.map_id, cdf_eq_real] at hcdf
  exact hcdf.congr fun n ↦ Measure.cdf_map μ _ (hu.forall_aemeasurable n) y

/-- **The central limit theorem for the depth of a uniformly sampled vertex.** Let the random
history `H n` follow a growth law with parameters `(α, θ)`, `α < 1`, and let the label `V n` be
uniform on `{0, …, n}` and independent of `H n`. Then the depth of `V n`, centred by
`(1 - α) log n` and divided by `√((1 - α) log n)`, converges in distribution to the standard
Gaussian law. -/
theorem FollowsGrowth.tendstoInDistribution_depth_of_uniformOn [IsProbabilityMeasure μ]
    (hμ : FollowsGrowth μ α θ) (hα : α < 1) (hY : HasLaw Y (gaussianReal 0 1) P')
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {H : (n : ℕ) → Ω n → History} {V : (n : ℕ) → Ω n → ℕ}
    (hH : ∀ n, HasLaw (H n) μ (P n))
    (hV : ∀ n, HasLaw (V n) (uniformOn (range (n + 1) : Set ℕ)) (P n))
    (hHV : ∀ n, IndepFun (V n) (H n) (P n)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω n) ↦
        (((H n ω).depth (V n ω) : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n))
      atTop Y P P' := by
  -- the standardized depth of the label `q.1` in the history `q.2`
  set F : ℕ → ℕ × History → ℝ := fun n q ↦
    ((q.2.depth q.1 : ℝ) - (1 - α) * Real.log n) / √((1 - α) * Real.log n)
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_from_prod_countable_right fun i ↦ measurable_standardized_depth α n i
  have hpair (n : ℕ) := (hHV n).hasLaw_prod (hV n) (hH n)
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ F n (V n ω, H n ω)) (P n) :=
    (hF n).comp_aemeasurable (hpair n).aemeasurable
  refine .of_tendsto_cdf hmeas hY.aemeasurable fun y ↦ ?_
  rw [hY.map_eq, cdf_eq_real]
  refine (hμ.tendsto_average_measureReal_depth_le hα y).congr fun n ↦ ?_
  have hS : MeasurableSet (F n ⁻¹' Set.Iic y) := hF n measurableSet_Iic
  rw [Measure.cdf_map (P n) _ (hmeas n) y]
  have : IsProbabilityMeasure (uniformOn (range (n + 1) : Set ℕ)) :=
    isProbabilityMeasure_uniformOn (finite_toSet _) (by simp)
  -- the joint law of the label and the history is a product, integrated over the label first
  have hprod : P n ((fun ω ↦ F n (V n ω, H n ω)) ⁻¹' Set.Iic y) =
      ((uniformOn (range (n + 1) : Set ℕ)).prod μ) (F n ⁻¹' Set.Iic y) := (hpair n).measure_eq hS
  rw [measureReal_def, hprod, Measure.prod_apply hS,
    ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (.of_forall fun _ ↦ measure_lt_top _ _), integral_uniformOn_finset, card_range,
    smul_eq_mul, div_eq_inv_mul, Nat.cast_succ]
  simp only [F, measureReal_def, Set.preimage, Set.mem_Iic, Set.mem_ofPred_eq]

end History

end TauCeti.RandomRecursiveTree
