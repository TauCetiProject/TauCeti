/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
public import TauCeti.Probability.GaltonWatson.LocalLimit.DomainOfAttraction
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Examples: the size of a BGW tree and the centering of the offspring sums

For the offspring law `½ δ₀ + ½ δ₂`, of mean `1`, variance `1` and span `2`, let `Sₙ` be the sum of
`n` independent offspring numbers.

* `(Sₙ - n) / √n` converges in distribution to `N(0, 1)`, of density `g`, and
  `n √n P(|T| = n) → 2 g(0) = 2 / √(2π)` along the odd `n`.
* `(Sₙ - (n + √n)) / √n` converges in distribution to `N(-1, 1)`, of density `h`. The limit of
  `n √n P(|T| = n)` is `2 h(-1) = 2 / √(2π)` again, and not `2 h(0) = 2 e^(-1/2) / √(2π)`. This is
  the role of the limit `y` of `(b n - n) / a n` in
  `ProbabilityTheory.iIndepFun.tendsto_mul_bgwLaw_vertexCount_of_tendstoInDistribution`, here with
  `b n = n + √n` and `a n = √n`.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.GaltonWatsonLocalLimitDomainOfAttraction

open GaltonWatsonConditionedTree (binary offspringSpan_binary)
open GaltonWatsonLocalLimit (variance_binary)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ}

/-- The central limit theorem for independent offspring numbers of law `½ δ₀ + ½ δ₂`, with the
centering `n - y √n`: the limit law is `N(y, 1)`. -/
theorem tendstoInDistribution_sum_binary (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) binary P) (y : ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - (n - y * √(n : ℝ))) / √(n : ℝ))
      atTop id (fun _ ↦ P) (gaussianReal y 1) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hmeas (i : ℕ) : AEMeasurable (fun ω ↦ (ξ i ω : ℝ)) P :=
    hcast.comp_aemeasurable (hlaw i).aemeasurable
  have hvar : Var[fun ω ↦ (ξ 0 ω : ℝ); P] = 1 :=
    ((hlaw 0).variance_comp hcast.aemeasurable).trans variance_binary
  have hmean : ∫ ω, (ξ 0 ω : ℝ) ∂P = 1 :=
    ((hlaw 0).integral_comp hcast.aestronglyMeasurable).trans <| by
      rw [integral_bernoulliMeasure]
      norm_num
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω ↦ (ξ i ω : ℝ)) HasLaw.id
    (memLp_two_of_variance_ne_zero (hmeas 0).aestronglyMeasurable (by simp [hvar]))
    (hindep.comp _ fun _ ↦ hcast) fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp
      hcast).continuous_comp (continuous_add_const y)
  refine hclt.congr_map (fun n ↦ by fun_prop) aemeasurable_id ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1 with ω
    have : 0 < √(n : ℝ) := by positivity
    simp only [Function.comp_apply, hmean]
    field_simp
    ring
  · simp [hvar, gaussianReal_map_add_const]

/-- For the offspring law `½ δ₀ + ½ δ₂`, `n √n P(|T| = n) → 2 / √(2π)` along the odd `n`. This is
the theorem with the centering `n`, for which the limit law is `N(0, 1)`. -/
theorem tendsto_mul_bgwLaw_binary :
    Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
        (bgwLaw binary).real {T : LocallyFiniteTree | T.vertexCount = n})
      (atTop ⊓ 𝓟 {n | n ≡ 1 [MOD 2]}) (𝓝 (2 / √(2 * Real.pi))) := by
  have hiid := binary.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have h := hiid.iIndepFun.tendsto_mul_bgwLaw_vertexCount_of_tendstoInDistribution hiid.hasLaw
    (a := fun n ↦ √(n : ℝ)) ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
    (not_isDegenerate_of_nullSingletonClass _)
    (tendstoInDistribution_sum_binary hiid.iIndepFun hiid.hasLaw 0) (y := 0) (by simp)
  simpa [offspringSpan_binary, charFunDensity_gaussianReal, gaussianPDFReal_self, div_eq_mul_inv]
    using h

/-- With the centering `n + √n`, the limit law is `N(-1, 1)`. If `h` is its density, then
`n √n P(|T| = n)` tends to `2 h(-1)` along the odd `n`, and not to `2 h(0)`. -/
example (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) binary P) :
    TendstoInDistribution
        (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - (n + √(n : ℝ))) / √(n : ℝ))
        atTop id (fun _ ↦ P) (gaussianReal (-1) 1) ∧
      Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
          (bgwLaw binary).real {T : LocallyFiniteTree | T.vertexCount = n})
        (atTop ⊓ 𝓟 {n | n ≡ 1 [MOD 2]}) (𝓝 (2 * gaussianPDFReal (-1) 1 (-1))) ∧
      ¬ Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
          (bgwLaw binary).real {T : LocallyFiniteTree | T.vertexCount = n})
        (atTop ⊓ 𝓟 {n | n ≡ 1 [MOD 2]}) (𝓝 (2 * gaussianPDFReal (-1) 1 0)) := by
  have hconv : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - (n + √(n : ℝ))) / √(n : ℝ))
      atTop id (fun _ ↦ P) (gaussianReal (-1) 1) := by
    simpa using tendstoInDistribution_sum_binary hindep hlaw (-1)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ by positivity
  have := nullSingletonClass_gaussianReal (μ := -1) one_ne_zero
  have hlim := hindep.tendsto_mul_bgwLaw_vertexCount_of_tendstoInDistribution hlaw hpos
    (not_isDegenerate_of_nullSingletonClass _) hconv (y := 1)
    (tendsto_const_nhds.congr' (hpos.mono fun n hn ↦ by simp [hn.ne']))
  rw [offspringSpan_binary, charFunDensity_gaussianReal, Nat.cast_ofNat] at hlim
  refine ⟨hconv, hlim, fun h ↦ ?_⟩
  have : NeBot (atTop ⊓ 𝓟 {n | n ≡ 1 [MOD 2]}) :=
    frequently_mem_iff_neBot.1 (Nat.frequently_modEq two_ne_zero 1)
  have heq := tendsto_nhds_unique h hlim
  simp [gaussianPDFReal, Real.sqrt_eq_zero', Real.pi_pos.not_ge] at heq

end TauCeti.Examples.GaltonWatsonLocalLimitDomainOfAttraction
