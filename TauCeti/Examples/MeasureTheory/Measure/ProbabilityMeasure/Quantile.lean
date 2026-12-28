/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Quantile
public import TauCeti.Probability.Distributions.Bernoulli.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Checks: Skorokhod's representation theorem on the real line

These examples check `TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Quantile`.

* Weakly convergent laws on `ℝ`, indexed by any type and along any filter, are the laws of random
  variables on `[0, 1]` that converge almost surely: their quantile functions.
* The quantile function of the normal law `N(0, 1 + 1 / n)` is `√(1 + 1 / n)` times that of
  `N(0, 1)`, and converges to it at every level of `(0, 1)`. Hence these laws converge weakly to
  `N(0, 1)`.
* Convergence at every level of `(0, 1)` fails in general. The Bernoulli laws of parameter
  `1 / 2 + 1 / (n + 2)` converge weakly to that of parameter `1 / 2`, but their quantiles at level
  `1 / 2` are `1`, and that of the limit is `0`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

public section

namespace TauCeti.Examples.ProbabilityMeasureQuantile

/-- **Skorokhod's representation on the real line**, along any filter, with the quantile functions
as random variables on `[0, 1]`. -/
example {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : Tendsto P l (𝓝 Q)) :
    ∃ (Y : ι → unitInterval → ℝ) (Y₀ : unitInterval → ℝ),
      (∀ i, HasLaw (Y i) (P i)) ∧ HasLaw Y₀ Q ∧
        ∀ᵐ u, Tendsto (fun i ↦ Y i u) l (𝓝 (Y₀ u)) :=
  ⟨_, _, fun i ↦ (P i : Measure ℝ).measurePreserving_quantile_unitInterval.hasLaw,
    (Q : Measure ℝ).measurePreserving_quantile_unitInterval.hasLaw,
    ProbabilityMeasure.ae_tendsto_quantile_unitInterval_of_tendsto h⟩

/-! ### Normal laws -/

/-- The quantile function of `N(0, 1 + 1 / n)` is `√(1 + 1 / n)` times that of `N(0, 1)`. In Lean
`1 / 0 = 0`, so for `n = 0` the law is `N(0, 1)`. -/
example (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (gaussianReal 0 (1 + 1 / n)).quantile u =
      √(1 + 1 / (n : ℝ)) * (gaussianReal 0 1).quantile u := by
  rw [Probability.quantile_gaussianReal_eq_add_mul 0 _ hu]
  simp

/-- The quantile functions of `N(0, 1 + 1 / n)` converge to that of `N(0, 1)` at every level of
`(0, 1)`, which gives weak convergence of the laws. -/
example :
    (∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ (gaussianReal 0 (1 + 1 / n)).quantile u) atTop
      (𝓝 ((gaussianReal 0 1).quantile u))) ∧
    Tendsto (fun n : ℕ ↦ (gaussianReal 0 (1 + 1 / n)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hvar : Tendsto (fun n : ℕ ↦ (1 + 1 / n : ℝ≥0)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add 1
  have hq (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun n : ℕ ↦ (gaussianReal 0 (1 + 1 / n)).quantile u) atTop
        (𝓝 ((gaussianReal 0 1).quantile u)) :=
    ((Probability.continuous_quantile_gaussianReal hu).tendsto (0, 1)).comp
      (tendsto_const_nhds.prodMk_nhds hvar)
  exact ⟨hq, ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_quantile.2
    fun u hu _ ↦ by simpa only [Measure.coe_toProbabilityMeasure] using hq u hu⟩

/-! ### Bernoulli laws -/

/-- There are weakly convergent laws whose quantiles at the level `1 / 2` do not converge to that of
the limit. The witnesses are the Bernoulli laws of parameters `1 / 2 + 1 / (n + 2)`, with limit the
Bernoulli law of parameter `1 / 2`. -/
example : ∃ (P : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ), Tendsto P atTop (𝓝 Q) ∧
    (∀ n, (P n : Measure ℝ).quantile (1 / 2) = 1) ∧ (Q : Measure ℝ).quantile (1 / 2) = 0 := by
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hle (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith [n.cast_nonneg (α := ℝ)]
  let p (n : ℕ) : unitInterval :=
    ⟨1 / 2 + 1 / ((n : ℝ) + 2), by linarith [hpos n], by linarith [hle n]⟩
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq (r : unitInterval) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
      Ber((1 : ℝ), 0, r).quantile u = if u ≤ 1 - (r : ℝ) then 0 else 1 :=
    Probability.quantile_bernoulliMeasure_of_ge zero_le_one hu
  have hp₀ : 1 - (p₀ : ℝ) = 1 / 2 := by norm_num [p₀]
  have hp (n : ℕ) : 1 - (p n : ℝ) = 1 / 2 - 1 / ((n : ℝ) + 2) := by
    simp only [p]
    ring
  have hlim : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa only [hp, Function.comp_def, Nat.cast_add, Nat.cast_ofNat, sub_zero] using
      h.const_sub (1 / 2)
  refine ⟨fun n ↦ Ber((1 : ℝ), 0, p n).toProbabilityMeasure,
    Ber((1 : ℝ), 0, p₀).toProbabilityMeasure, ?_, fun n ↦ ?_, ?_⟩
  · -- At a level other than `1 / 2`, the quantiles are eventually constant.
    refine ProbabilityMeasure.tendsto_of_tendsto_quantile_of_dense
      (fun u _ ↦ dense_compl_singleton (1 / 2 : ℝ) u) fun u hne hu ↦ tendsto_const_nhds.congr' ?_
    simp only [Measure.coe_toProbabilityMeasure, hq _ hu, hp₀]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hlim.eventually_const_lt hlt] with n hn
      rw [ite_eq_left hn.le, ite_eq_left hlt.le]
    · filter_upwards [hlim.eventually_lt_const hgt] with n hn
      rw [ite_eq_right hn.not_ge, ite_eq_right hgt.not_ge]
  · have hn : 1 - (p n : ℝ) < 1 / 2 := by linarith [hp n, hpos n]
    rw [Measure.coe_toProbabilityMeasure, hq _ (by norm_num), ite_eq_right hn.not_ge]
  · rw [Measure.coe_toProbabilityMeasure, hq _ (by norm_num), hp₀, ite_eq_left le_rfl]

end TauCeti.Examples.ProbabilityMeasureQuantile
