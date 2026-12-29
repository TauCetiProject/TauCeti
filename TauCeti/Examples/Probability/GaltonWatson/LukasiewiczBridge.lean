/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.LukasiewiczBridge
public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Cond

/-!
# Examples: the Łukasiewicz bridge

The Łukasiewicz bridge is the path of `n` independent offspring numbers conditioned on having sum
`n - 1`.

* `ν = ½ δ₀ + ½ δ₂` has span `2`. For even `n` the conditioning is on a null event, and the
  conditioned law is the zero measure. With `a = 0` and `F = 1` the two means compared in
  `TauCeti.Probability.eventually_abs_integral_stopAt_lukasiewiczPath_sub_le` are then `0` and `1`,
  so its hypothesis of span `1` is needed.
* For geometric offspring of parameter `p ≠ 0`, any two words of length `n` and sum `n - 1` have the
  same mass under the conditioned law. For `p = ½` the variance is `2`, and the path of the
  conditioned letters divided by `√(2 n)` converges to the Brownian bridge.
* At a fixed time `a`, the rescaled bridge converges in distribution to the centred Gaussian law of
  variance `a (1 - a)`, which is the point mass at `0` for `a = 0` and `a = 1`.
* For `ν = ½ δ₀ + ½ δ₂`, of mean `1`, variance `1` and span `2`, the bridges stopped at a time `a`
  do not converge in distribution to any random path, for any scales, since the conditioned law is
  the zero measure for even `n`. For `a = 1` these are the bridges themselves.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory unitInterval
open TauCeti.Examples.GaltonWatsonLocalLimit
open scoped BoundedContinuousFunction Topology

namespace TauCeti.Examples.LukasiewiczBridge

/-- Letters `0` and `2` do not add up to `n - 1` for even `n`. -/
theorem cond_binary_eq_zero {n : ℕ} (hn : Even n) :
    (Measure.pi fun _ : Fin n ↦ GaltonWatsonConditionedTree.binary)[|{x | ∑ i, x i + 1 = n}] =
      0 := by
  have hbinary : ∀ᵐ k ∂GaltonWatsonConditionedTree.binary, Even k := by
    simp [bernoulliMeasure_def, ae_add_measure_iff, ae_smul_measure]
  refine cond_eq_zero.2 (.inr (measure_eq_zero_iff_ae_notMem.2 ?_))
  filter_upwards [ae_pi_of_ae fun _ : Fin n ↦ hbinary] with x hx hsum
  exact Nat.not_even_iff_odd.2 (hsum ▸ (Finset.even_sum _ fun i _ ↦ hx i).add_one) hn

/-- For `ν = ½ δ₀ + ½ δ₂` and even `n`, the two means compared in
`eventually_abs_integral_stopAt_lukasiewiczPath_sub_le` differ by `1` at `a = 0` and `F = 1`, for
every scale `c` of the path. -/
example {n : ℕ} (hn : Even n) (c : ℝ) :
    let P := Measure.pi fun _ : Fin n ↦ GaltonWatsonConditionedTree.binary
    let X : (Fin n → ℕ) → C(I, ℝ) := fun x ↦ interpolate n fun j ↦
      (List.ofFn x).lukasiewiczPath j / c
    |∫ _, (1 : ℝ) ∂P[|{x | ∑ i, x i + 1 = n}] -
        ∫ x, 1 * (gaussianPDFReal (X x 0) (1 - ((0 : I) : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0)
          ∂P| = 1 := by
  intro P X
  have hX (x : Fin n → ℕ) : X x 0 = 0 := by simp [X]
  simp [P, hX, cond_binary_eq_zero hn, (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne']

/-- For geometric offspring of parameter `p ≠ 0`, two words of length `n` and sum `n - 1` have the
same probability under the conditioned law. For `p = 1` and `n ≥ 2` this probability is `0`. -/
example {p : unitInterval} (hp : p ≠ 0) {n : ℕ} {x y : Fin n → ℕ} (hx : ∑ i, x i + 1 = n)
    (hy : ∑ i, y i + 1 = n) :
    (Measure.pi fun _ : Fin n ↦ geometricMeasure p)[|{x | ∑ i, x i + 1 = n}].real {x} =
      (Measure.pi fun _ : Fin n ↦ geometricMeasure p)[|{x | ∑ i, x i + 1 = n}].real {y} := by
  classical
  simp only [cond_pi_real_singleton, Set.mem_ofPred_eq, hx, hy, ite_true,
    geometricMeasure_real_singleton hp, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Nat.succ_injective (hx.trans hy.symm)]

section Limit

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {b : Ω → C(I, ℝ)}

/-- For geometric offspring of parameter `½`, the scale of the Łukasiewicz bridge is `√(2 n)`. -/
example (hb : IsBrownianBridge b P) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, F (interpolate n fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / √(2 * n))
          ∂(Measure.pi fun _ : Fin n ↦ geometricMeasure half)[|{x | ∑ i, x i + 1 = n}]) atTop
      (𝓝 (∫ ω, F (b ω) ∂P)) := by
  simpa [variance_geometricMeasure_half] using
    tendsto_integral_interpolate_lukasiewiczPath_cond offspringMean_geometricMeasure_half
      (by simp [variance_geometricMeasure_half]) offspringSpan_geometricMeasure_half hb F

/-- At a time `a`, the rescaled Łukasiewicz bridge converges in distribution to the centred Gaussian
law of variance `a (1 - a)`. For `a = 0` and `a = 1` the limit is the point mass at `0`. -/
example (hmean : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) (a : I) (G : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, G (interpolate n (fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / (√(Var[fun k : ℕ ↦ (k : ℝ); ν]) * √(n : ℝ))) a)
          ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + 1 = n}]) atTop
      (𝓝 (∫ y, G y ∂gaussianReal 0 (toNNReal a * toNNReal (σ a)))) := by
  obtain ⟨Q, hQ⟩ := exists_isBrownianBridge
  have hlaw := (hasLaw_eval_standardBrownianBridgeMeasure a).comp hQ.hasLaw
  rw [← hlaw.integral_comp G.continuous.aestronglyMeasurable]
  simpa using tendsto_integral_interpolate_lukasiewiczPath_cond hmean hvar hspan hQ
    (G.compContinuous ⟨fun f : C(I, ℝ) ↦ f a, continuous_eval_const a⟩)

/-- The law `ν = ½ δ₀ + ½ δ₂` has mean `1` (`offspringMean_binary`), variance `1`
(`variance_binary`) and span `2` (`offspringSpan_binary`). For no scales `c n` do the means of every
bounded continuous `F` converge to its mean for a random path `b` stopped at `a`: this fails for
`F = 1`. For `a = 1` the paths are not stopped. So the hypothesis of span `1` is needed. -/
example [IsProbabilityMeasure P] (a : I) (c : ℕ → ℝ) :
    ¬ ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun n : ℕ ↦ ∫ x, F (stopAt a (interpolate n fun j ↦
        ((List.ofFn x).lukasiewiczPath j : ℝ) / c n))
          ∂(Measure.pi fun _ : Fin n ↦ GaltonWatsonConditionedTree.binary)[|{x | ∑ i, x i + 1 = n}])
        atTop (𝓝 (∫ ω, F (stopAt a (b ω)) ∂P)) := by
  intro h
  have h1 := (h 1).comp (tendsto_id.const_mul_atTop' two_pos)
  have h0 (n : ℕ) := cond_binary_eq_zero (even_two_mul n)
  simp [Function.comp_def, h0] at h1

end Limit

end TauCeti.Examples.LukasiewiczBridge
