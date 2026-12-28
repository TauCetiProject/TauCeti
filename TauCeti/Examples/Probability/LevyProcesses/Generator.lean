/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Generator
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.LevyProcesses.Poisson.Basic

/-!
# Examples for the generator of a Lévy process

The generator limit `TauCeti.IsLevyProcessInLaw.tendstoUniformly_generator` for three processes:
the generator is `f'' / 2` for Brownian motion, `r (f (x + 1) - f x)` for a Poisson process of rate
`r`, and `b f'` for the deterministic drift `t ↦ b t`.

For `f x = exp (-x ^ 2)` the generator is then compared with a derivative at `t = 0` that is
computed without the generator:

* for the standard Poisson process at `x = 1 / 2`, both are `exp (-9 / 4) - exp (-1 / 4)`. With the
  drift `0` in place of `1`, the generator is `exp (-9 / 4)`: the drift of a triplet depends on the
  truncation `1_{|y| ≤ 1}`;
* for Brownian motion, `E f (x + B t) = (1 + 2 t) ^ (-1 / 2) exp (-x ^ 2 / (1 + 2 t))`, and both are
  `(2 x ^ 2 - 1) exp (-x ^ 2)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Nat SchwartzMap Topology

namespace TauCeti.Examples.LevyGenerator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The generator limit for three processes -/

/-- The generator of Brownian motion is `f'' / 2`. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (f : 𝓢(ℝ, ℝ)) :
    TendstoUniformly (fun (t : ℝ≥0) x ↦ (t : ℝ)⁻¹ * (∫ ω, f (x + B t ω) ∂P - f x))
      (fun x ↦ iteratedDeriv 2 f x / 2) (𝓝[>] 0) := by
  have hT : HasLevyTriplet (P.map (B 1)) (.gaussian 0 1) :=
    hasLevyTriplet_gaussian_iff.2 (hB.hasLaw_eval 1).map_eq
  convert (IsLevyProcessInLaw.of_isPreBrownianReal hB hm).tendstoUniformly_generator hT f using 1
  ext x
  simp [div_eq_inv_mul]

/-- The generator of the Poisson process of rate `r` is `r (f (x + 1) - f x)`. -/
example {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} {N : ℝ≥0 → Ω → ℝ}
    (hN : TauCeti.Probability.IsFilteredPoissonProcess ℱ r N P) (f : 𝓢(ℝ, ℝ)) :
    TendstoUniformly (fun (t : ℝ≥0) x ↦ (t : ℝ)⁻¹ * (∫ ω, f (x + N t ω) ∂P - f x))
      (fun x ↦ r * (f (x + 1) - f x)) (𝓝[>] 0) := by
  have hT : HasLevyTriplet (P.map (N 1)) (.poisson r) :=
    hasLevyTriplet_poisson_iff.2 (by simpa using (hN.hasLaw_eval 1).map_eq)
  convert hN.isLevyProcessInLaw.tendstoUniformly_generator hT f using 1
  ext x
  simp [NNReal.smul_def]

/-- The generator of the deterministic drift `t ↦ b t` is `b f'`. -/
example (b : ℝ) (f : 𝓢(ℝ, ℝ)) :
    TendstoUniformly (fun (t : ℝ≥0) x ↦ (t : ℝ)⁻¹ * (f (x + b * t) - f x))
      (fun x ↦ b * deriv f x) (𝓝[>] 0) := by
  have hX := (IsLevyProcess.drift (P := Measure.dirac ()) b).toIsLevyProcessInLaw
  have hT : HasLevyTriplet ((Measure.dirac ()).map fun _ ↦ b * (1 : ℝ≥0)) (.gaussian b 0) :=
    hasLevyTriplet_gaussian_iff.2 (by simp)
  convert hX.tendstoUniformly_generator hT f using 1
  · simp
  · ext x
    simp

/-! ### A Poisson value -/

/-- For the standard Poisson process, with triplet `(1, 0, δ₁)`, and `f x = exp (-x ^ 2)`, the
generator at `1 / 2` is `f (3 / 2) - f (1 / 2) = exp (-9 / 4) - exp (-1 / 4)`. -/
example : levyGenerator (.poisson 1) (fun x ↦ Real.exp (-x ^ 2)) (1 / 2) =
    Real.exp (-9 / 4) - Real.exp (-1 / 4) := by
  rw [levyGenerator_poisson, one_smul]
  norm_num

/-- With the drift `0` in place of `1`, the generator is `exp (-9 / 4)`. This differs from the
value for the Poisson process by `f' (1 / 2) = -exp (-1 / 4)`. -/
example : levyGenerator { LevyTriplet.poisson 1 with drift := 0 }
    (fun x ↦ Real.exp (-x ^ 2)) (1 / 2) = Real.exp (-9 / 4) := by
  rw [levyGenerator_apply, (hasDerivAt_pow 2 _).fun_neg.exp.deriv]
  norm_num [Real.truncate_apply]

/-- The Poisson average `∑ k, exp (-t) t ^ k / k! f (1 / 2 + k)` of `f x = exp (-x ^ 2)` has at
`t = 0` the derivative `exp (-9 / 4) - exp (-1 / 4)`, the value of the generator. -/
example : HasDerivAt
    (fun t : ℝ ↦ ∑' k : ℕ, Real.exp (-t) * t ^ k / k ! * Real.exp (-(1 / 2 + k) ^ 2))
    (Real.exp (-9 / 4) - Real.exp (-1 / 4)) 0 := by
  set c : ℕ → ℝ := fun k ↦ Real.exp (-(1 / 2 + k) ^ 2) / (k ! : ℝ)
  have hc (k : ℕ) : ‖c k‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ ((Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))).trans
      (mod_cast k.factorial_pos)) (by positivity)
  have hr : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    one_pos.trans_le (FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1) fun k ↦ by
      simpa using hc k)
  have hsum : HasDerivAt (fun t ↦ ∑' k, c k * t ^ k) (c 1) 0 := by
    convert TauCeti.hasDerivAt_tsum_mul_pow c (t := 0) (by simpa using hr) using 1
    rw [tsum_eq_single 1 fun k hk ↦ ?_]
    · simp
    · rcases k with _ | k <;> simp_all
  have h0 : ∑' k, c k * 0 ^ k = c 0 := by
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]
    simp
  convert (hasDerivAt_neg (0 : ℝ)).exp.fun_mul hsum using 1
  · ext t
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [c]
    ring
  · rw [h0]
    norm_num [c]
    ring

/-! ### A Brownian value -/

/-- For Brownian motion, with triplet `(0, 1, 0)`, and `f x = exp (-x ^ 2)`, the generator is
`f'' x / 2 = (2 x ^ 2 - 1) exp (-x ^ 2)`. -/
example (x : ℝ) : levyGenerator (.gaussian 0 1) (fun x ↦ Real.exp (-x ^ 2)) x =
    (2 * x ^ 2 - 1) * Real.exp (-x ^ 2) := by
  have h1 (x : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
    convert (hasDerivAt_pow 2 x).fun_neg.exp using 1
    ring
  have h2 : iteratedDeriv 2 (fun x : ℝ ↦ Real.exp (-x ^ 2)) x =
      (4 * x ^ 2 - 2) * Real.exp (-x ^ 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun x ↦ (h1 x).deriv]
    refine HasDerivAt.deriv ?_
    convert (((hasDerivAt_id' x).const_mul (-2)).fun_mul (h1 x)) using 1
    ring
  rw [levyGenerator_gaussian, h2]
  simp
  ring

/-- For Brownian motion `B` and `f x = exp (-x ^ 2)`,
`E f (x + B t) = (1 + 2 t) ^ (-1 / 2) exp (-x ^ 2 / (1 + 2 t))`. -/
example {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) (x : ℝ) :
    ∫ ω, Real.exp (-(x + B t ω) ^ 2) ∂P =
      (1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-x ^ 2 / (1 + 2 * t)) := by
  have h : HasLaw (fun ω ↦ x + B t ω) (gaussianReal x t) P := by
    simpa using gaussianReal_const_add (hB.hasLaw_eval t) x
  convert h.integral_exp_mul_sq_gaussianReal_noncentral (-1) using 1 <;> ring_nf

/-- The derivative of `t ↦ (1 + 2 t) ^ (-1 / 2) exp (-x ^ 2 / (1 + 2 t))` at `t = 0` is
`(2 x ^ 2 - 1) exp (-x ^ 2)`, the value of the generator. -/
example (x : ℝ) : HasDerivAt
    (fun t : ℝ ↦ (1 + 2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-x ^ 2 / (1 + 2 * t)))
    ((2 * x ^ 2 - 1) * Real.exp (-x ^ 2)) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1
  convert (h.rpow_const (p := -1 / 2) (by simp)).fun_mul
    ((h.fun_inv (by simp)).const_mul (-x ^ 2)).exp using 1
  · simp only [div_eq_mul_inv]
  · norm_num
    ring

end TauCeti.Examples.LevyGenerator
