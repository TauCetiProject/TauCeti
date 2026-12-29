/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Trotter formula in the unit group

For a curve through one, the derivative at zero determines the limit of the
rescaled powers. Apply this result to the product of two exponential curves.
The product of `n` pairs of steps of size `1 / n` tends to the exponential of the sum.
-/

public section

open Filter Topology
open NormedSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Let a curve in the units of a complete real normed algebra start at one with
velocity `x`. Its value at time `t / n`, raised to the power `n`, tends to the
exponential of `t • x`. -/
theorem tendsto_pow_div_of_hasDerivAt {u : ℝ → Aˣ} {x : A} (hu : u 0 = 1)
    (hf : HasDerivAt (fun s ↦ (u s : A)) x 0) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ u (t / n) ^ n) atTop (𝓝 (expUnit (t • x))) := by
  let f (s : ℝ) := (u s : A)
  have h0 : f 0 = 1 := by simp [f, hu]
  have he : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp (ContinuousLinearEquiv.refl ℝ A) 0
  have hl : HasFDerivAt L (1 : A →L[ℝ] A) (f 0) := by
    rw [h0, ← exp_zero (𝔸 := A)]
    exact he.to_localInverse.hasFDerivAt
  have hz : (L ∘ f) 0 = 0 := by
    rw [Function.comp_apply, h0, ← exp_zero]
    exact he.localInverse_apply_image
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), exp ((L ∘ f) t) = f t := by
    have hh : Tendsto f (𝓝 0) (𝓝 (exp 0)) := by
      rw [exp_zero, ← h0]
      exact hf.continuousAt
    exact hh.eventually he.eventually_right_inverse
  have hd : HasDerivAt (L ∘ f) x 0 := hl.comp_hasDerivAt 0 hf
  have ht := hd.tendsto_nsmul_sub_add_div t
  simp only [zero_add, hz, sub_zero] at ht
  refine ((continuous_expUnit.tendsto _).comp ht).congr' ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat t).eventually hi] with n hn
  rw [Function.comp_apply]
  apply Units.ext
  rw [expUnit_coe, exp_nsmul, Units.val_pow_eq_pow_val, hn]

/-- The `n`-th power of `expUnit (x/n) * expUnit (y/n)` tends to `expUnit (x + y)`. -/
theorem tendsto_expUnit_smul_mul_expUnit_smul_pow (x y : A) :
    Tendsto (fun n : ℕ ↦ (TauCeti.expUnit ((1 / (n : ℝ)) • x) *
      TauCeti.expUnit ((1 / (n : ℝ)) • y)) ^ n) atTop (𝓝 (TauCeti.expUnit (x + y))) := by
  let u (t : ℝ) := expUnit (t • x) * expUnit (t • y)
  have h0 : u 0 = 1 := by simp [u]
  have hd : HasDerivAt (fun t ↦ (u t : A)) (x + y) 0 := by
    simp only [u, Units.val_mul, expUnit_coe]
    simpa only [zero_smul, exp_zero, one_mul, mul_one] using
      (hasDerivAt_exp_smul_const x (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const y (0 : ℝ))
  simpa only [one_smul] using tendsto_pow_div_of_hasDerivAt h0 hd 1

end TauCeti
