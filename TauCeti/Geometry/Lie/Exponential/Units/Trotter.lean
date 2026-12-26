/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Analysis.Normed.Algebra.BCH.Local
import TauCeti.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Trotter formula in the unit group

Alternate two exponential steps of size `1 / n`. The product of `n` such pairs tends
to the exponential of the sum.
-/

public section

open Filter Topology
open NormedSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The `n`-th power of `expUnit (x/n) * expUnit (y/n)` tends to `expUnit (x + y)`. -/
theorem tendsto_expUnit_smul_mul_expUnit_smul_pow (x y : A) :
    Tendsto (fun n : ℕ ↦ (TauCeti.expUnit ((1 / (n : ℝ)) • x) *
      TauCeti.expUnit ((1 / (n : ℝ)) • y)) ^ n) atTop (𝓝 (TauCeti.expUnit (x + y))) := by
  let f (t : ℝ) := exp (t • x) * exp (t • y)
  have hf : Tendsto f (𝓝 0) (𝓝 1) := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa [f] using hc.tendsto 0
  have hd (z : A) : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const z
  have hl : HasDerivAt (fun t ↦ log (f t)) (x + y) 0 := by
    exact (hasStrictFDerivAt_localBCH_representative A ℝ).hasFDerivAt.comp_hasDerivAt_of_eq
      0 ((hd x).prodMk (hd y)) (by simp)
  have ht : Tendsto (fun n : ℕ ↦ n • log (f (1 / (n : ℝ)))) atTop (𝓝 (x + y)) := by
    simpa only [zero_add, show f 0 = 1 by simp [f], log_one, sub_zero, one_smul] using
      hl.tendsto_nsmul_sub_add_div 1
  refine ((continuous_expUnit.tendsto _).comp ht).congr' ?_
  filter_upwards [(hf.comp (tendsto_const_div_atTop_nhds_zero_nat 1)).eventually
    (eventually_exp_log A)] with n hn
  rw [Function.comp_apply, ← Nat.cast_smul_eq_nsmul ℝ, expUnit_natCast_smul]
  congr 1
  apply Units.ext
  rw [expUnit_coe, Units.val_mul, expUnit_coe, expUnit_coe]
  exact hn

end TauCeti
