/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Eigenfunctions of differentiation along a constant direction

For a differentiable map between real normed spaces the equation `Df(x) v = c • f(x)`
amounts to exponential scaling under translations by `t • v`. Consequently a positive
eigenvalue rules out even a bounded subsequence along each forward ray unless the map
vanishes. No completeness assumption on either space is needed.
-/

public section

open Filter

namespace Differentiable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- The eigenvalue equation for directional differentiation is equivalent to the scaling
law for translations. The direction and the eigenvalue may both be zero. -/
theorem fderiv_apply_eq_smul_iff (hf : Differentiable ℝ f) (v : E) (c : ℝ) :
    (∀ x, fderiv ℝ f x v = c • f x) ↔
      ∀ x (t : ℝ), f (x + t • v) = Real.exp (c * t) • f x := by
  have hd (x : E) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hf _).hasFDerivAt.comp_hasDerivAt t hl
  constructor
  · intro h x t
    have hsol (s : ℝ) : HasDerivAt (fun r : ℝ ↦ f (x + r • v)) (c • f (x + s • v)) s := by
      rw [← h]
      exact hd x s
    simpa using TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul
      (v := fun r : ℝ ↦ f (x + r • v)) (c := c) (s := 0) (t := t)
      (fun s _ ↦ (hsol s).hasDerivWithinAt)
  · intro h x
    have hl := hd x 0
    have hr := (((hasDerivAt_id' (0 : ℝ)).const_mul c).exp.smul_const (f x))
    rw [show (fun s : ℝ ↦ f (x + s • v)) = _ from funext (h x)] at hl
    simpa using hl.unique hr

/-- A positive directional eigenvalue forces a differentiable map to vanish if its norm
returns below some bound arbitrarily far out on each forward ray. The bound may vary
from one ray to another. -/
theorem eq_zero_of_fderiv_apply_eq_smul_of_frequently_le
    (hf : Differentiable ℝ f) {v : E} {c : ℝ} (hc : 0 < c)
    (hd : ∀ x, fderiv ℝ f x v = c • f x)
    (hb : ∀ x, ∃ C : ℝ, ∃ᶠ t : ℝ in atTop, ‖f (x + t • v)‖ ≤ C) :
    f = 0 := by
  funext x
  rw [Pi.zero_apply]
  by_contra hn
  obtain ⟨C, hC⟩ := hb x
  have hlim : Tendsto (fun t : ℝ ↦ ‖f (x + t • v)‖) atTop atTop := by
    simp only [(hf.fderiv_apply_eq_smul_iff v c).mp hd, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const
      (norm_pos_iff.mpr hn)
  obtain ⟨t, hle, hgt⟩ := (hC.and_eventually (hlim.eventually (eventually_gt_atTop C))).exists
  exact hgt.not_ge hle

end Differentiable
