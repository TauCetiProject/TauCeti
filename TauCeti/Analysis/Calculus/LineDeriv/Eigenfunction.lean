/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Eigenfunctions of a line derivative

The line derivative of `f` along `v` equals `c • f` everywhere if and only if translation
by `t • v` scales `f` by `exp (c * t)`. A positive eigenvalue therefore forces `f` to vanish
if its norm returns below a bound arbitrarily far along every forward ray. The bound can
depend on the ray. No topology on the source module or completeness of the target is needed.
-/

public section

open Filter

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- The line derivative eigenvalue equation is equivalent to exponential scaling along
the line. The direction and the eigenvalue may both be zero. -/
theorem forall_hasLineDerivAt_smul_iff (v : E) (c : ℝ) :
    (∀ x, HasLineDerivAt ℝ f (c • f x) x v) ↔
      ∀ x (t : ℝ), f (x + t • v) = Real.exp (c * t) • f x := by
  constructor
  · intro h x t
    simpa using eq_exp_smul_of_hasDerivWithinAt_smul
      (v := fun r : ℝ ↦ f (x + r • v)) (c := c) (s := 0) (t := t)
      (fun r _ ↦ (h (x + r • v)).hasDerivAt_add_smul.hasDerivWithinAt)
  · intro h x
    refine HasDerivAt.hasLineDerivAt_of_add_smul
      (g := fun t : ℝ ↦ Real.exp (c * t) • f x) (c := 0) ?_ ?_
    · simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul c).exp.smul_const (f x)
    · exact .of_forall fun t ↦ by simpa using h x t

/-- A bounded subsequence on each forward ray rules out a nonzero eigenfunction of the
line derivative with positive eigenvalue. -/
theorem eq_zero_of_hasLineDerivAt_smul_of_frequently_le {v : E} {c : ℝ} (hc : 0 < c)
    (hd : ∀ x, HasLineDerivAt ℝ f (c • f x) x v)
    (hb : ∀ x, ∃ C : ℝ, ∃ᶠ t : ℝ in atTop, ‖f (x + t • v)‖ ≤ C) :
    f = 0 := by
  funext x
  rw [Pi.zero_apply]
  by_contra hn
  obtain ⟨C, hC⟩ := hb x
  have hlim : Tendsto (fun t : ℝ ↦ ‖f (x + t • v)‖) atTop atTop := by
    simp only [(forall_hasLineDerivAt_smul_iff v c).mp hd, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const
      (norm_pos_iff.mpr hn)
  obtain ⟨t, hle, hgt⟩ := (hC.and_eventually (hlim.eventually (eventually_gt_atTop C))).exists
  exact hgt.not_ge hle

end TauCeti
