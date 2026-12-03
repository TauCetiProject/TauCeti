/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Fixed points of contractions of Sobolev spaces at two exponents

Regularity arguments for strong solutions often produce a solution as the fixed point of a
contraction of `W^{k,p}(Ω)`, and the same construction run in `W^{k,r}(Ω)` produces a fixed point
there. This file proves that the two fixed points are the same function when the two contractions
are compatible: if `Φₚ` and `Φᵣ` send elements with almost everywhere equal values to elements
with almost everywhere equal values, then their fixed points have almost everywhere equal values
(`TauCeti.Wkp.value_ae_eq_of_contractingWith`). Both fixed points are limits of the iterates of
`0`, which have equal values by induction, and limits in `Lᵖ` and in `L^r` are both limits in
measure.

This is how a solution in `W^{k,p}(Ω)` is shown to lie in `W^{k,r}(Ω)`: if it is the fixed point of
`Φₚ`, it agrees with the fixed point of `Φᵣ`.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

namespace Wkp

/-- **Fixed points of compatible contractions agree across exponents.** Let `Φₚ` and `Φᵣ` be
contractions of `W^{k,p}(Ω)` and `W^{k,r}(Ω)` such that whenever `z₁` and `z₂` have almost
everywhere equal values, so do `Φₚ z₁` and `Φᵣ z₂`. Then fixed points `u` of `Φₚ` and `v` of `Φᵣ`
have almost everywhere equal values on `Ω`. -/
theorem value_ae_eq_of_contractingWith {k : ℕ} {Φp : Wkp mu Omega p k → Wkp mu Omega p k}
    {Φr : Wkp mu Omega r k → Wkp mu Omega r k} {Kp Kr : ℝ≥0} (hΦp : ContractingWith Kp Φp)
    (hΦr : ContractingWith Kr Φr)
    (hΦ : ∀ z₁ z₂, (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega] value k z₂ →
      (value k (Φp z₁) : E → ℝ) =ᵐ[mu.restrict Omega] value k (Φr z₂))
    {u : Wkp mu Omega p k} {v : Wkp mu Omega r k} (hu : Function.IsFixedPt Φp u)
    (hv : Function.IsFixedPt Φr v) :
    (value k u : E → ℝ) =ᵐ[mu.restrict Omega] value k v := by
  -- The iterates from `0` have almost everywhere equal values.
  have hiter : ∀ n, (value k (Φp^[n] 0) : E → ℝ) =ᵐ[mu.restrict Omega] value k (Φr^[n] 0) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, value_zero']
      exact (Lp.coeFn_zero ℝ p _).trans (Lp.coeFn_zero ℝ r _).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hΦ _ _ ih
  have hp := hΦp.tendsto_iterate_fixedPoint 0
  have hr := hΦr.tendsto_iterate_fixedPoint 0
  rw [← hΦp.fixedPoint_unique hu] at hp
  rw [← hΦr.fixedPoint_unique hv] at hr
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp (tendsto_value hp)).congr_left hiter)
    (tendstoInMeasure_of_tendsto_Lp (tendsto_value hr))

end Wkp

end TauCeti
