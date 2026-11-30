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
# Fixed points of compatible contractions of `W^{k,p}`

Let `Φp` and `Φr` be contractions of `W^{k,p}(Ω)` and `W^{k,r}(Ω)` which preserve almost everywhere
equality of values. This file proves that their fixed points have almost everywhere equal values
(`TauCeti.Wkp.value_ae_eq_of_contractingWith`). This is how a solution of an equation that is the
fixed point of a contraction for two exponents is shown to lie in both spaces.

The iterates from `0` in the two spaces have almost everywhere equal values. They converge in
`W^{k,p}(Ω)` and `W^{k,r}(Ω)` to the two fixed points, so their values converge in measure to the
values of both fixed points, which therefore agree almost everywhere.
-/

public section

namespace TauCeti

namespace Wkp

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] {k : ℕ}

/-- **Fixed points of compatible contractions in two Sobolev spaces.** Let `Φp` and `Φr` be
contractions of `W^{k,p}(Ω)` and `W^{k,r}(Ω)` which preserve almost everywhere equality of values:
`Φp z₁` and `Φr z₂` have almost everywhere equal values whenever `z₁` and `z₂` have. Then their
fixed points have almost everywhere equal values. -/
theorem value_ae_eq_of_contractingWith {Φp : Wkp mu Omega p k → Wkp mu Omega p k}
    {Φr : Wkp mu Omega r k → Wkp mu Omega r k} {Kp Kr : ℝ≥0}
    (hΦp : ContractingWith Kp Φp) (hΦr : ContractingWith Kr Φr)
    (hΦ : ∀ z₁ z₂, (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega] value k z₂ →
      (value k (Φp z₁) : E → ℝ) =ᵐ[mu.restrict Omega] value k (Φr z₂))
    {u : Wkp mu Omega p k} (hu : Function.IsFixedPt Φp u)
    {v : Wkp mu Omega r k} (hv : Function.IsFixedPt Φr v) :
    (value k u : E → ℝ) =ᵐ[mu.restrict Omega] value k v := by
  -- The iterates from `0` have almost everywhere equal values.
  have hiter : ∀ n,
      (value k (Φp^[n] 0) : E → ℝ) =ᵐ[mu.restrict Omega] value k (Φr^[n] 0) := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, value_zero']
      exact (Lp.coeFn_zero ℝ p _).trans (Lp.coeFn_zero ℝ r _).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hΦ _ _ ih
  have hlimp := hΦp.tendsto_iterate_fixedPoint 0
  rw [← hΦp.fixedPoint_unique hu] at hlimp
  have hlimr := hΦr.tendsto_iterate_fixedPoint 0
  rw [← hΦr.fixedPoint_unique hv] at hlimr
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp (tendsto_value hlimp))
    ((tendstoInMeasure_of_tendsto_Lp (tendsto_value hlimr)).congr_left fun n ↦ (hiter n).symm)

end Wkp

end TauCeti
