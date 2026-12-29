/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Testing conditional positivity with bounded continuous functions

For a real integrable random variable `Y` and a measurable observation `X` in a
pseudometrizable Borel space, assume the restriction of the measure to `σ(X)` is σ-finite.
Then `E[Y | X] ≥ 0` almost everywhere if and only if
`E[g(X) Y] ≥ 0` for every nonnegative bounded continuous `g`. This lets an identity
available only for continuous tests give a sign on every event determined by `X`.

The forward implication uses `TauCeti.MeasureTheory.integral_condExp_smul`. The converse
uses `Integrable.setIntegral_preimage_nonneg_of_forall_integral_mul_nonneg` to test the
conditional expectation on all measurable preimages.
-/

public section

open BoundedContinuousFunction TopologicalSpace

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {X : Ω → E} {Y : Ω → ℝ}

/-- Conditional nonnegativity given `X` is equivalent to nonnegative pairings with every
nonnegative bounded continuous function of `X`. -/
theorem Integrable.condExp_comap_nonneg_iff (hY : Integrable Y μ) (hX : Measurable X)
    [SigmaFinite (μ.trim hX.comap_le)] :
    0 ≤ᵐ[μ] μ[Y | MeasurableSpace.comap X inferInstance] ↔
      ∀ g : E →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∫ ω, g (X ω) * Y ω ∂μ := by
  constructor
  · intro h g hg
    have hm := (g.continuous.measurable.comp (comap_measurable X)).stronglyMeasurable
    have hi := hY.mul_bdd (g.continuous.measurable.comp hX).aestronglyMeasurable
      (.of_forall fun ω ↦ g.norm_coe_le_norm (X ω))
    have he := TauCeti.MeasureTheory.integral_condExp_smul hX.comap_le hY
      hm.aestronglyMeasurable hi
    simp only [Function.comp_apply, smul_eq_mul, mul_comm _ (g _)] at he
    rw [← he]
    exact integral_nonneg_of_ae (h.mono fun ω hω ↦ mul_nonneg (hg _) hω)
  · intro h
    refine TauCeti.ae_nonneg_of_forall_setIntegral_nonneg_of_aestronglyMeasurable
      hX.comap_le integrable_condExp stronglyMeasurable_condExp.aestronglyMeasurable
      fun s hs _ ↦ ?_
    rw [setIntegral_condExp hX.comap_le hY hs]
    obtain ⟨t, ht, rfl⟩ := hs
    exact hY.setIntegral_preimage_nonneg_of_forall_integral_mul_nonneg hX.aemeasurable h ht

end MeasureTheory
