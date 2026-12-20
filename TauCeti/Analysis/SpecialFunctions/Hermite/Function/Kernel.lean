/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic

/-!
# The Hermite kernel as an integral along the diagonal

The Hermite kernel `∑_{k<n} ψₖ(x) ψₖ(y)` of the Hermite functions `ψₖ`
(`TauCeti.hermiteFunction`) has the diagonal derivative
`TauCeti.hasDerivAt_sum_hermiteFunction_add_mul`: along `z ↦ (x + z, y + z)` it is
`-√(n/2) (ψₙ₋₁ ⊗ ψₙ + ψₙ ⊗ ψₙ₋₁)`. Since the Hermite functions vanish at infinity and their
translated products are integrable (`TauCeti.integrable_hermiteFunction_add_mul`), integrating
this derivative over `[0, ∞)` recovers the kernel from the two top Hermite functions alone.

This is the form in which the kernel passes to scaling limits: a limit of `ψₙ₋₁` and `ψₙ` under
a rescaling of `z` with a dominating bound gives a limit of the kernel by dominated convergence,
as at the soft edge of the Gaussian unitary ensemble.

## Main results

* `TauCeti.sum_hermiteFunction_mul_eq_integral_Ioi`:
  `∑_{k<n} ψₖ(x) ψₖ(y) = ∫₀^∞ √(n/2) (ψₙ₋₁(x + z) ψₙ(y + z) + ψₙ(x + z) ψₙ₋₁(y + z)) dz`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §3.7.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- **The Hermite kernel as an integral along the diagonal**:
`∑_{k<n} ψₖ(x) ψₖ(y) = ∫₀^∞ √(n/2) (ψₙ₋₁(x + z) ψₙ(y + z) + ψₙ(x + z) ψₙ₋₁(y + z)) dz`.
It integrates `TauCeti.hasDerivAt_sum_hermiteFunction_add_mul`, the Hermite functions vanishing
at infinity. -/
theorem sum_hermiteFunction_mul_eq_integral_Ioi (n : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range n, hermiteFunction k x * hermiteFunction k y =
      ∫ z in Ioi (0 : ℝ), Real.sqrt ((n : ℝ) / 2) * (hermiteFunction (n - 1) (x + z) *
        hermiteFunction n (y + z) +
          hermiteFunction n (x + z) * hermiteFunction (n - 1) (y + z)) := by
  have hdecay (k : ℕ) (x : ℝ) : Tendsto (fun z => hermiteFunction k (x + z)) atTop (𝓝 0) := by
    have h := (hermiteSchwartzMap k).tendsto_cocompact.mono_left atTop_le_cocompact
    rw [coe_hermiteSchwartzMap] at h
    exact h.comp (tendsto_atTop_add_const_left _ x tendsto_id)
  have hlim : Tendsto (fun z => ∑ k ∈ Finset.range n,
      hermiteFunction k (x + z) * hermiteFunction k (y + z)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range n) fun k _ => (hdecay k x).mul (hdecay k y)
  have hint : IntegrableOn (fun z => -(Real.sqrt ((n : ℝ) / 2) * (hermiteFunction (n - 1) (x + z) *
      hermiteFunction n (y + z) + hermiteFunction n (x + z) * hermiteFunction (n - 1) (y + z))))
      (Ioi 0) :=
    (((integrable_hermiteFunction_add_mul _ _ x y).add
      (integrable_hermiteFunction_add_mul _ _ x y)).const_mul _).neg.integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun z => ∑ k ∈ Finset.range n,
      hermiteFunction k (x + z) * hermiteFunction k (y + z))
    (Continuous.continuousWithinAt (continuous_finsetSum _ fun k _ =>
      ((continuous_hermiteFunction k).comp (continuous_const.add continuous_id)).mul
        ((continuous_hermiteFunction k).comp (continuous_const.add continuous_id))))
    (fun z _ => hasDerivAt_sum_hermiteFunction_add_mul n x y z) hint hlim
  rw [integral_neg, zero_sub, neg_inj] at h
  simpa only [add_zero] using h.symm

end TauCeti
