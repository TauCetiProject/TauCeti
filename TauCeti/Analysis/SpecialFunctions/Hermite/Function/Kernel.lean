/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Dilation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.LadderSum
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
* `TauCeti.sum_dilatedHermiteFunction_mul_eq_integral_Ioi`: the same identity for the Hermite
  functions dilated by `c > 0`, with the factor `c √(n/2)`.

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
It is the ladder sum `ContinuousLinearMap.sum_apply_eq_smul_integral_Ioi_of_ladder`, the Hermite
functions vanishing at infinity. -/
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
  have hd (x : ℝ) (k : ℕ) (z : ℝ) := (hasDerivAt_hermiteFunction k (x + z)).comp_const_add x z
  have h := (ContinuousLinearMap.mul ℝ ℝ).sum_apply_eq_smul_integral_Ioi_of_ladder (s := 0)
    (r := fun k ↦ Real.sqrt ((k : ℝ) / 2)) (by simp) (fun k _ z _ ↦ by simpa using hd x k z)
    (fun k _ z _ ↦ by simpa using hd y k z) ((integrable_hermiteFunction_add_mul _ _ x y).add
      (integrable_hermiteFunction_add_mul _ _ x y)).integrableOn hlim
  rw [integral_const_mul]
  simpa only [add_zero, ContinuousLinearMap.mul_apply', smul_eq_mul] using h

/-- **The kernel of the dilated Hermite functions as an integral along the diagonal**: for `0 < c`
and the Hermite functions `φₖ` dilated by `c`,
`∑_{k<n} φₖ(x) φₖ(y) = ∫₀^∞ c √(n/2) (φₙ₋₁(x + z) φₙ(y + z) + φₙ(x + z) φₙ₋₁(y + z)) dz`. -/
theorem sum_dilatedHermiteFunction_mul_eq_integral_Ioi {c : ℝ} (hc : 0 < c) (n : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range n, dilatedHermiteFunction c k x * dilatedHermiteFunction c k y =
      ∫ z in Ioi (0 : ℝ), c * √((n : ℝ) / 2) * (dilatedHermiteFunction c (n - 1) (x + z) *
        dilatedHermiteFunction c n (y + z) +
          dilatedHermiteFunction c n (x + z) * dilatedHermiteFunction c (n - 1) (y + z)) := by
  simp only [dilatedHermiteFunction_def, mul_mul_mul_comm √c, Real.mul_self_sqrt hc.le,
    ← Finset.mul_sum, sum_hermiteFunction_mul_eq_integral_Ioi, ← mul_add]
  rw [← mul_zero c, ← integral_comp_mul_left_Ioi' _ _ hc, mul_zero, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [mul_add]
  ring

end TauCeti
