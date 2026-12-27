/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.Distribution.OrderZero

/-!
# Dilation invariant measures

Let `μ` be a measure on a finite-dimensional real normed space `E` that is finite on compact
sets, let `x ∈ E` and `k : ℕ`. The measure is invariant under the dilations about `x`, that is,
`μ(x + r A) = r ^ k μ(x + A)` for every `r > 0`, as soon as it satisfies the infinitesimal
condition

`k ∫ φ dμ + ∫ Dφ(y)(y - x) dμ(y) = 0`

for every smooth compactly supported `φ : E → ℝ`
(`MeasureTheory.Measure.blowUp_eq_map_sub_of_forall_integral_fderiv`). Indeed the condition for
`y ↦ φ(r⁻¹ (y - x))` says that `r ↦ r ^ (-k) ∫ φ(r⁻¹ (y - x)) dμ(y)` has derivative `0`.

The test functions must be allowed to depend on the direction of `y - x`: radial test functions only
determine the masses of the balls about `x`, and a measure with `μ(B_r(x)) = r ^ k μ(B_1(x))` for
every `r > 0` need not be invariant under dilations.

For the weight of a stationary varifold whose planes contain the position vector, the condition is
the vanishing of the first variation on the fields `φ(y) (y - x)`; this is how the weights of
varifold tangents are shown to be conical.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 19.3.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology ContDiff

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {k : ℕ} {x : E} {r : ℝ}

/-- **The infinitesimal criterion for dilation invariance.** Let `μ` be finite on compact sets. If
`k ∫ φ dμ + ∫ Dφ(y)(y - x) dμ(y) = 0` for every smooth compactly supported `φ`, then all the
`k`-dimensional blow-ups of `μ` at `x` agree with the translate of `μ` that takes `x` to `0`. -/
theorem blowUp_eq_map_sub_of_forall_integral_fderiv
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      k * ∫ y, φ y ∂μ + ∫ y, fderiv ℝ φ y (y - x) ∂μ = 0) (hr : 0 < r) :
    μ.blowUp k x r = μ.map (· - x) := by
  have hone : μ.blowUp k x 1 = μ.map (· - x) := by simp [blowUp_def]
  have := isLocallyFiniteMeasure_blowUp (μ := μ) (k := k) (x := x) hr
  have := isLocallyFiniteMeasure_blowUp (μ := μ) (k := k) (x := x) one_pos
  rw [← hone]
  refine ext_of_forall_integral_eq_of_contDiff fun φ hφ hφc ↦ ?_
  rw [integral_blowUp hr, integral_blowUp one_pos]
  have hderiv {s : ℝ} (hs : 0 < s) :
      HasDerivAt (fun s : ℝ ↦ (s ^ k)⁻¹ • ∫ y, φ (s⁻¹ • (y - x)) ∂μ) 0 s := by
    -- The hypothesis for `y ↦ φ(s⁻¹ (y - x))` evaluates the derivative of the integral.
    have hd := h (fun y ↦ φ (s⁻¹ • (y - x))) (hφ.comp_inv_smul_sub s x)
      (hφc.comp_inv_smul_sub hs.ne' x)
    have hfd (y : E) : fderiv ℝ (fun y ↦ φ (s⁻¹ • (y - x))) y (y - x) =
        fderiv ℝ φ (s⁻¹ • (y - x)) (s⁻¹ • (y - x)) := by
      rw [fderiv_comp_sub (f := fun z ↦ φ (s⁻¹ • z)), fderiv_comp_smul]
      simp
    simp only [hfd] at hd
    have hi := TauCeti.hasDerivAt_integral_comp_inv_smul_sub (ν := μ) (hφ.of_le (by simp)) hφc x
      hs.ne'
    rw [integral_neg, integral_smul] at hi
    refine (((hasDerivAt_pow k s).inv (pow_ne_zero k hs.ne')).smul hi).congr_deriv ?_
    rw [eq_neg_of_add_eq_zero_right hd]
    rcases k with _ | k
    · simp
    · simp only [smul_eq_mul, Nat.add_sub_cancel, Pi.inv_apply]
      field_simp
      ring
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs ↦ (hderiv hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv hs).deriv) (mem_Ioi.2 hr) (mem_Ioi.2 one_pos)

end MeasureTheory.Measure
