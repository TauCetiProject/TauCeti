/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.UnadjustedLangevin.Invariant
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Kernel.Invariance

/-!
# Example: the bias of the unadjusted Langevin algorithm

For the potential `U x = x ^ 2 / 2` on the real line the target of the Langevin diffusion is the
standard Gaussian law. The unadjusted Langevin algorithm with step `h = 1 / 2` is the recursion
`x' = x / 2 + ξ`, whose only invariant probability measure is the centred Gaussian law of variance
`4 / 3`. In particular the target is not invariant.

With step `0` every probability measure is invariant, so the hypothesis `0 < h` of
`TauCeti.existsUnique_invariant_ulaKernel` cannot be weakened to `0 ≤ h`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Examples.UnadjustedLangevin

/-- The centred Gaussian law of variance `4 / 3` is invariant for the step `1 / 2`. -/
theorem invariant_gaussianReal : (ulaKernel (fun x : ℝ ↦ x) (1 / 2)).Invariant
    (gaussianReal 0 (4 / 3)) := by
  rw [Kernel.Invariant, ulaKernel_comp (g := fun x : ℝ ↦ x) measurable_id]
  have h₁ : (fun x : ℝ ↦ x - (1 / 2 : ℝ) • x) = ((1 / 2 : ℝ) * ·) := by
    funext x
    simp only [smul_eq_mul]
    ring
  have h₂ : (fun ξ : ℝ ↦ √(2 * (1 / 2)) • ξ) = id := by
    funext ξ
    norm_num
  rw [h₁, h₂, Measure.map_id, TauCeti.Probability.stdGaussian_real, gaussianReal_map_const_mul,
    gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext
    push_cast
    norm_num

/-- The potential `x ^ 2 / 2` is `1`-strongly convex. -/
theorem strongConvexOn_sq_div_two : StrongConvexOn univ 1 fun x : ℝ ↦ x ^ 2 / 2 := by
  rw [strongConvexOn_iff_convex]
  simpa [div_eq_inv_mul] using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))

/-- Every invariant probability measure is the centred Gaussian law of variance `4 / 3`. -/
theorem eq_gaussianReal_of_invariant {π : Measure ℝ} [IsProbabilityMeasure π]
    (hπ : (ulaKernel (fun x : ℝ ↦ x) (1 / 2)).Invariant π) : π = gaussianReal 0 (4 / 3) := by
  refine (existsUnique_invariant_ulaKernel (L := 1) strongConvexOn_sq_div_two (fun x ↦ ?_)
    LipschitzWith.id one_pos one_half_pos (by norm_num)).unique ⟨inferInstance, hπ⟩
    ⟨inferInstance, invariant_gaussianReal⟩
  have h := ((hasDerivAt_pow 2 x).div_const 2).hasFDerivAt
  convert h using 1
  ext
  simp

example : ¬(ulaKernel (fun x : ℝ ↦ x) (1 / 2)).Invariant (gaussianReal 0 1) := fun h ↦ by
  have hv := congrArg (fun μ : Measure ℝ ↦ Var[id; μ]) (eq_gaussianReal_of_invariant h)
  simp only [variance_id_gaussianReal] at hv
  norm_num at hv

example (π : Measure ℝ) : (ulaKernel (fun x : ℝ ↦ x) 0).Invariant π := by
  rw [ulaKernel_zero_right]
  exact Kernel.Invariant.id π

end TauCeti.Examples.UnadjustedLangevin
