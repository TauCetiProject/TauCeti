/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.FundamentalClass
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables

/-!
# Integrals over `ℂ ⧸ (pℤ + qiℤ)` and over the parameter torus

The identification `[z] ↦ ([Re z], [Im z])` of `ℂ ⧸ (pℤ + qiℤ)` with `ℝ / pℤ × ℝ / qℤ` preserves
orientation, so it preserves integrals of two-forms
(`TauCeti.integralTopForm_mpullback_rectangularLatticeQuotientDiffeomorph`). It is the counterpart
for integrals of the comparison of fundamental classes
`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`: it computes
integrals over the Riemann surface `ℂ ⧸ (pℤ + qiℤ)` on the product of two circles.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Proposition 16.6.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- **The identification `ℂ ⧸ (pℤ + qiℤ) ≃ ℝ / pℤ × ℝ / qℤ` preserves integrals.** The integral of
the pullback of a two-form `φ`, for the complex orientation of `ℂ ⧸ (pℤ + qiℤ)`, is the integral of
`φ` for the product of the orientations of the circles. -/
theorem integralTopForm_mpullback_rectangularLatticeQuotientDiffeomorph (n : ℕ∞ω)
    (φ : RoughForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle p × AddCircle q) ℝ 2) :
    integralTopForm ((complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p q)).reindex
        (finCongr (by simp)))
      (mpullback 𝓘(ℝ, ℂ) (𝓘(ℝ).prod 𝓘(ℝ)) (rectangularLatticeQuotientDiffeomorph p q n) φ) =
      integralTopForm ((AddCircle.orientation p).prod (AddCircle.orientation q)) φ := by
  have hΦ := (rectangularLatticeQuotientDiffeomorph p q n).toHomeomorph.isOpenEmbedding
  rw [Diffeomorph.coe_toHomeomorph] at hΦ
  refine hΦ.integralTopForm_mpullback_of_isOrientationPreservingAt (fun z ↦ ?_)
    ((rectangularLatticeQuotientDiffeomorph p q n).surjective.range_eq ▸ Set.subset_univ _)
  rw [coe_rectangularLatticeQuotientDiffeomorph]
  exact isOrientationPreservingAt_rectangularLatticeQuotientAddEquiv p q z

end TauCeti
