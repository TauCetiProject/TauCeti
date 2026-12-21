/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Sobolev.Local.HalfPlane

/-!
# Classical solutions of the Cauchy–Riemann equation up to the real axis

For an open `Ω ⊆ ℂ`, a map of class `C¹` on the relatively open subset `Ω ∩ {0 ≤ im}` of the
closed upper half-plane that solves `∂ₛu + J(z, u) ∂ₜu = η(z, u)` classically off the real axis is
a weak solution on `Ω ∩ {0 ≤ im}`. This is the boundary form of
`TauCeti.isWeakCauchyRiemannOn_of_contDiffOn`: the real axis is a null set, and a `C¹` map on
`Ω ∩ {0 ≤ im}` lies in `W^{1,p}_loc` there with `Lᵖ` bounds reaching the axis
(`ContDiffOn.memWkpLoc_inter_setOf_im_nonneg`).

## Main results

* `TauCeti.isWeakCauchyRiemannOn_inter_setOf_im_nonneg_of_contDiffOn`: a `C¹` map solving the
  equation classically off the real axis is a weak solution up to it.
-/

public section

open Complex Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Classical solutions up to the real axis are weak solutions.** A map `u` of class `C¹` on
`Ω ∩ {0 ≤ im}`, for an open `Ω`, that solves `∂ₛu + J(z, u) ∂ₜu = η(z, u)` at every point of
the upper half `Ω ∩ {0 < im}` is a weak solution on `Ω ∩ {0 ≤ im}` for every exponent. No
regularity of `J` or `η` is needed. -/
theorem isWeakCauchyRiemannOn_inter_setOf_im_nonneg_of_contDiffOn
    {p : ℝ≥0∞} {Ω : Opens ℂ} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
    (hu : ContDiffOn ℝ 1 u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (h : ∀ z ∈ Ω.upperHalf, fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z)) :
    IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J η u := by
  refine isWeakCauchyRiemannOn_iff_continuousOn_memWkpLoc_interior.2
    ⟨hu.continuousOn, hu.memWkpLoc_inter_setOf_im_nonneg Ω.isOpen, ?_⟩
  rw [interior_inter_setOf_im_nonneg Ω.isOpen, ← Opens.coe_upperHalf]
  exact isWeakCauchyRiemannOn_of_contDiffOn (hu.mono (Opens.coe_upperHalf_subset Ω)) h

end TauCeti
