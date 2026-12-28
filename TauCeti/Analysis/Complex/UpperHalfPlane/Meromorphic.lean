/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic

import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Meromorphic functions on the upper half-plane

A function `f : ℍ → E` is meromorphic at `τ`, as a function on the Riemann surface `ℍ`
(`TauCeti.RiemannSurface.MeromorphicAt`), exactly when its extension `f ∘ ofComplex` to `ℂ` is
meromorphic at `τ` in the sense of Mathlib's `MeromorphicAt`, and the two orders at `τ` agree.
This is the form in which orders of modular functions, stated for `f ∘ ofComplex`, enter the
theory of Riemann surfaces, in the same way as `UpperHalfPlane.mdifferentiableAt_iff` does for
holomorphy. A nonzero holomorphic function has finite meromorphic order everywhere
(`MDifferentiable.meromorphicOrderAt_comp_ofComplex_ne_top`), by the isolated-zero theorem.
-/

public section

open UpperHalfPlane

open scoped Manifold

namespace TauCeti.UpperHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℍ → E} {τ : ℍ}

/-- A function on the upper half-plane is meromorphic at `τ` exactly when its extension by
`ofComplex` is meromorphic at `τ`. -/
theorem meromorphicAt_iff_meromorphicAt_comp_ofComplex :
    RiemannSurface.MeromorphicAt f τ ↔ MeromorphicAt (f ∘ ofComplex) τ := by
  rw [RiemannSurface.meromorphicAt_def]
  exact MeromorphicAt.meromorphicAt_congr
    ((comp_chartAt_symm_eventuallyEq f τ).filter_mono nhdsWithin_le_nhds)

/-- The order of a function on the upper half-plane at `τ` is the meromorphic order of its
extension by `ofComplex` at `τ`. -/
theorem meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex :
    RiemannSurface.meromorphicOrderAt f τ = meromorphicOrderAt (f ∘ ofComplex) τ := by
  rw [RiemannSurface.meromorphicOrderAt_def]
  exact meromorphicOrderAt_congr
    ((comp_chartAt_symm_eventuallyEq f τ).filter_mono nhdsWithin_le_nhds)

/-- A nonzero holomorphic function on `ℍ` has finite meromorphic order at every point. -/
theorem _root_.MDifferentiable.meromorphicOrderAt_comp_ofComplex_ne_top [CompleteSpace E]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f)
    (hne : f ≠ 0) (τ : ℍ) : meromorphicOrderAt (f ∘ ofComplex) (τ : ℂ) ≠ ⊤ := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
    fun _ hw ↦ analyticAt_comp_ofComplex hf hw
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (han τ τ.im_pos).meromorphicAt).mpr
      (han.eventually_ne_zero_nhdsNE_of_preconnected
        (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (by simpa using hz) τ.im_pos)

/-- The quotient of two holomorphic functions on `ℍ`, extended by `ofComplex`, is meromorphic
on the upper half-plane. -/
theorem meromorphicOn_div {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    MeromorphicOn ((f ∘ ofComplex) / (g ∘ ofComplex)) upperHalfPlaneSet := by
  intro z hz
  exact (analyticAt_comp_ofComplex hf hz).meromorphicAt.div
    (analyticAt_comp_ofComplex hg hz).meromorphicAt

end TauCeti.UpperHalfPlane
