/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
public import TauCeti.Analysis.Meromorphic.BivariatePolynomial
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation

/-!
# Meromorphic functions on the upper half-plane

A function `f : ℍ → E` is meromorphic at `τ`, as a function on the Riemann surface `ℍ`
(`TauCeti.RiemannSurface.MeromorphicAt`), exactly when its extension `f ∘ ofComplex` to `ℂ` is
meromorphic at `τ` in the sense of Mathlib's `MeromorphicAt`, and the two orders at `τ` agree.
This is the form in which orders of modular functions, stated for `f ∘ ofComplex`, enter the
theory of Riemann surfaces, in the same way as `UpperHalfPlane.mdifferentiableAt_iff` does for
holomorphy.

A polynomial `P (φ, Y)` that is a product of linear factors over the holomorphic functions on `ℍ`
splits over the meromorphic germs at every point of `ℍ`
(`TauCeti.UpperHalfPlane.splits_map_aeval_mk_comp_ofComplex`).
-/

public section

open Polynomial UpperHalfPlane

open scoped Manifold Polynomial.Bivariate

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

/-- Let `φ` be holomorphic on the upper half-plane. If `P (φ, Y)` is a product of linear factors
`Y - g` with `g` holomorphic, then it splits over the meromorphic germs at every point of the upper
half-plane. -/
theorem splits_map_aeval_mk_comp_ofComplex {P : ℂ[X][Y]} {S : Finset (ℍ → ℂ)}
    {φ : ℍ → ℂ} (hφ : MDiff φ) (hS : ∀ g ∈ S, MDiff g)
    (hP : P.map (aeval φ).toRingHom = ∏ g ∈ S, (X - C g)) (z : ℍ) :
    (P.map (aeval (meromorphicGerms.mk _
      (analyticAt_comp_ofComplex hφ z.im_pos).meromorphicAt)).toRingHom).Splits :=
  meromorphicGerms.splits_map_aeval_mk_of_eventually _ (v := fun g ↦ g ∘ ofComplex)
    (fun g hg ↦ (analyticAt_comp_ofComplex (hS g hg) z.im_pos).meromorphicAt)
    (.of_forall fun w ↦ map_evalRingHom_eq_prod hP (ofComplex w))

end TauCeti.UpperHalfPlane
