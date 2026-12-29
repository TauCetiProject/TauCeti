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
import TauCeti.Analysis.Meromorphic.Order

/-!
# Meromorphic functions on the upper half-plane

A function `f : ℍ → E` is meromorphic at `τ`, as a function on the Riemann surface `ℍ`
(`TauCeti.RiemannSurface.MeromorphicAt`), exactly when its extension `f ∘ ofComplex` to `ℂ` is
meromorphic at `τ` in the sense of Mathlib's `MeromorphicAt`, and the two orders at `τ` agree.
This is the form in which orders of modular functions, stated for `f ∘ ofComplex`, enter the
theory of Riemann surfaces, in the same way as `UpperHalfPlane.mdifferentiableAt_iff` does for
holomorphy. A nonzero holomorphic function has finite meromorphic order everywhere
(`MDifferentiable.meromorphicOrderAt_comp_ofComplex_ne_top`), by the identity theorem, and the
quotient of two holomorphic functions is meromorphic (`MDifferentiable.meromorphicOn_div`).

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

/-- A nonzero holomorphic function on `ℍ` has finite meromorphic order at every point. No
completeness of the target is needed: a continuous linear functional that is nonzero at a nonzero
value reduces the claim to the scalar identity theorem. -/
theorem _root_.MDifferentiable.meromorphicOrderAt_comp_ofComplex_ne_top
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f)
    (hne : f ≠ 0) (τ : ℍ) : meromorphicOrderAt (f ∘ ofComplex) (τ : ℂ) ≠ ⊤ := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hz
  have han : AnalyticOnNhd ℂ ((ℓ ∘ f) ∘ ofComplex) upperHalfPlaneSet :=
    fun _ hw ↦ analyticAt_comp_ofComplex (ℓ.mdifferentiable.comp hf) hw
  have hℓf := han.meromorphicOrderAt_ne_top_of_exists_ne_zero
    ((convex_halfSpace_im_gt 0).isConnected ⟨z, z.im_pos⟩) ⟨z, z.im_pos, by simpa using hℓ⟩
    τ.im_pos
  rw [Ne, meromorphicOrderAt_eq_top_iff] at hℓf ⊢
  exact fun h ↦ hℓf (h.mono fun w hw ↦ by simpa using congrArg ℓ hw)

/-- The quotient of two holomorphic functions on `ℍ`, extended by `ofComplex`, is meromorphic
on the upper half-plane. -/
theorem _root_.MDifferentiable.meromorphicOn_div {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    MeromorphicOn ((f ∘ ofComplex) / (g ∘ ofComplex)) upperHalfPlaneSet := by
  intro z hz
  exact (analyticAt_comp_ofComplex hf hz).meromorphicAt.div
    (analyticAt_comp_ofComplex hg hz).meromorphicAt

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
