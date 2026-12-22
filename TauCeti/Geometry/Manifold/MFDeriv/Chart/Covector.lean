/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Covectors pulled back by a diffeomorphism, read in charts

Let `M` and `N` be manifolds modelled on a real inner product space `E`, with the trivial model
`𝓘(ℝ, E)`, so that a covector `ζ` at a point `y` in the source of a chart `e` of the maximal atlas
is read in `e` as its frequency, the vector of `E` dual to `ζ ∘ (de_y)⁻¹`. This file records how
the frequency changes when the covector is pulled back by a diffeomorphism `Φ : M ≃ N`: read in
charts `e` of `M` at `z` and `e'` of `N` at `Φ z`, the frequency of `ζ ∘ dΦ_z` is the image of the
frequency of `ζ` under the inverse adjoint of the derivative of the coordinate expression
`w ↦ e (Φ⁻¹ (e'⁻¹ w))` of `Φ⁻¹` (`TauCeti.toDual_symm_comp_mfderiv_comp_inverse_mvfderiv`). For
`Φ` the identity this is the transformation law of covectors under a change of chart,
`TauCeti.toDual_symm_comp_inverse_mvfderiv`, from which it is derived through the pulled-back
chart `e' ∘ Φ`.

This is the change of variables by which the principal symbol of an operator transforms under a
diffeomorphism when it is read in charts.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [TopologicalSpace N] [ChartedSpace E N] {n : ℕ∞ω}

/-- **Pulling back covectors by a diffeomorphism, in charts.** Let `Φ : M ≃ N` be a `C^n`
diffeomorphism, `n ≥ 1`, let `e` be a chart of `M` at `z` and `e'` a chart of `N` at `Φ z`, both of
the maximal `C¹` atlas, and let `ζ` be a covector at `Φ z`. The frequency in `e` of the pulled-back
covector `ζ ∘ dΦ_z` is the image of the frequency in `e'` of `ζ` under the inverse adjoint of the
derivative of the coordinate expression `w ↦ e (Φ⁻¹ (e'⁻¹ w))` of `Φ⁻¹` at `e' (Φ z)`. -/
theorem toDual_symm_comp_mfderiv_comp_inverse_mvfderiv (hn : 1 ≤ n)
    (Φ : M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) {e : OpenPartialHomeomorph M E}
    {e' : OpenPartialHomeomorph N E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N) {z : M} (hz : z ∈ e.source)
    (hz' : Φ z ∈ e'.source) (ζ : TangentSpace 𝓘(ℝ, E) (Φ z) →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ E).symm
        ((ζ.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z)).comp (mvfderiv 𝓘(ℝ, E) e z).inverse) =
      ContinuousLinearMap.adjoint
        (Ring.inverse (fderiv ℝ (fun w ↦ e (Φ.symm (e'.symm w))) (e' (Φ z))))
        ((InnerProductSpace.toDual ℝ E).symm (ζ.comp (mvfderiv 𝓘(ℝ, E) e' (Φ z)).inverse)) := by
  -- Compare `e` with the pulled-back chart `e₁ = e' ∘ Φ` at `z`; by the chain rule
  -- `de₁_z = de'_{Φ z} ∘ dΦ_z`, and the transition from `e₁` to `e` is `w ↦ e (Φ⁻¹ (e'⁻¹ w))`.
  set e₁ := Φ.toHomeomorph.transOpenPartialHomeomorph e'
  have he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    Φ.transOpenPartialHomeomorph_mem_maximalAtlas hn he'
  have hz₁ : z ∈ e₁.source := by simpa [e₁] using hz'
  have hchain : mvfderiv 𝓘(ℝ, E) e₁ z =
      (mvfderiv 𝓘(ℝ, E) e' (Φ z)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z) :=
    (Φ.isLocalDiffeomorph z).mvfderiv_comp (ne_of_gt (lt_of_lt_of_le zero_lt_one hn)) e'
  have h := toDual_symm_comp_inverse_mvfderiv he₁ he hz₁ hz
    ((InnerProductSpace.toDual ℝ E).symm (ζ.comp (mvfderiv 𝓘(ℝ, E) e' (Φ z)).inverse))
  rw [hchain, ← ContinuousLinearMap.comp_assoc,
    innerSL_toDual_symm_comp_inverse_mvfderiv he' hz' ζ] at h
  exact h

end TauCeti
