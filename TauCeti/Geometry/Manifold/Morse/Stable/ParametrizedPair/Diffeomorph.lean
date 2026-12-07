/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The edges of a family with transverse edges are Morse–Smale pairs

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with pseudo-gradients
`X₀` and `X₁` adapted to them, and let `Φ : ℝ → M → M` be a family of maps with transverse edges
(`TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges`). Let `Θ` be a diffeomorphism of `M` with
`Θ = Φ l`, for `l = 0` or `l = 1`, at which `(λ, y) ↦ Φ λ y` is differentiable. Its derivative on a
vector `(0, w)` with no parameter component is the derivative of `Φ l` on `w`
(`MDifferentiableAt.mfderiv_uncurry_apply_zero_mk`), so at a point `y` over the edge, the image
under `dΘ_y` of the tangent space of `W^u_{X₀}(a)` spans the tangent space of `M` together with the
tangent space of `W^s_{X₁}(b)` at `Θ y`. The derivative of `Θ⁻¹` carries this transverse
intersection back to `y` (`HasMFDerivAt.span_mtangentConeAt_image_sup_eq_top`), so the pair
`(X₀, Θ^* X₁)` is Morse–Smale, as in `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.pullback`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges.isMorseSmalePair_mpullback`: along the edges
  of a family with transverse edges, the pulled-back pairs are Morse–Smale.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Φ : ℝ → M → M} {l : ℝ} {Θ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

/-- **The edges of a family with transverse edges are Morse–Smale pairs.** Let `Θ` be a
diffeomorphism of `M` which is the map `Φ l` of the family over the edge `λ = l`, for `l = 0` or
`l = 1`, and suppose that `(λ, y) ↦ Φ λ y` is differentiable along this edge. If the family has
transverse edges, then `(X₀, Θ^* X₁)` is a Morse–Smale pair. -/
theorem HasTransverseEdges.isMorseSmalePair_mpullback (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (hl : l = 0 ∨ l = 1) (hΘ : ⇑Θ = Φ l)
    (hd : ∀ y, MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (l, y)) :
    IsMorseSmalePair hX₀ (hX₁.mpullback Θ) := by
  refine (isMorseSmalePair_mpullback_iff hX₁ Θ).2 fun a b y hy ↦ ?_
  -- The tangent spaces are the model space `E`, so `d(Φ l)_y` is a linear map `E → E`.
  let F : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ l) y).toLinearMap
  have hΦl : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ l) y := hΘ ▸ Θ.mdifferentiable (by simp) y
  -- On a vector `(0, w)` with no parameter component, the derivative of the family is
  -- `d(Φ l)_y w`, so it carries the tangent space of `W^u_{X₀}(a)` into the tangent space of its
  -- image under `Φ l`.
  have hmap : ((⊥ : Submodule ℝ ℝ).prod
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y))).map
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) (l, y)).toLinearMap ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Φ l '' hX₀.flow.unstableSet a) (Φ l y)) := by
    rintro _ ⟨⟨μ, w⟩, hw, rfl⟩
    obtain ⟨hμ, hw⟩ := Submodule.mem_prod.1 hw
    obtain rfl : μ = 0 := (Submodule.mem_bot ℝ).1 hμ
    have hFw : F w ∈
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)).map F :=
      Submodule.mem_map_of_mem hw
    rw [Submodule.map_span] at hFw
    exact ((hd y).mfderiv_uncurry_apply_zero_mk w).symm ▸ Submodule.span_mono
      hΦl.hasMFDerivAt.hasMFDerivWithinAt.mapsTo_mtangentConeAt.image_subset hFw
  have hz : (l, y) ∈ hX₀.parametrizedPairSlice hX₁ Φ a b :=
    mem_parametrizedPairSlice_of_edge hl (by rwa [← hΘ])
  have htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Θ '' hX₀.flow.unstableSet a) (Θ y)) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Θ y)) = ⊤ := by
    rw [hΘ]
    exact eq_top_iff.2
      ((hedge.map_sup_span_mtangentConeAt_eq_top hz hl).symm.le.trans (sup_le_sup_right hmap _))
  -- `Θ⁻¹` carries the transverse intersection at `Θ y` back to `y`.
  have h :=
    (Θ.symm.mdifferentiable (by simp) (Θ y)).hasMFDerivAt.span_mtangentConeAt_image_sup_eq_top
      (Θ.symm.isInvertible_mfderiv (by simp)).surjective htr
  rwa [Θ.symm_image_image, Θ.symm_image_eq_preimage, Θ.symm_apply_apply] at h

end IsAdaptedPseudoGradient

end TauCeti
