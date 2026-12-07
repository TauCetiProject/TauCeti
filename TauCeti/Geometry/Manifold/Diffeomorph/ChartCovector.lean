/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Covectors under a diffeomorphism read in a chart

Let `M` be a manifold modelled on a real Hilbert space `E`, `Φ` a `C^k` diffeomorphism of `M`,
`k ≥ 1`, and `e` a chart of the maximal `C^1` atlas. Read in `e`, the diffeomorphism `Φ` is the
map `e ∘ Φ ∘ e⁻¹`. A covector `ζ` at `y` has the frequency `η` dual to `ζ ∘ (de_y)⁻¹` in `e`; the
inverse adjoint of the derivative of `e ∘ Φ ∘ e⁻¹` at `e y` transports `η` to the frequency in `e`
of the covector `ζ ∘ d(Φ⁻¹)_x` at `x = Φ y`
(`Diffeomorph.innerSL_adjoint_ringInverse_fderiv_comp_mvfderiv`). For two diffeomorphisms `Φ₀`,
`Φ`, the same holds for `Φ⁻¹ ∘ Φ₀` and the covector `ξ ∘ d(Φ₀)_y` at `y`, which is transported to
`ξ ∘ dΦ_x` at `x = Φ⁻¹ (Φ₀ y)`
(`Diffeomorph.innerSL_adjoint_ringInverse_fderiv_symm_comp_comp_mvfderiv`).

This is the chain rule for the chart `e ∘ Φ⁻¹`, whose transition map to `e` is `e ∘ Φ ∘ e⁻¹`,
combined with the transformation law of covectors under a change of chart
(`TauCeti.toDual_symm_comp_inverse_mvfderiv`).
-/

public section

open scoped ContDiff Manifold

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **The transformation law of covectors under a diffeomorphism read in a chart.** A covector `ζ`
at `y`, read as a frequency in a chart `e` at `y` and transported by the inverse adjoint of the
derivative of `e ∘ Φ ∘ e⁻¹` at `e y`, is the covector `ζ ∘ d(Φ⁻¹)_x` at `x = Φ y` read in `e`:
the chain rule for the chart `e ∘ Φ⁻¹`. -/
theorem innerSL_adjoint_ringInverse_fderiv_comp_mvfderiv {k : ℕ∞ω}
    (Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hk : 1 ≤ k) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x y : M} (hxy : Φ.symm x = y)
    (hx : x ∈ e.source) (hy : y ∈ e.source) (ζ : TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) :
    (innerSL ℝ (ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e ∘ Φ ∘ e.symm) (e y)))
        ((InnerProductSpace.toDual ℝ E).symm
          (ζ.comp (mvfderiv 𝓘(ℝ, E) e y).inverse)))).comp (mvfderiv 𝓘(ℝ, E) e x) =
      ζ.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm x) := by
  subst hxy
  -- The chart `e₁ = e ∘ Φ⁻¹`, whose transition map to `e` is `e ∘ Φ ∘ e⁻¹`.
  set e₁ := Φ.symm.toHomeomorph.transOpenPartialHomeomorph e
  have he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas hk he
  have hx₁ : x ∈ e₁.source := by simpa [e₁] using hy
  have he₁x : e₁ x = e (Φ.symm x) := by simp [e₁]
  have htr : (e₁.symm.trans e : E → E) = e ∘ Φ ∘ e.symm := by
    funext z
    simp [e₁]
  have hchain : mvfderiv 𝓘(ℝ, E) e₁ x =
      (mvfderiv 𝓘(ℝ, E) e (Φ.symm x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm x) :=
    (Φ.symm.isLocalDiffeomorph x).mvfderiv_comp (zero_lt_one.trans_le hk).ne' e
  rw [← he₁x, ← htr, ← TauCeti.toDual_symm_comp_inverse_mvfderiv he₁ he hx₁ hx,
    TauCeti.innerSL_toDual_symm_comp_inverse_mvfderiv he hx, hchain,
    ← ContinuousLinearMap.comp_assoc, TauCeti.innerSL_toDual_symm_comp_inverse_mvfderiv he hy]

/-- **The transformation law of covectors under `Φ⁻¹ ∘ Φ₀` read in a chart.** A covector `ξ` at
`Φ₀ y`, pulled back to `y` by `Φ₀`, read as a frequency in a chart `e` at `y` and transported by
the inverse adjoint of the derivative of `e ∘ Φ⁻¹ ∘ Φ₀ ∘ e⁻¹` at `e y`, is the covector `ξ ∘ dΦ_x`
at `x = Φ⁻¹ (Φ₀ y)` read in `e`: `innerSL_adjoint_ringInverse_fderiv_comp_mvfderiv` for
`Φ⁻¹ ∘ Φ₀`, combined with the chain rule for `Φ = Φ₀ ∘ (Φ⁻¹ ∘ Φ₀)⁻¹`. -/
theorem innerSL_adjoint_ringInverse_fderiv_symm_comp_comp_mvfderiv {k : ℕ∞ω}
    (Φ₀ Φ : M ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hk : 1 ≤ k) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x y : M} (hxy : Φ.symm (Φ₀ y) = x)
    (hx : x ∈ e.source) (hy : y ∈ e.source) (ξ : TangentSpace 𝓘(ℝ, E) (Φ₀ y) →L[ℝ] ℝ) :
    (innerSL ℝ (ContinuousLinearMap.adjoint (Ring.inverse
        (fderiv ℝ (fun z ↦ e (Φ.symm (Φ₀ (e.symm z)))) (e y)))
        ((InnerProductSpace.toDual ℝ E).symm ((ξ.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ₀ y)).comp
          (mvfderiv 𝓘(ℝ, E) e y).inverse)))).comp (mvfderiv 𝓘(ℝ, E) e x) =
      ξ.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x) := by
  have hΨ : (Φ₀.trans Φ.symm).symm x = y := by simp [← hxy]
  have hfun : (fun z ↦ e (Φ.symm (Φ₀ (e.symm z)))) = e ∘ Φ₀.trans Φ.symm ∘ e.symm := by
    ext z
    simp
  have hΦ : Φ₀ ∘ (Φ₀.trans Φ.symm).symm = Φ := by
    ext z
    apply Φ.symm.injective
    simp
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  rw [hfun, innerSL_adjoint_ringInverse_fderiv_comp_mvfderiv _ hk he hΨ hx hy, ← hΦ,
    mfderiv_comp x (Φ₀.contMDiff.mdifferentiable hk0 _)
      ((Φ₀.trans Φ.symm).symm.contMDiff.mdifferentiable hk0 x), hΨ]
  -- Reassociate with `exact`: the tangent spaces at `y` and at `(Φ₀.trans Φ.symm).symm x` are only
  -- equal after `hΨ`, so a rewrite with `comp_assoc` would produce an ill-typed motive.
  exact ContinuousLinearMap.comp_assoc ..

end Diffeomorph
