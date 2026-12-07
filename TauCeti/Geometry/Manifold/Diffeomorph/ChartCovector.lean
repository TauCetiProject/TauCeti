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
(`Diffeomorph.innerSL_adjoint_ringInverse_fderiv_comp_mvfderiv`).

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

end Diffeomorph
