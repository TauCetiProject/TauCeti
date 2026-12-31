/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The right Maurer–Cartan form in a representation

Let `ρ : G → 𝔸` be a differentiable homomorphism from a Lie group to the multiplicative monoid of a
normed algebra, such as the inclusion of a matrix group in the matrices. Its differential `dρ₁` at
the identity carries the right Maurer–Cartan form `θ_R` (`TauCeti.rightMaurerCartanForm`) to the
`𝔸`-valued one-form `dρ ρ⁻¹` (`TauCeti.mvfderiv_rightMaurerCartanForm_apply`), which is `dg g⁻¹` for
a matrix group.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (the canonical one-form of a Lie group and its right translates).
-/

public section

open Manifold
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **The right Maurer–Cartan form in a representation.** For a differentiable homomorphism
`ρ : G → 𝔸` to the multiplicative monoid of a normed algebra, `dρ₁ (θ_R v) = dρ_g v * ρ(g⁻¹)` for a
tangent vector `v` at `g`. For the inclusion of a matrix group this is `θ_R = dg g⁻¹`. -/
theorem mvfderiv_rightMaurerCartanForm_apply {ρ : G →* 𝔸} (hρ : MDifferentiable I 𝓘(ℝ, 𝔸) ρ)
    (g : G) (v : TangentSpace I g) :
    mvfderiv I ρ 1 ((rightMaurerCartanForm I G).val g ![v]) = mvfderiv I ρ g v * ρ g⁻¹ := by
  -- `ρ` intertwines the right translation by `g⁻¹` with the linear map `x ↦ x * ρ g⁻¹`.
  have hfun : (ρ : G → 𝔸) ∘ (· * g⁻¹) = (ContinuousLinearMap.mul ℝ 𝔸).flip (ρ g⁻¹) ∘ ρ := by
    funext x
    simp
  have hmul : MDifferentiableAt I I (· * g⁻¹) g :=
    (contMDiff_mul_right (I := I) (n := ∞) (a := g⁻¹)).mdifferentiableAt (by simp)
  rw [rightMaurerCartanForm_apply, ← mvfderiv_comp_apply_of_eq g (hρ 1) hmul (mul_inv_cancel g),
    hfun, ContinuousLinearMap.mvfderiv_comp_apply _ (hρ g), ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']

end TauCeti
