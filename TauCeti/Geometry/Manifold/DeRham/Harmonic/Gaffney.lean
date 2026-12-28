/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.ClosedRange

/-!
# The `L²` Gaffney inequality on a compact Riemannian manifold

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, and let
`k + 1` be an intermediate degree. A smooth `(k + 1)`-form `φ` is controlled in `L²` by `dφ` and
`d*φ` up to its harmonic part `H φ` (`TauCeti.harmonicProjection`): there is a constant `C`,
depending only on `M` and the degree, with

`‖φ - H φ‖² ≤ C (‖dφ‖² + ‖d*φ‖²)`.

This is the Poincaré inequality for differential forms, the `L²` part of Gaffney's inequality. It
bounds a form in a Coulomb gauge, `d*φ = 0`, by its curvature `dφ` and its harmonic part.

The Hodge Laplacian `Δ = d*d + dd*` on `L²` forms has closed range, so it is bounded below on the
orthogonal complement of its kernel, the harmonic forms. Hence the Green operator `G`
(`TauCeti.greenOperator`) is bounded in `L²`. The inequality follows by the Dirichlet pairing
`⟨Δα, β⟩ = ⟨dα, dβ⟩ + ⟨d*α, d*β⟩` of `α = G φ` with `φ - H φ`.

## Main results

* `TauCeti.exists_norm_toL2Form_greenOperator_le`: the Green operator is bounded in `L²`.
* `TauCeti.exists_norm_toL2Form_sub_harmonicProjection_sq_le`: the Gaffney inequality.

## References

* M. P. Gaffney, *Hilbert space methods in the theory of harmonic integrals*, Trans. Amer. Math.
  Soc. 78 (1955), 426–444.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8–6.10.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceGaffney :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

open compactlySupportedForms

/-- The `L²` class of a smooth form on the compact manifold `M`. -/
local notation "⟦" α "⟧₂" =>
  toL2Form 𝓘(ℝ, CoordinateSpace n) M _ (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M _ α)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- On a compact manifold, the Hodge Laplacian of a smooth form, viewed as a compactly supported
form, is its Hodge Laplacian as a smooth form. -/
private theorem hodgeLaplacian_ofCompactSpace (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.hodgeLaplacian o hkl' (ofCompactSpace _ M _ α) =
      ofCompactSpace _ M _ (SmoothForm.hodgeLaplacian o hkl' α) :=
  Subtype.ext (by simp)

/-- **The Green operator is bounded in `L²`**: `‖G φ‖ ≤ C ‖φ - H φ‖` on a compact oriented
Riemannian manifold without boundary, in an intermediate degree. -/
theorem exists_norm_toL2Form_greenOperator_le :
    ∃ C > 0, ∀ φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      ‖⟦greenOperator o hkl hkl' φ⟧₂‖ ≤
        C * ‖⟦φ - (harmonicProjection o hkl hkl' φ : SmoothForm _ M ℝ (k + 1))⟧₂‖ := by
  obtain ⟨C, hC, h⟩ := LinearPMap.exists_norm_le_mul_norm_of_isClosed_range
    (L2Form.isSelfAdjoint_hodgeLaplacian o hkl).isClosed
    (L2Form.isClosed_range_hodgeLaplacian o hkl)
  refine ⟨C, hC, fun φ ↦ ?_⟩
  have hdom := L2Form.toL2Form_mem_domain_hodgeLaplacian o hkl
    (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) (greenOperator o hkl hkl' φ))
  have hle := h ⟨_, hdom⟩ (by
    rw [L2Form.ker_hodgeLaplacian]
    exact toL2Form_greenOperator_mem_orthogonal_harmonicSpace o hkl hkl' φ)
  rwa [L2Form.hodgeLaplacian_toL2Form, hodgeLaplacian_ofCompactSpace,
    hodgeLaplacian_greenOperator] at hle

/-- The arithmetic of the Gaffney inequality: if `s² ≤ u x + v y` and `u² + v² ≤ C s²`, then
`s² ≤ C (x² + y²)`. -/
private theorem sq_le_mul_add_sq {C s u v x y : ℝ} (hC : 0 < C) (h₁ : s ^ 2 ≤ u * x + v * y)
    (h₂ : u ^ 2 + v ^ 2 ≤ C * s ^ 2) : s ^ 2 ≤ C * (x ^ 2 + y ^ 2) := by
  have h₃ := mul_le_mul_of_nonneg_left h₁ hC.le
  refine le_of_mul_le_mul_left ?_ hC
  -- `2 C (u x + v y) ≤ u² + v² + C² (x² + y²)`.
  linarith [sq_nonneg (u - C * x), sq_nonneg (v - C * y)]

/-- **The `L²` Gaffney inequality.** On a compact oriented Riemannian manifold without boundary, in
an intermediate degree, there is a constant `C` with `‖φ - H φ‖² ≤ C (‖dφ‖² + ‖d*φ‖²)` in `L²` for
every smooth form `φ`, where `H φ` is its harmonic projection. -/
theorem exists_norm_toL2Form_sub_harmonicProjection_sq_le :
    ∃ C > 0, ∀ φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      ‖⟦φ - (harmonicProjection o hkl hkl' φ : SmoothForm _ M ℝ (k + 1))⟧₂‖ ^ 2 ≤
        C * (‖⟦mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) φ⟧₂‖ ^ 2 +
          ‖⟦SmoothForm.codifferential o hkl' φ⟧₂‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_toL2Form_greenOperator_le o hkl hkl'
  refine ⟨C, hC, fun φ ↦ ?_⟩
  -- Harmonic forms are closed and coclosed, so `d (φ - H φ) = dφ` and `d* (φ - H φ) = d*φ`.
  have hH := (harmonicProjection o hkl hkl' φ).property
  have hd : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1)
      (φ - (harmonicProjection o hkl hkl' φ : SmoothForm _ M ℝ (k + 1))) =
        mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) φ := by
    rw [map_sub, (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1
      (harmonicForms_le_closedForms o hkl' hH), sub_zero]
  have hδ : SmoothForm.codifferential o hkl'
      (φ - (harmonicProjection o hkl hkl' φ : SmoothForm _ M ℝ (k + 1))) =
        SmoothForm.codifferential o hkl' φ := by
    rw [map_sub, codifferential_eq_zero_of_mem_harmonicForms o hkl' hH, sub_zero]
  have hD (α β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
      ⟪⟦SmoothForm.hodgeLaplacian o hkl' α⟧₂, ⟦β⟧₂⟫_ℝ =
        ⟪⟦mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) α⟧₂,
            ⟦mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) β⟧₂⟫_ℝ +
          ⟪⟦SmoothForm.codifferential o hkl' α⟧₂, ⟦SmoothForm.codifferential o hkl' β⟧₂⟫_ℝ := by
    simpa only [hodgeLaplacian_ofCompactSpace, mextDerivₗ_ofCompactSpace,
      codifferential_ofCompactSpace] using
      inner_toL2Form_hodgeLaplacian_eq_add o hkl' (ofCompactSpace _ M _ α) (ofCompactSpace _ M _ β)
  -- With `β = G φ` and `ψ = φ - H φ = Δβ`, `‖ψ‖² = ⟨dβ, dφ⟩ + ⟨d*β, d*φ⟩` and
  -- `‖dβ‖² + ‖d*β‖² = ⟨ψ, β⟩ ≤ C ‖ψ‖²`.
  have h₁ := hD (greenOperator o hkl hkl' φ)
    (φ - (harmonicProjection o hkl hkl' φ : SmoothForm _ M ℝ (k + 1)))
  have h₂ := hD (greenOperator o hkl hkl' φ) (greenOperator o hkl hkl' φ)
  rw [hodgeLaplacian_greenOperator, hd, hδ, real_inner_self_eq_norm_sq] at h₁
  rw [hodgeLaplacian_greenOperator, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h₂
  refine sq_le_mul_add_sq hC
    (h₁.le.trans (add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)))
    (h₂.symm.le.trans ((real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (h φ) (norm_nonneg _)).trans_eq (by ring))))

end TauCeti
