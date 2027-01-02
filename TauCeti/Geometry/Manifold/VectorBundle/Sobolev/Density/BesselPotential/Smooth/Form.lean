/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic

/-!
# Smooth differential forms in the distributional Sobolev spaces

A smooth `k`-form on a manifold `M` without boundary is a smooth section of the bundle
`Λᵏ T*M` of alternating `k`-linear forms on the tangent spaces. A square chart partition `P` of the
dual-density bundle of `Λᵏ T*M` defines the Sobolev spaces `H^s(P)` of distributional `k`-forms,
and a smooth `k`-form determines an element of each of them.

## Main definitions

* `TauCeti.SquareChartPartition.ofSmoothForm`: the inclusion `Ωᵏ(M) → H^s(P)` of the smooth
  `k`-forms in the Sobolev space of distributional `k`-forms.

## Main results

* `TauCeti.SquareChartPartition.ofSmoothForm_injective`: the inclusion is injective.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {k : ℕ} {κ : Type*} [Fintype κ]
  (P : SquareChartPartition κ I ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ] DensityBundle I M x)

/-- **The inclusion of the smooth `k`-forms in the Sobolev space** `H^s(P)` of distributional
`k`-forms: a smooth form, as a smooth section of `Λᵏ T*M`, gives a distributional section. -/
def ofSmoothForm (s : ℝ) : SmoothForm I M ℝ k →ₗ[ℝ] P.sobolevSpace s :=
  P.ofContMDiffSection s ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) k).toLinearMap

/-- A smooth `k`-form is included in `H^s(P)` as a smooth section of `Λᵏ T*M`. -/
@[simp]
theorem ofSmoothForm_apply (s : ℝ) (θ : SmoothForm I M ℝ k) :
    P.ofSmoothForm s θ = P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ) := by
  simp [ofSmoothForm]

/-- The inclusion of the smooth `k`-forms in `H^s(P)` is injective. -/
theorem ofSmoothForm_injective (s : ℝ) : Function.Injective (P.ofSmoothForm s) :=
  (P.ofContMDiffSection_injective s).comp (LinearEquiv.injective _)

end TauCeti.SquareChartPartition
