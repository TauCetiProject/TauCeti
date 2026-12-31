/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Norm.Chart

/-!
# Chart bounds on weak differentials from Riemannian bounds

Let `u n : X → M` be maps from a Riemann surface into a manifold with a continuous Riemannian
metric, with weak differentials `du n` on open sets `U n` which exhaust `X`. If the Riemannian norms
of `du n`, read in a source chart, are eventually bounded in `Lᵖ` on patches with compact closure in
the chart, then so are the differentials read in that chart and a target chart, on the patches which
the maps eventually send over a compact subset of the target chart
(`TauCeti.exists_eventually_eLpNorm_chartTangentHom_le`).

This applies `IsCompact.exists_forall_eLpNorm_chartTangentHom_le` to weak differentials, whose chart
readings are locally integrable and hence measurable.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace Bundle
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
  {p : ℝ≥0∞}

/-- **Bounds on the differentials in a pair of charts.** Let the open sets `U n` eventually contain
each compact subset of `X`, and let `du n` be a weak differential of `u n` on `U n`. Suppose that
the Riemannian norms of `du n`, read in the preferred chart `q` at `x`, are bounded in `Lᵖ(W)` for
all large `n`, on every open `W` with compact closure in the target of `q`. Then the differentials
read in `q` and in the preferred chart at `y` are bounded in `Lᵖ(W)` for all large `n`, on every
such `W` whose closure the maps `u n ∘ q.symm` eventually send into the part of the chart at `y`
over a compact subset of its target. -/
theorem exists_eventually_eLpNorm_chartTangentHom_le {u : ℕ → X → M}
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)} {U : ℕ → Set X}
    (hOpen : ∀ n, IsOpen (U n)) (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hdu : ∀ n, HasWeakMFDerivOn I (u n) (du n) (U n)) (x : X) (y : M)
    (hGrad : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ (chartAt ℂ x).target → ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (fun z ↦ ‖(chartAt ℂ x).sourceChartTangentHom (u n) (du n) z‖)
          p (volume.restrict W) ≤ B) :
    let q := chartAt ℂ x
    let ψ := chartAt H y
    let e := ψ.extendTrans I (Homeomorph.refl E)
    ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ q.target →
      ∀ K : Set E, IsCompact K → K ⊆ e.target →
      (∀ᶠ n in atTop, MapsTo (u n ∘ q.symm) (closure (W : Set ℂ)) (e.source ∩ e ⁻¹' K)) →
      ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (chartTangentHom 𝓘(ℝ, ℂ) I q ψ (u n) (du n)) p (volume.restrict W) ≤ B := by
  intro q ψ e W hWc hWq K hK hKe hmaps
  have he : e.toPartialEquiv = extChartAt I y := by
    rw [extChartAt, ← OpenPartialHomeomorph.toPartialEquiv_extendTrans_refl]
  have hKe' : K ⊆ (extChartAt I y).target := he ▸ hKe
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨C, hC⟩ := hK.exists_forall_eLpNorm_chartTangentHom_le (F := ℂ) (X := X) y hKe'
  obtain ⟨B, hB⟩ := hGrad W hWc hWq
  have hQ : IsCompact (q.symm '' closure (W : Set ℂ)) :=
    hWc.image_of_continuousOn (q.continuousOn_symm.mono hWq)
  refine ⟨C * B, ?_⟩
  filter_upwards [hmaps, hB, hU _ hQ] with n hn hBn hQn
  have hmem (z : ℂ) (hz : z ∈ (W : Set ℂ)) :
      u n (q.symm z) ∈ (extChartAt I y).source ∩ extChartAt I y ⁻¹' K := by
    rw [← he]
    exact hn (subset_closure hz)
  -- The weak differential read in the two charts is locally integrable on a set containing `W`.
  have hmeas : AEStronglyMeasurable (chartTangentHom 𝓘(ℝ, ℂ) I q ψ (u n) (du n))
      (volume.restrict W) := by
    obtain ⟨hc, h⟩ := (hasWeakMFDerivOn_iff (hOpen n)).1 (hdu n)
    refine ((h q (IsManifold.chart_mem_maximalAtlas x) ψ
      (IsManifold.chart_mem_maximalAtlas y)).locallyIntegrableOn_deriv.aestronglyMeasurable
        ).mono_measure (Measure.restrict_mono (fun z hz ↦ ?_) le_rfl)
    exact ⟨hWq (subset_closure hz), hQn ⟨z, subset_closure hz, rfl⟩,
      extChartAt_source I y ▸ (hmem z hz).1⟩
  calc _ ≤ C * eLpNorm (fun z ↦ ‖q.sourceChartTangentHom (u n) (du n) z‖)
        p (volume.restrict W) :=
        hC p q _ _ _ hmeas (ae_restrict_of_forall_mem W.isOpen.measurableSet hmem)
    _ ≤ C * B := by gcongr
    _ = ((C * B : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]

end TauCeti
