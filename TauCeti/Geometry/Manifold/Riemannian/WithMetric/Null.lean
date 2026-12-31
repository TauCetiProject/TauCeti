/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Null sets do not depend on the Riemannian metric

Null sets (`TauCeti.IsNullSet`) and the almost-everywhere filter (`TauCeti.Manifold.ae`) of a
manifold are defined in charts. The copy `TauCeti.WithMetric g` of `M` carrying a metric `g` has the
charts of `M`, so it has the same null sets (`TauCeti.isNullSet_preimage_ofWithMetric_iff`) and the
same almost-everywhere filter (`TauCeti.Manifold.map_ofWithMetric_ae`).
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

open WithMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
  {s : Set M}

/-- A subset of `M` is null exactly when it is null in the copy of `M` carrying a metric `g`. -/
@[simp]
theorem isNullSet_preimage_ofWithMetric_iff :
    IsNullSet I ((ofWithMetric : WithMetric g → M) ⁻¹' s) ↔ IsNullSet I s := by
  have himage (x : WithMetric g) :
      extChartAt I x '' ((ofWithMetric : WithMetric g → M) ⁻¹' s ∩ (extChartAt I x).source) =
        extChartAt I x.ofWithMetric '' (s ∩ (extChartAt I x.ofWithMetric).source) := by
    rw [← preimage_toWithMetric_extChartAt_source g x.ofWithMetric]
    ext z
    exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y.ofWithMetric, hy, (extChartAt_apply x y).symm.trans hz⟩,
      fun ⟨y, hy, hz⟩ ↦ ⟨toWithMetric g y, hy, (extChartAt_apply x _).trans hz⟩⟩
  rw [isNullSet_iff, isNullSet_iff]
  exact ⟨fun h x μ _ ↦ himage (toWithMetric g x) ▸ h (toWithMetric g x) μ,
    fun h x μ _ ↦ (himage x).symm ▸ h x.ofWithMetric μ⟩

/-- The almost-everywhere filter of the copy of `M` carrying a metric `g` is that of `M`: a property
holds almost everywhere on `M` exactly when it does on the copy. -/
@[simp]
theorem Manifold.map_ofWithMetric_ae :
    Filter.map ofWithMetric (Manifold.ae I (WithMetric g)) = Manifold.ae I M := by
  ext s
  rw [Filter.mem_map, Manifold.mem_ae_iff, Manifold.mem_ae_iff, ← preimage_compl,
    isNullSet_preimage_ofWithMetric_iff]

end TauCeti
