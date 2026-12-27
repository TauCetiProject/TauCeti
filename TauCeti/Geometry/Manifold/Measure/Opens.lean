/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AE
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Measure.Atlas

/-!
# Null sets and almost everywhere on open subsets of a manifold

An open subset `U` of a manifold `M` carries the charts it inherits from `M`, so it has its own
chartwise null sets (`TauCeti.IsNullSet`) and almost-everywhere filter `TauCeti.Manifold.ae I U`.
A null set of `M` meets `U` in a null set of `U` (`TauCeti.IsNullSet.preimage_subtypeVal`), so a
property of the points of `M` that holds almost everywhere on `M` holds almost everywhere on `U`
(`TauCeti.Manifold.tendsto_subtypeVal_ae`); this needs no condition on `M`.

For a finite-dimensional `C¹` manifold `M` the converse holds too: a subset of `U` is null in `U`
exactly when it is null in `M` (`TauCeti.isNullSet_image_subtypeVal_iff`), and almost everywhere is
local: a property holds almost everywhere on `M` when every point has an open neighbourhood on
which it holds almost everywhere (`TauCeti.Manifold.ae_of_forall_exists_opens`), so it can be
tested on the members of any open cover (`TauCeti.Manifold.ae_iff_of_iSup_eq_top`). The `C¹`
condition is needed: a merely topological atlas can make a set null in `U` but not in `M`. The
cover may be uncountable and `M` need not be second countable, since nullity is itself local
(`TauCeti.isNullSet_iff_forall_exists_nhds`).
These statements let conditions imposed almost everywhere, such as the distortion inequality of a
quasiregular map, be restricted to open subsets and glued from them.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {U : Opens M}

/-- The trace on an open subset `U` of a null set of `M` is null in `U`, for the charts that `U`
inherits from `M`. -/
theorem IsNullSet.preimage_subtypeVal {s : Set M} (hs : IsNullSet I s) (U : Opens M) :
    IsNullSet I (((↑) : U → M) ⁻¹' s) := by
  refine (isNullSet_iff I _).2 fun x μ _ ↦ measure_mono_null ?_ (hs.chartwise x μ)
  rintro _ ⟨y, ⟨hys, hy⟩, rfl⟩
  exact ⟨y, ⟨hys, (U.mem_extChartAt_source_iff x y).1 hy⟩, (U.extChartAt_apply x y).symm⟩

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- A null subset of an open subset `U` of `M`, for the charts that `U` inherits from `M`, is null
in `M`. -/
theorem IsNullSet.image_subtypeVal {s : Set U} (hs : IsNullSet I s) :
    IsNullSet I (((↑) : U → M) '' s) := by
  refine isNullSet_iff_forall_exists_nhds.2 ?_
  rintro _ ⟨x, -, rfl⟩
  -- Near `x`, the chart of `U` at `x` is the chart of `M` at `x`.
  refine ⟨(chartAt H (x : M)).source ∩ U, inter_mem (chart_source_mem_nhds H (x : M))
    (U.isOpen.mem_nhds x.property), ?_⟩
  refine isNullSet_of_measure_extend_image_eq_zero (fun _ hy ↦ hy.2.1)
    (IsManifold.chart_mem_maximalAtlas (x : M)) (Measure.addHaar (G := E)) ?_
  refine measure_mono_null ?_ (hs.chartwise x Measure.addHaar)
  rintro _ ⟨_, ⟨⟨y, hys, rfl⟩, hy, -⟩, rfl⟩
  refine ⟨y, ⟨hys, (U.mem_extChartAt_source_iff x y).2 ?_⟩, U.extChartAt_apply x y⟩
  rwa [extChartAt_source]

/-- A subset of an open subset `U` of `M` is null in `M` exactly when it is null for the charts
that `U` inherits from `M`. -/
@[simp]
theorem isNullSet_image_subtypeVal_iff {s : Set U} :
    IsNullSet I (((↑) : U → M) '' s) ↔ IsNullSet I s := by
  refine ⟨fun hs ↦ ?_, IsNullSet.image_subtypeVal⟩
  simpa only [preimage_image_eq _ Subtype.val_injective] using hs.preimage_subtypeVal U

namespace Manifold

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- A property of the points of `M` that holds almost everywhere on `M` holds almost everywhere on
each open subset `U`, for the charts that `U` inherits from `M`. -/
theorem tendsto_subtypeVal_ae (U : Opens M) :
    Tendsto ((↑) : U → M) (ae I U) (ae I M) := fun _ hs ↦
  mem_ae_iff.2 ((mem_ae_iff.1 hs).preimage_subtypeVal U)

/-- **Almost everywhere is local.** A property holds almost everywhere on `M` when every point has
an open neighbourhood `U` on which it holds almost everywhere, for the charts that `U` inherits
from `M`. -/
theorem ae_of_forall_exists_opens {p : M → Prop}
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ ∀ᶠ y : U in ae I U, p y) :
    ∀ᶠ x in ae I M, p x := by
  refine ae_iff.2 (isNullSet_iff_forall_exists_nhds.2 fun x _ ↦ ?_)
  obtain ⟨U, hxU, hU⟩ := h x
  refine ⟨U, U.isOpen.mem_nhds hxU, ?_⟩
  have hnull := (ae_iff.1 hU).image_subtypeVal
  convert hnull using 1
  ext y
  exact ⟨fun hy ↦ ⟨⟨y, hy.2⟩, hy.1, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.property⟩⟩

/-- **Almost everywhere on an open cover.** For open sets `U i` covering `M`, a property holds
almost everywhere on `M` exactly when it holds almost everywhere on each `U i`. -/
theorem ae_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) {p : M → Prop} :
    (∀ᶠ x in ae I M, p x) ↔ ∀ i, ∀ᶠ y : U i in ae I (U i), p y := by
  refine ⟨fun h i ↦ tendsto_subtypeVal_ae (U i) h, fun h ↦ ae_of_forall_exists_opens fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Opens.mem_top x))
  exact ⟨U i, hi, h i⟩

end Manifold

end TauCeti
