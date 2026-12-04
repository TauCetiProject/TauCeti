/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The domain and regularity of a change of extended charts

Mathlib describes the source of the change of extended charts `I.extendCoordChange φ' φ` as an
image under the model, `I '' (φ'.symm ≫ₕ φ).source` (`ModelWithCorners.extendCoordChange_source`).
This file describes it on the model-vector-space side, as the part of the target of `φ'.extend I`
that the inverse extended chart maps into the source of `φ`
(`ModelWithCorners.extendCoordChange_source_eq_target_inter_preimage`). This is the form in which
the overlap domain of two extended charts appears in coordinate expressions
`f ∘ (φ'.extend I).symm`. This identification needs no smoothness or atlas assumption.

For two charts of the `C^n` maximal atlas, the change of extended charts is `C^n` on this domain
(`ModelWithCorners.contDiffOn_extend_comp_extend_symm`).
-/

public section

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M]

/-- The domain of the change of extended charts from `φ'` to `φ` is the part of the target of
`φ'.extend I` whose preimage lies in the source of `φ`. -/
theorem ModelWithCorners.extendCoordChange_source_eq_target_inter_preimage
    (I : ModelWithCorners 𝕜 E H) (φ' φ : OpenPartialHomeomorph M H) :
    (I.extendCoordChange φ' φ).source =
      (φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source := by
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
    φ.extend_source]

/-- The change of extended charts `φ.extend I ∘ (φ'.extend I).symm` between two charts of the
`C^n` maximal atlas is `C^n` on the part of the target of `φ'.extend I` that corresponds to the
source of `φ`. -/
theorem ModelWithCorners.contDiffOn_extend_comp_extend_symm [ChartedSpace H M]
    (I : ModelWithCorners 𝕜 E H) {n : WithTop ℕ∞} {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M) :
    ContDiffOn 𝕜 n (φ.extend I ∘ (φ'.extend I).symm)
      ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source) := by
  have := I.contDiffOn_extendCoordChange hφ' hφ
  rwa [I.extendCoordChange_source_eq_target_inter_preimage φ' φ,
    ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans] at this
