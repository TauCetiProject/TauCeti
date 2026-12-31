/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.Worldline
public import TauCeti.Geometry.Manifold.RegularValue.Level.Interior

/-!
# Time slices of a spacetime

The time slice `𝓜ₛ = t⁻¹(s)` of a spacetime of spatial dimension `n` is the set of points at time
`s`. It is closed (`TauCeti.SpacetimeClock.isClosed_time_preimage_singleton`), and the initial
slice `𝓜₀` is the boundary of the spacetime
(`TauCeti.SpacetimeClock.time_preimage_zero`). At a positive time `s` the slice lies in the
interior of the spacetime, where time has no critical points, so it is a regular level of time:
it is an embedded `n`-dimensional submanifold whose tangent space at each point is the spatial
tangent space `ker dt`. For a Ricci flow spacetime, where `n = 3`, the slices at positive times are
therefore three-manifolds, the carriers of the spatial metrics `g_s`. They may be empty,
noncompact and incomplete.

The atlas of a positive time slice, `TauCeti.SpacetimeClock.sliceChartedSpace`, is the
regular-level atlas of time on the interior of the spacetime
(`TauCeti.regularLevelInteriorChartedSpace`), modelled on `Fin n → ℝ`. It is not a global
instance, since it depends on a proof that the time is positive. For it:

* `TauCeti.SpacetimeClock.isManifold_slice`: the slice is a smooth manifold;
* `TauCeti.SpacetimeClock.contMDiff_coe_slice`: its inclusion is smooth;
* `TauCeti.SpacetimeClock.isSmoothEmbedding_coe_slice`: for `n ≠ 0` its inclusion is a smooth
  embedding;
* `TauCeti.SpacetimeClock.injective_mfderiv_coe_slice`: its inclusion has injective differential;
* `TauCeti.SpacetimeClock.range_mfderiv_coe_slice`: its tangent space is `ker dt`
  (`TauCeti.SpacetimeClock.mvfderiv_time_mfderiv_coe_slice` gives one inclusion pointwise);
* `TauCeti.SpacetimeClock.isCompl_range_mfderiv_coe_slice_span_timeVector`: the tangent space of
  the spacetime splits as the tangent space of the slice plus the line spanned by `∂ₜ`. This is
  the splitting `T𝓜 = ker dt ⊕ ⟨∂ₜ⟩` of
  `TauCeti.SpacetimeClock.isCompl_ker_mvfderiv_time_span_timeVector`, which holds at every point
  and through which spatial tensors are extended to the spacetime.

## References

* B. Kleiner and J. Lott, *Singular Ricci flows I*, Definition 1.2.
* R. H. Bamler and B. Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
  Definition 5.1.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SpacetimeClock

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] (C : SpacetimeClock n M) {x : M} {s : ℝ}

/-- A point of a spacetime is an interior point exactly when its time is positive. -/
theorem mem_interior_iff_time_pos : x ∈ (𝓡∂ (n + 1)).interior M ↔ 0 < C.time x :=
  (C.isBoundaryDefiningFunctionOn_time.pos_iff (mem_univ x)).symm

/-- The initial slice is the boundary of the spacetime. -/
theorem time_preimage_zero : C.time ⁻¹' {0} = (𝓡∂ (n + 1)).boundary M :=
  Set.ext C.time_eq_zero_iff

/-- Every time slice is closed in the spacetime. -/
theorem isClosed_time_preimage_singleton (s : ℝ) : IsClosed (C.time ⁻¹' {s}) :=
  isClosed_singleton.preimage C.contMDiff_time.continuous

/-- Time has no critical points: every point of a spacetime is a regular point of time. -/
theorem isRegularPoint_time (x : M) : IsRegularPoint (𝓡∂ (n + 1)) 𝓘(ℝ) C.time x :=
  isRegularPoint_iff_mvfderiv_ne_zero.2 (C.mvfderiv_time_ne_zero x)

/-- A point lies on a slice at a positive time exactly when it is an interior point at that
time. -/
theorem time_eq_iff_mem_interior_and (hs : 0 < s) :
    C.time x = s ↔ x ∈ (𝓡∂ (n + 1)).interior M ∧ C.time x = s := by
  rw [mem_interior_iff_time_pos]
  exact ⟨fun h ↦ ⟨h ▸ hs, h⟩, And.right⟩

/-- The **atlas of a time slice** at a positive time `s`: the regular-level atlas of time on the
interior of the spacetime, carried to the slice `{x // C.time x = s}` by the identity of points
and modelled on `Fin n → ℝ`. -/
@[instance_reducible]
def sliceChartedSpace (hs : 0 < s) : ChartedSpace (Fin n → ℝ) {x : M // C.time x = s} :=
  regularLevelInteriorChartedSpace (fun x _ ↦ C.contMDiff_time.contMDiffAt.of_le (by simp))
    (fun _ ↦ C.time_eq_iff_mem_interior_and hs) (fun x _ ↦ C.isRegularPoint_time x)
    (by simp)

/-- The atlas of a time slice is the regular-level atlas
`TauCeti.regularLevelInteriorChartedSpace` of time. Its charts are therefore given by
`TauCeti.regularLevelInteriorChartedSpace_chartAt`. -/
theorem sliceChartedSpace_eq (hs : 0 < s) :
    C.sliceChartedSpace hs =
      regularLevelInteriorChartedSpace
        (fun x _ ↦ C.contMDiff_time.contMDiffAt.of_le (by simp))
        (fun _ ↦ C.time_eq_iff_mem_interior_and hs) (fun x _ ↦ C.isRegularPoint_time x)
        (by simp) :=
  (rfl)

/-- **A time slice is a smooth manifold.** At a positive time `s`, the slice `{x // C.time x = s}`
is a smooth `n`-dimensional manifold for the atlas `TauCeti.SpacetimeClock.sliceChartedSpace`. -/
theorem isManifold_slice (hs : 0 < s) :
    letI := C.sliceChartedSpace hs
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ {x : M // C.time x = s} :=
  isManifold_regularLevelInterior (by simp) (fun x _ ↦ C.contMDiff_time.contMDiffAt)
    (fun _ ↦ C.time_eq_iff_mem_interior_and hs) (fun x _ ↦ C.isRegularPoint_time x)
    (by simp)

/-- The inclusion of a time slice at a positive time into the spacetime is smooth. -/
theorem contMDiff_coe_slice (hs : 0 < s) :
    letI := C.sliceChartedSpace hs
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) ∞ (Subtype.val : {x : M // C.time x = s} → M) :=
  contMDiff_coe_regularLevelInterior (by simp) (fun x _ ↦ C.contMDiff_time.contMDiffAt)
    (fun _ ↦ C.time_eq_iff_mem_interior_and hs) (fun x _ ↦ C.isRegularPoint_time x)
    (by simp)

/-- **A time slice is an embedded submanifold.** For positive spatial dimension `n` and a positive
time `s`, the inclusion of the slice `{x // C.time x = s}` into the spacetime is a smooth
embedding for the atlas `TauCeti.SpacetimeClock.sliceChartedSpace`. -/
theorem isSmoothEmbedding_coe_slice [NeZero n] (hs : 0 < s) :
    letI := C.sliceChartedSpace hs
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) ∞
      (Subtype.val : {x : M // C.time x = s} → M) :=
  isSmoothEmbedding_coe_regularLevelInterior (by simp) (fun x _ ↦ C.contMDiff_time.contMDiffAt)
    (fun _ ↦ C.time_eq_iff_mem_interior_and hs) (fun x _ ↦ C.isRegularPoint_time x)
    (by simp)

/-- The differential of the inclusion of a time slice at a positive time is injective, in every
spatial dimension. -/
theorem injective_mfderiv_coe_slice (hs : 0 < s) (z : {x : M // C.time x = s}) :
    letI := C.sliceChartedSpace hs
    Function.Injective
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) (Subtype.val : {x : M // C.time x = s} → M) z) :=
  injective_mfderiv_coe_regularLevelInterior (by simp) (fun x _ ↦ C.contMDiff_time.contMDiffAt)
    (fun _ ↦ C.time_eq_iff_mem_interior_and hs) (fun x _ ↦ C.isRegularPoint_time x) (by simp) z

/-- **The tangent space of a time slice is the spatial tangent space.** At a point `z` of the slice
at a positive time, the differential of its inclusion has range `ker dt`. -/
theorem range_mfderiv_coe_slice (hs : 0 < s) (z : {x : M // C.time x = s}) :
    letI := C.sliceChartedSpace hs
    (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) (Subtype.val : {x : M // C.time x = s} → M) z).range =
      (mvfderiv (𝓡∂ (n + 1)) C.time z).ker := by
  rw [ker_mvfderiv]
  exact range_mfderiv_coe_regularLevelInterior _ (fun _ ↦ C.time_eq_iff_mem_interior_and hs)
    (fun x _ ↦ C.isRegularPoint_time x) (by simp) z

/-- Tangent vectors of a time slice at a positive time have no time component: their images
under the inclusion lie in `ker dt`. -/
@[simp]
theorem mvfderiv_time_mfderiv_coe_slice (hs : 0 < s) (z : {x : M // C.time x = s}) :
    letI := C.sliceChartedSpace hs
    ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℝ) z, mvfderiv (𝓡∂ (n + 1)) C.time z
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) (Subtype.val : {x : M // C.time x = s} → M) z v) =
        0 := by
  let := C.sliceChartedSpace hs
  intro v
  have hmem := LinearMap.mem_range_self
    (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) (Subtype.val : {x : M // C.time x = s} → M) z).toLinearMap
    v
  rwa [C.range_mfderiv_coe_slice hs z, LinearMap.mem_ker] at hmem

/-- **The spatial splitting of the tangent space.** At a point `z` of a slice at a positive time,
the tangent space of the spacetime is the direct sum of the tangent space of the slice and the
line spanned by the time vector `∂ₜ`. -/
theorem isCompl_range_mfderiv_coe_slice_span_timeVector (hs : 0 < s)
    (z : {x : M // C.time x = s}) :
    letI := C.sliceChartedSpace hs
    IsCompl
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) (Subtype.val : {x : M // C.time x = s} → M) z).range
      (Submodule.span ℝ {C.timeVector z}) := by
  rw [C.range_mfderiv_coe_slice hs z]
  exact C.isCompl_ker_mvfderiv_time_span_timeVector z

end SpacetimeClock

end TauCeti
