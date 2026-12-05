/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Images of open sets in extended charts

For a boundaryless model, the extended chart at a point maps open subsets of its source to open
subsets of the model vector space (`IsOpen.image_extChartAt`): the image is the preimage of the
set under the continuous inverse chart, inside the open chart target. This is the open-set
counterpart of `MeasurableSet.image_extChartAt`. Likewise the part of the chart target that the
inverse chart maps into an open set is open (`isOpen_extChartAt_target_inter_preimage`), so
iterated derivatives within it agree with those within the whole chart target
(`iteratedFDerivWithin_extChartAt_target_inter_preimage`). For a map `u : M → N`, the part of the
chart target at `x₀` that `u` sends into the chart source at `y₀`
(`TauCeti.chartPreimageDomain`) is therefore open when `u` is continuous
(`TauCeti.isOpen_chartPreimageDomain`). For any model, in a Hausdorff manifold
the image under the inverse chart of a compact subset of the chart target is closed
(`IsCompact.isClosed_extChartAt_symm_image`).
-/

public section

open Set
open scoped Manifold

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M]

/-- For a boundaryless model, the image in the extended chart at `x` of an open subset of its
source is open. -/
theorem IsOpen.image_extChartAt {s : Set M} (hs : IsOpen s) (x : M)
    (hsub : s ⊆ (extChartAt I x).source) : IsOpen (extChartAt I x '' s) := by
  rw [← inter_eq_right.2 hsub, (extChartAt I x).image_source_inter_eq']
  exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hs

/-- For a boundaryless model, the part of the extended chart target at `x` that the inverse chart
maps into an open set `U` is open. -/
theorem isOpen_extChartAt_target_inter_preimage {U : Set M} (hU : IsOpen U) (x : M) :
    IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
  (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU

/-- For a boundaryless model, at points of the extended chart target that the inverse chart maps
into an open set `U`, iterated derivatives within the chart target agree with those within the
part of it mapped into `U`, since both sets are open. -/
theorem iteratedFDerivWithin_extChartAt_target_inter_preimage {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {U : Set M} (hU : IsOpen U) {x : M} {n : ℕ} {g : E → F} {y : E}
    (hy : y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    iteratedFDerivWithin 𝕜 n g (extChartAt I x).target y =
      iteratedFDerivWithin 𝕜 n g ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) y := by
  rw [iteratedFDerivWithin_of_isOpen n (isOpen_extChartAt_target x) hy.1,
    iteratedFDerivWithin_of_isOpen n (isOpen_extChartAt_target_inter_preimage hU x) hy]

omit [I.Boundaryless] in
/-- In a Hausdorff manifold, the image under the inverse extended chart at `x` of a compact subset
`K` of the chart target is closed. -/
theorem IsCompact.isClosed_extChartAt_symm_image [T2Space M] {K : Set E} (hK : IsCompact K)
    (x : M) (hKt : K ⊆ (extChartAt I x).target) : IsClosed ((extChartAt I x).symm '' K) :=
  (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt)).isClosed

namespace TauCeti

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] {u : M → N}

omit [I.Boundaryless] in
variable (I J) in
/-- The points of the target of the extended chart at `x₀` that `u` maps, through the inverse
chart, into the source of the extended chart at `y₀`. The coefficients of a family of linear maps
along `u` in the preferred charts at `x₀` and `y₀` are read on this set. -/
noncomputable def chartPreimageDomain (x₀ : M) (y₀ : N) (u : M → N) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' (extChartAt J y₀).source)

omit [I.Boundaryless] in
/-- Membership in `TauCeti.chartPreimageDomain`. -/
@[simp] theorem mem_chartPreimageDomain {x₀ : M} {y₀ : N} {y : E} :
    y ∈ chartPreimageDomain I J x₀ y₀ u ↔
      y ∈ (extChartAt I x₀).target ∧ u ((extChartAt I x₀).symm y) ∈ (extChartAt J y₀).source :=
  Iff.rfl

/-- For a boundaryless source model and a continuous map `u`, the part of the chart target at `x₀`
that `u` maps into the chart source at `y₀` is open. -/
theorem isOpen_chartPreimageDomain (hu : Continuous u) (x₀ : M) (y₀ : N) :
    IsOpen (chartPreimageDomain I J x₀ y₀ u) :=
  isOpen_extChartAt_target_inter_preimage (hu.isOpen_preimage _ (isOpen_extChartAt_source y₀)) x₀

end TauCeti
