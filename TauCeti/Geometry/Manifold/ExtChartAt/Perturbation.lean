/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Topology.Maps.IsInducing

/-!
# Small perturbations in a chart keep covering

Let `f : X → M` be an inducing map, for instance a topological embedding, into a Hausdorff
manifold without boundary, modelled on a finite-dimensional real normed space, and let `C` be a
compact set in the interior of its image. Let `φ` be the extended chart at a point `x₀` and `B` a
compact subset of the chart target. Then every continuous `g : X → M` which agrees with `f`
wherever `f` lands outside `φ⁻¹(B)`, and which read in the chart is sufficiently close to `f`
wherever `f` lands in the chart source, still has `C` in the interior of its image
(`TauCeti.exists_pos_forall_subset_interior_range`).

This is how the region covered by an embedded complex is kept under the perturbations of
Whitehead's and Munkres' construction of a smooth triangulation, each of which is supported in
one coordinate chart. The covering is Brouwer's fixed-point theorem, in the form that a map moving
no point of a closed ball by more than `ε` covers the concentric ball of radius `r - ε`
(`ContinuousOn.surjOn_closedBall_of_dist_le`), applied in the chart to `φ ∘ g ∘ f⁻¹ ∘ φ⁻¹`.

On a manifold with boundary this fails as stated: on the half-line `[0, ∞)`, the translates
`x ↦ x + ε` of the identity are arbitrarily close to it and miss `0`. It holds again for
perturbations which map the points that `f` sends to the boundary of `M` to the boundary, when
the model has range a closed half-space `{y | c ≤ ℓ y}`, as for Mathlib's `𝓡∂ n`
(`TauCeti.exists_pos_forall_subset_interior_range_of_range_eq`). In the chart, such a
perturbation keeps the hyperplane `ℓ = c`; conjugating it with the reflection in that hyperplane
extends it across the hyperplane to a map close to the identity on a whole ball, to which
Brouwer's theorem applies (`ContinuousOn.surjOn_closedBall_inter_setOf_le_of_dist_le`). This is
the covering step that the chart step of the construction needs at a boundary point.

## Main results

* `TauCeti.extChartAt_source_inter_preimage_closedBall_subset_range`: a map close in a chart to an
  inducing map whose image contains a ball in the chart covers a smaller ball.
* `TauCeti.exists_pos_forall_subset_interior_range`: on a manifold without boundary, a
  perturbation of `f` supported over a compact subset of a chart, and small enough in the chart,
  keeps `C` in the interior of its image.
* `TauCeti.extChartAt_source_inter_preimage_closedBall_subset_range_of_range_eq` and
  `TauCeti.exists_pos_forall_subset_interior_range_of_range_eq`: the same two statements on a
  manifold modelled on a closed half-space, for perturbations which keep the boundary.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together triangulations, Theorems 10.5–10.6).
-/

public section

open Set Function Metric Topology
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Read `g ∘ f⁻¹` in the extended chart `φ` at `x₀`, on a set `D` of the chart target which `φ⁻¹`
maps into the image of an inducing map `f`, where `f⁻¹ = invFunOn f univ`. Let `g` be continuous
and, wherever `f` lands in the chart source, land in the chart source within `ε` of `f` in the
chart. On `D`, `f ∘ f⁻¹ ∘ φ⁻¹` lands in the chart source and is read by `φ` as the identity, and the
reading `y ↦ φ (g (f⁻¹ (φ⁻¹ y)))` is continuous and moves no point by more than `ε`. -/
private theorem continuousOn_extChartAt_comp_invFunOn (x₀ : M) {X : Type*} [TopologicalSpace X]
    [Nonempty X] {f g : X → M} (hf : IsInducing f) (hg : Continuous g) {D : Set E}
    (hD : D ⊆ (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' range f) {ε : ℝ}
    (hclose : ∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
      ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ ≤ ε) :
    (∀ y ∈ D, f (invFunOn f univ ((extChartAt I x₀).symm y)) ∈ (extChartAt I x₀).source ∧
      extChartAt I x₀ (f (invFunOn f univ ((extChartAt I x₀).symm y))) = y) ∧
      ContinuousOn (fun y => extChartAt I x₀ (g (invFunOn f univ ((extChartAt I x₀).symm y))))
        D ∧
      ∀ y ∈ D, dist (extChartAt I x₀ (g (invFunOn f univ ((extChartAt I x₀).symm y)))) y ≤ ε := by
  set φ := extChartAt I x₀
  have hmem (y) (hy : y ∈ D) : φ.symm y ∈ f '' univ := by
    rw [image_univ]
    exact (hD hy).2
  have hff (y) (hy : y ∈ D) : f (invFunOn f univ (φ.symm y)) = φ.symm y := invFunOn_eq (hmem y hy)
  have hsrc (y) (hy : y ∈ D) : f (invFunOn f univ (φ.symm y)) ∈ φ.source := by
    rw [hff y hy]
    exact φ.map_target (hD hy).1
  have hφ (y) (hy : y ∈ D) : φ (f (invFunOn f univ (φ.symm y))) = y := by
    rw [hff y hy, φ.right_inv (hD hy).1]
  refine ⟨fun y hy => ⟨hsrc y hy, hφ y hy⟩, (continuousOn_extChartAt x₀).comp (hg.comp_continuousOn
    ((IsInducing.continuousOn_invFunOn (hf.comp IsInducing.subtypeVal)).comp
      ((continuousOn_extChartAt_symm x₀).mono fun y hy => (hD hy).1) hmem))
    fun y hy => (hclose _ (hsrc y hy)).1, fun y hy => ?_⟩
  have := (hclose _ (hsrc y hy)).2
  rwa [hφ y hy, ← dist_eq_norm] at this

/-- **Maps close in a chart cover a ball.** Let `f : X → M` be an inducing map into a charted
space, and let `φ` be the extended chart at `x₀`. If a closed ball of radius `r` in the
chart target lies in the chart image of `range f`, then every continuous `g : X → M` which,
wherever `f` lands in the chart source, lands in the chart source within `ε ≥ 0` of `f` in the
chart, takes every point of the chart source whose chart image lies in the concentric ball of
radius `r - ε`. -/
theorem extChartAt_source_inter_preimage_closedBall_subset_range [FiniteDimensional ℝ E]
    (x₀ : M) {X : Type*} [TopologicalSpace X] {f g : X → M}
    (hf : IsInducing f) (hg : Continuous g) {c : E} {r ε : ℝ} (hε : 0 ≤ ε)
    (hball : closedBall c r ⊆ (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' range f)
    (hclose : ∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
      ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ ≤ ε) :
    (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' closedBall c (r - ε) ⊆ range g := by
  set φ := extChartAt I x₀
  rintro w ⟨hws, hwb⟩
  have hwr : φ w ∈ closedBall c r := closedBall_subset_closedBall (by linarith) hwb
  obtain ⟨x₁, -⟩ := (hball hwr).2
  have : Nonempty X := ⟨x₁⟩
  -- Read in the chart, `g ∘ f⁻¹` moves no point of the ball by more than `ε`.
  obtain ⟨hff, hcont, hdist⟩ := continuousOn_extChartAt_comp_invFunOn x₀ hf hg hball hclose
  obtain ⟨z, hz, hzw⟩ := hcont.surjOn_closedBall_of_dist_le hε hdist hwb
  exact ⟨invFunOn f univ (φ.symm z), φ.injOn (hclose _ (hff z hz).1).1 hws hzw⟩

/-- **Maps close in a half-space chart cover a ball.** Let `M` be a charted space whose model has
range the closed half-space `S = {y | c ≤ ℓ y}`, let `ℓ v = 1`, and write
`κ = 1 + 4 * ‖ℓ‖ * ‖v‖`. Let `f : X → M` be an inducing map, `φ` the extended chart at `x₀`, and
`z ∈ S` a point such that `closedBall z (κ * r) ∩ S` lies in the chart target and in the chart
image of `range f`. Let `g : X → M` be continuous and, wherever `f` lands in the chart source, land
in the chart source within `ε ≥ 0` of `f` in the chart, and land on the hyperplane `ℓ = c` when
`f` does. Then `g` takes every point of the chart source whose chart image lies in
`closedBall z (r - κ * ε)`. This is the half-space form of
`TauCeti.extChartAt_source_inter_preimage_closedBall_subset_range`. -/
theorem extChartAt_source_inter_preimage_closedBall_subset_range_of_range_eq
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y}) {v : E}
    (hv : ℓ v = 1) (x₀ : M) {X : Type*} [TopologicalSpace X] {f g : X → M} (hf : IsInducing f)
    (hg : Continuous g) {z : E} (hz : c ≤ ℓ z) {r ε : ℝ} (hε : 0 ≤ ε)
    (hball : closedBall z ((1 + 4 * ‖ℓ‖ * ‖v‖) * r) ∩ range I ⊆
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' range f)
    (hclose : ∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
      ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ ≤ ε)
    (hbd : ∀ x, f x ∈ (extChartAt I x₀).source → ℓ (extChartAt I x₀ (f x)) = c →
      ℓ (extChartAt I x₀ (g x)) = c) :
    (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' closedBall z (r - (1 + 4 * ‖ℓ‖ * ‖v‖) * ε) ⊆
      range g := by
  set φ := extChartAt I x₀
  rw [hI] at hball
  set D := closedBall z ((1 + 4 * ‖ℓ‖ * ‖v‖) * r) ∩ {y | c ≤ ℓ y}
  have hφI (w : M) : c ≤ ℓ (φ w) := by
    have : φ w ∈ range I := by rw [extChartAt_coe]; exact mem_range_self _
    rwa [hI] at this
  rintro w ⟨hws, hwb⟩
  -- The chart image of `w` lies in `D`, so `X` is nonempty.
  have hwD : φ w ∈ D := by
    refine ⟨closedBall_subset_closedBall ?_ hwb, hφI w⟩
    have ha : 0 ≤ ‖ℓ‖ * ‖v‖ := by positivity
    have hκε : 0 ≤ (1 + 4 * ‖ℓ‖ * ‖v‖) * ε := by positivity
    have hr : 0 ≤ r := by linarith [dist_nonneg.trans (mem_closedBall.mp hwb)]
    nlinarith [mul_nonneg ha hr]
  obtain ⟨x₁, -⟩ := (hball hwD).2
  have : Nonempty X := ⟨x₁⟩
  -- Read in the chart, `g ∘ f⁻¹` moves no point of `D` by more than `ε` and keeps the hyperplane.
  obtain ⟨hff, hcont, hdist⟩ := continuousOn_extChartAt_comp_invFunOn x₀ hf hg hball hclose
  obtain ⟨y, hy, hyw⟩ := hcont.surjOn_closedBall_inter_setOf_le_of_dist_le hv hz
    (fun y _ => hφI _)
    (fun y hy hyc => by
      have hyD : y ∈ D := ⟨hy, hyc.ge⟩
      refine hbd _ (hff y hyD).1 ?_
      rw [(hff y hyD).2, hyc])
    hε hdist ⟨hwb, hφI w⟩
  exact ⟨invFunOn f univ (φ.symm y), φ.injOn (hclose _ (hff y hy).1).1 hws hyw⟩

/-- **Local covering for the perturbation theorem.** Let the model of `M` have range the closed
half-space `{y | c ≤ ℓ y}`, with `ℓ v = 1` unless `ℓ = 0`, and write `κ = 1 + 4 * ‖ℓ‖ * ‖v‖`.
Let `z` be in the range of the model, with `closedBall z (κ * r) ∩ range I` in the chart target
and in the chart image of `range f`. A continuous `g` which stays within `r / (2 * κ)` of `f` in the
chart and maps the points that `f` sends to the boundary to the boundary takes every point of the
chart source read in `closedBall z (r / 2)`. For `ℓ = 0` this is
`TauCeti.extChartAt_source_inter_preimage_closedBall_subset_range`, otherwise
`TauCeti.extChartAt_source_inter_preimage_closedBall_subset_range_of_range_eq`. -/
private theorem extChartAt_source_inter_preimage_closedBall_half_subset_range
    [FiniteDimensional ℝ E] {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y}) {v : E}
    (hv : ℓ ≠ 0 → ℓ v = 1) (x₀ : M) {X : Type*} [TopologicalSpace X] {f g : X → M}
    (hf : IsInducing f) (hg : Continuous g) {z : E} (hz : z ∈ range I) {r : ℝ} (hr : 0 < r)
    (hball : closedBall z ((1 + 4 * ‖ℓ‖ * ‖v‖) * r) ∩ range I ⊆
      (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' range f)
    (hclose : ∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
      ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ ≤ r / (2 * (1 + 4 * ‖ℓ‖ * ‖v‖)))
    (hbd : ∀ x, f x ∈ I.boundary M → g x ∈ I.boundary M) :
    (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' closedBall z (r / 2) ⊆ range g := by
  set κ := 1 + 4 * ‖ℓ‖ * ‖v‖ with hκdef
  have hκ : 1 ≤ κ := by
    have : 0 ≤ ‖ℓ‖ * ‖v‖ := by positivity
    linarith
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · -- For `ℓ = 0` the range of the model is the whole space, and Brouwer's theorem applies on a
    -- ball.
    have hIu : range I = univ := by
      rw [hI] at hz ⊢
      exact eq_univ_of_forall fun _ => hz
    rw [hIu, inter_univ] at hball
    refine (inter_subset_inter_right _ (preimage_mono (closedBall_subset_closedBall ?_))).trans
      (extChartAt_source_inter_preimage_closedBall_subset_range x₀ hf hg (by positivity)
        hball hclose)
    have : r / (2 * κ) ≤ r / 2 := div_le_div_of_nonneg_left hr.le two_pos (by linarith)
    nlinarith
  · -- For `ℓ ≠ 0`, Brouwer's theorem applies on a ball reflected in the boundary hyperplane.
    have h := extChartAt_source_inter_preimage_closedBall_subset_range_of_range_eq hI (hv hℓ)
      x₀ hf hg (show c ≤ ℓ z by rwa [hI] at hz) (by positivity) hball hclose
      fun x hx hxc => by
        rw [← ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI (hclose x hx).1]
        exact hbd x ((ModelWithCorners.mem_boundary_iff_extChartAt_eq_of_range_eq hℓ hI hx).mpr hxc)
    rw [← hκdef] at h
    rwa [show r - κ * (r / (2 * κ)) = r / 2 by
      field_simp [(zero_lt_one.trans_le hκ).ne']; ring] at h

/-- **Small perturbations in a half-space chart keep covering.** Let `f : X → M` be an inducing
map, for instance a topological embedding, into a Hausdorff manifold modelled on a
finite-dimensional real normed space `E`, whose model has range a closed half-space
`{y | c ≤ ℓ y}`, such as Mathlib's `𝓡∂ n`, or the whole of `E` for `ℓ = 0` and `c ≤ 0`. Let `C`
be a compact set in the interior of the image of `f`, `φ` the extended chart at `x₀` and `B` a
compact subset of its target. There is `ε > 0` such that every continuous `g : X → M` which

* lands in the chart source and within `ε` of `f` in the chart, wherever `f` lands in the chart
  source,
* agrees with `f` wherever `f` lands outside `φ⁻¹(B)`, and
* maps every point that `f` sends to the boundary of `M` to the boundary of `M`,

still has `C` in the interior of its image. Without the last condition this fails: on the
half-line `[0, ∞)`, the translates `y ↦ y + ε` of the identity miss `0`. The case of a manifold
without boundary, where the last condition is vacuous, is
`TauCeti.exists_pos_forall_subset_interior_range`. -/
theorem exists_pos_forall_subset_interior_range_of_range_eq [T2Space M] [FiniteDimensional ℝ E]
    {ℓ : E →L[ℝ] ℝ} {c : ℝ} (hI : range I = {y | c ≤ ℓ y}) (x₀ : M) {X : Type*}
    [TopologicalSpace X] {f : X → M} (hf : IsInducing f) {C : Set M} (hC : IsCompact C)
    (hCf : C ⊆ interior (range f)) {B : Set E} (hB : IsCompact B)
    (hBt : B ⊆ (extChartAt I x₀).target) :
    ∃ ε > 0, ∀ g : X → M, Continuous g →
      (∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
        ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ < ε) →
      (∀ x, f x ∉ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B → g x = f x) →
      (∀ x, f x ∈ I.boundary M → g x ∈ I.boundary M) →
      C ⊆ interior (range g) := by
  -- A vector `v` with `ℓ v = 1` when `ℓ ≠ 0`, which fixes the constant `κ ≥ 1` of the covering.
  obtain ⟨v, hv⟩ : ∃ v : E, ℓ ≠ 0 → ℓ v = 1 := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · exact ⟨0, fun h => (h rfl).elim⟩
    · obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hℓ
      exact ⟨(ℓ u)⁻¹ • u, fun _ => by simp [inv_mul_cancel₀ hu]⟩
  set κ := 1 + 4 * ‖ℓ‖ * ‖v‖
  have hκ : 0 < κ := by positivity
  set φ := extChartAt I x₀
  -- The part `D` of `C` over `B` is a compact subset of the chart source.
  have hBs : IsClosed (φ.symm '' B) := hB.isClosed_extChartAt_symm_image x₀ hBt
  set D := C ∩ φ.symm '' B
  have hDs : D ⊆ φ.source := by
    rintro _ ⟨-, z, hz, rfl⟩
    exact φ.map_target (hBt hz)
  -- Closed balls of a common radius `R` about the chart images of the points of `D`, within the
  -- range of the model, lie in the chart target and in the chart image of `interior (range f)`.
  obtain ⟨R, hR, hRW⟩ := ((hC.inter_right hBs).image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono hDs)).exists_pos_forall_closedBall_inter_range_subset
    isOpen_interior x₀ (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨φ.map_source (hDs hy), by rw [mem_preimage, φ.left_inv (hDs hy)]; exact hCf hy.1⟩)
  refine ⟨R / κ / (2 * κ), by positivity, fun g hg hclose hagree hbd y hy => ?_⟩
  by_cases hyB : y ∈ φ.symm '' B
  · -- Over `B`, the chart preimage of a ball about `φ y` is a neighbourhood of `y` in `range g`.
    have hball : closedBall (φ y) (κ * (R / κ)) ∩ range I ⊆ φ.target ∩ φ.symm ⁻¹' range f := by
      rw [mul_div_cancel₀ _ hκ.ne']
      exact (hRW _ (mem_image_of_mem φ (show y ∈ D from ⟨hy, hyB⟩))).trans
        (inter_subset_inter_right _ (preimage_mono interior_subset))
    exact mem_interior.2 ⟨φ.source ∩ φ ⁻¹' ball (φ y) (R / κ / 2),
      (inter_subset_inter_right _ (preimage_mono ball_subset_closedBall)).trans
        (extChartAt_source_inter_preimage_closedBall_half_subset_range hI hv x₀ hf hg
          (by rw [extChartAt_coe]; exact mem_range_self _) (by positivity) hball
          (fun x hx => ⟨(hclose x hx).1, (hclose x hx).2.le⟩) hbd),
      isOpen_extChartAt_preimage' x₀ isOpen_ball, hDs ⟨hy, hyB⟩, mem_ball_self (by positivity)⟩
  · -- Away from `φ⁻¹(B)`, `g` agrees with `f`.
    refine mem_interior.2 ⟨interior (range f) \ φ.symm '' B, ?_,
      isOpen_interior.sdiff hBs, hCf hy, hyB⟩
    rintro w ⟨hw, hwB⟩
    obtain ⟨x, rfl⟩ := interior_subset hw
    refine ⟨x, hagree x fun hx => hwB ?_⟩
    rw [φ.symm_image_eq_source_inter_preimage hBt]
    exact hx

/-- **Small perturbations in a chart keep covering.** Let `f : X → M` be an inducing map, for
instance a topological embedding, into a Hausdorff manifold without boundary, modelled on a
finite-dimensional real normed space, and `C` a compact set in the interior of the image of `f`.
Let `φ` be the extended chart at `x₀` and `B` a compact subset of its target. There is `ε > 0`
such that every continuous `g : X → M` which

* lands in the chart source and within `ε` of `f` in the chart, wherever `f` lands in the chart
  source, and
* agrees with `f` wherever `f` lands outside `φ⁻¹(B)`,

still has `C` in the interior of its image. This is the case `ℓ = 0` of
`TauCeti.exists_pos_forall_subset_interior_range_of_range_eq`. -/
theorem exists_pos_forall_subset_interior_range [I.Boundaryless] [T2Space M]
    [FiniteDimensional ℝ E] (x₀ : M) {X : Type*} [TopologicalSpace X]
    {f : X → M} (hf : IsInducing f) {C : Set M} (hC : IsCompact C)
    (hCf : C ⊆ interior (range f)) {B : Set E} (hB : IsCompact B)
    (hBt : B ⊆ (extChartAt I x₀).target) :
    ∃ ε > 0, ∀ g : X → M, Continuous g →
      (∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
        ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ < ε) →
      (∀ x, f x ∉ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B → g x = f x) →
      C ⊆ interior (range g) := by
  obtain ⟨ε, hε, hcover⟩ := exists_pos_forall_subset_interior_range_of_range_eq (ℓ := 0) (c := 0)
    (by simp [I.range_eq_univ]) x₀ hf hC hCf hB hBt
  refine ⟨ε, hε, fun g hg hclose hagree => hcover g hg hclose hagree fun x hx => ?_⟩
  simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx

end TauCeti
