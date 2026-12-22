/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Small perturbations in a chart keep covering

Let `f : X → M` be a topological embedding into a Hausdorff manifold without boundary, modelled on
a finite-dimensional real normed space, and let `C` be a compact set in the interior of its
image. Let `φ` be the extended chart at a point `x₀` and `B` a compact
subset of the chart target. Then every continuous `g : X → M` which agrees with `f` wherever `f`
lands outside `φ⁻¹(B)`, and which read in the chart is sufficiently close to `f` wherever `f`
lands in the chart source, still has `C` in the interior of its image
(`TauCeti.exists_pos_forall_subset_interior_range`).

This is how the region covered by an embedded complex is kept under the perturbations of
Whitehead's and Munkres' construction of a smooth triangulation, each of which is supported in
one coordinate chart. The covering is Brouwer's fixed-point theorem, in the form that a map moving
no point of a closed ball by more than `ε` covers the concentric ball of radius `r - ε`
(`ContinuousOn.surjOn_closedBall_of_dist_le`), applied in the chart to `φ ∘ g ∘ f⁻¹ ∘ φ⁻¹`.

The manifold must not have boundary: on the half-line `[0, ∞)`, the translates `x ↦ x + ε` of
the identity are arbitrarily close to it and miss `0`.

## Main results

* `TauCeti.extChartAt_source_inter_preimage_closedBall_subset_range`: a map close in a chart to an
  embedding whose image contains a ball in the chart covers a smaller ball.
* `TauCeti.exists_pos_forall_subset_interior_range`: a perturbation of `f` supported over a
  compact subset of a chart, and small enough in the chart, keeps `C` in the interior of its
  image.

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

/-- **Maps close in a chart cover a ball.** Let `f : X → M` be a topological embedding into a
charted space, and let `φ` be the extended chart at `x₀`. If a closed ball of radius `r` in the
chart target lies in the chart image of `range f`, then every continuous `g : X → M` which,
wherever `f` lands in the chart source, lands in the chart source within `ε ≥ 0` of `f` in the
chart, takes every point of the chart source whose chart image lies in the concentric ball of
radius `r - ε`. -/
theorem extChartAt_source_inter_preimage_closedBall_subset_range [FiniteDimensional ℝ E]
    (x₀ : M) {X : Type*} [TopologicalSpace X] {f g : X → M}
    (hf : IsEmbedding f) (hg : Continuous g) {c : E} {r ε : ℝ} (hε : 0 ≤ ε)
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
  set finv := invFunOn f univ
  have hfinv : ContinuousOn finv (f '' univ) := by
    -- On the image, `finv` is the inverse of the homeomorphism of `X` onto `range f`.
    rw [image_univ, continuousOn_iff_continuous_domRestrict]
    refine hf.toHomeomorph.symm.continuous.congr fun y => hf.injective ?_
    obtain ⟨x, hx⟩ := y.property
    rw [domRestrict_apply, invFunOn_eq (f := f) (s := univ) ⟨x, mem_univ x, hx⟩]
    exact congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)
  have hmem (z) (hz : z ∈ closedBall c r) : φ.symm z ∈ f '' univ := by
    rw [image_univ]
    exact (hball hz).2
  have hff (z) (hz : z ∈ closedBall c r) : f (finv (φ.symm z)) = φ.symm z :=
    invFunOn_eq (hmem z hz)
  have hsrc (z) (hz : z ∈ closedBall c r) : f (finv (φ.symm z)) ∈ φ.source := by
    rw [hff z hz]
    exact φ.map_target (hball hz).1
  have hcont : ContinuousOn (fun z => φ (g (finv (φ.symm z)))) (closedBall c r) :=
    (continuousOn_extChartAt x₀).comp (hg.comp_continuousOn (hfinv.comp
      ((continuousOn_extChartAt_symm x₀).mono fun z hz => (hball hz).1) hmem))
      fun z hz => (hclose _ (hsrc z hz)).1
  obtain ⟨z, hz, hzw⟩ := hcont.surjOn_closedBall_of_dist_le hε (fun z hz => by
    have := (hclose _ (hsrc z hz)).2
    rwa [hff z hz, φ.right_inv (hball hz).1, ← dist_eq_norm] at this) hwb
  exact ⟨finv (φ.symm z), φ.injOn (hclose _ (hsrc z hz)).1 hws hzw⟩

/-- **Small perturbations in a chart keep covering.** Let `f : X → M` be a topological embedding
into a Hausdorff manifold without boundary, modelled on a finite-dimensional real normed space, and
`C` a compact set in the interior of the image of `f`. Let `φ` be the extended chart at `x₀` and `B`
a compact subset of its target. There is `ε > 0` such that every continuous `g : X → M` which

* lands in the chart source and within `ε` of `f` in the chart, wherever `f` lands in the chart
  source, and
* agrees with `f` wherever `f` lands outside `φ⁻¹(B)`,

still has `C` in the interior of its image. -/
theorem exists_pos_forall_subset_interior_range [I.Boundaryless] [T2Space M]
    [FiniteDimensional ℝ E] (x₀ : M) {X : Type*} [TopologicalSpace X]
    {f : X → M} (hf : IsEmbedding f) {C : Set M} (hC : IsCompact C)
    (hCf : C ⊆ interior (range f)) {B : Set E} (hB : IsCompact B)
    (hBt : B ⊆ (extChartAt I x₀).target) :
    ∃ ε > 0, ∀ g : X → M, Continuous g →
      (∀ x, f x ∈ (extChartAt I x₀).source → g x ∈ (extChartAt I x₀).source ∧
        ‖extChartAt I x₀ (g x) - extChartAt I x₀ (f x)‖ < ε) →
      (∀ x, f x ∉ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B → g x = f x) →
      C ⊆ interior (range g) := by
  set φ := extChartAt I x₀
  -- The part `D` of `C` over `B` is a compact subset of the chart source.
  have hBs : IsCompact (φ.symm '' B) :=
    hB.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hBt)
  set D := C ∩ φ.symm '' B
  have hD : IsCompact D := hC.inter_right hBs.isClosed
  have hDs : D ⊆ φ.source := by
    rintro _ ⟨-, z, hz, rfl⟩
    exact φ.map_target (hBt hz)
  -- Read in the chart, the interior of `range f` is open, and contains a uniform thickening of
  -- the chart image of `D`.
  set W := φ.target ∩ φ.symm ⁻¹' interior (range f)
  have hW : IsOpen W := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) isOpen_interior
  have hDW : φ '' D ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ.map_source (hDs hy), by rw [mem_preimage, φ.left_inv (hDs hy)]; exact hCf hy.1⟩
  obtain ⟨r, hr, hrW⟩ := (hD.image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono hDs)).exists_cthickening_subset_open hW hDW
  refine ⟨r / 2, half_pos hr, fun g hg hclose hagree y hy => ?_⟩
  by_cases hyB : y ∈ φ.symm '' B
  · -- Over `B`, the chart preimage of a ball about `φ y` is a neighbourhood of `y` in `range g`.
    have hys : y ∈ φ.source := hDs ⟨hy, hyB⟩
    have hball : closedBall (φ y) r ⊆ φ.target ∩ φ.symm ⁻¹' range f :=
      ((closedBall_subset_cthickening (mem_image_of_mem φ (show y ∈ D from ⟨hy, hyB⟩)) r).trans
        hrW).trans (inter_subset_inter_right _ (preimage_mono interior_subset))
    refine mem_interior.2 ⟨φ.source ∩ φ ⁻¹' ball (φ y) (r / 2),
      (inter_subset_inter_right _ (preimage_mono ?_)).trans
        (extChartAt_source_inter_preimage_closedBall_subset_range x₀ hf hg (half_pos hr).le hball
          fun x hx => ⟨(hclose x hx).1, (hclose x hx).2.le⟩),
      isOpen_extChartAt_preimage' x₀ isOpen_ball, hys, mem_ball_self (half_pos hr)⟩
    rw [sub_half]
    exact ball_subset_closedBall
  · -- Away from `φ⁻¹(B)`, `g` agrees with `f`.
    refine mem_interior.2 ⟨interior (range f) \ φ.symm '' B, ?_,
      isOpen_interior.sdiff hBs.isClosed, hCf hy, hyB⟩
    rintro w ⟨hw, hwB⟩
    obtain ⟨x, rfl⟩ := interior_subset hw
    refine ⟨x, hagree x fun hx => hwB ?_⟩
    rw [φ.symm_image_eq_source_inter_preimage hBt]
    exact hx

end TauCeti
