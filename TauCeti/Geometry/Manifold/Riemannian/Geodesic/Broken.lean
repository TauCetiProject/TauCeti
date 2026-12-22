/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Topology.MetricSpace.CyclicDistanceCut
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.PathSpace.Moore.FreeLoop
public import TauCeti.Topology.PathSpace.Moore.Lipschitz
public import TauCeti.Topology.PathSpace.Moore.BrokenPath
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.PartialProd
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Broken geodesics as Moore loops

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and let `r > 0` be a
radius such that the tangent ball of radius `r` at every point is a normal domain; on a compact
manifold such a radius exists
(`TauCeti.Manifold.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog`).
Two points `x`, `y` at distance less than `r` are joined by the radial geodesic
`s ↦ exp_x (s • log_x y)`, `s ∈ [0, 1]`, which is minimizing and depends continuously on
`(x, y)`. Travelled at unit speed it is a Moore path of length `dist x y`, the
**geodesic segment** from `x` to `y` (`TauCeti.Manifold.geodesicSegment`): at time `t` it is at
`exp_x (min (t / dist x y) 1 • log_x y)`, and it is an isometry from `[0, dist x y]` onto its
image. The segment from a point to itself is the constant Moore path of length zero, which is a
strict unit for concatenation; this is why the segment is parametrized by arc length rather than
on the unit interval. On the unit interval, the radial geodesics form a path interpolation
`TauCeti.Manifold.geodesicInterpolation` on the pairs of points at distance less than `r`
(`TauCeti.Manifold.isPathInterpolation_geodesicInterpolation`).

The local interpolation `TauCeti.Manifold.normalInterpolation` needs a normal ball only at the
first point of a pair, and agrees with `geodesicInterpolation` when the radius is uniform.

Concatenating the segments through points `q 0, …, q n` whose consecutive distances are less
than `r` gives the **broken geodesic** `TauCeti.Manifold.brokenGeodesic` through them, of length
the sum of the consecutive distances. It is the broken Moore path `TauCeti.brokenMoorePath` of
the geodesic interpolation in which each arc lasts the distance between its end points
(`TauCeti.Manifold.brokenGeodesic_eq_brokenMoorePath`). It is `1`-Lipschitz in its time
(`TauCeti.Manifold.lipschitzWith_brokenGeodesic`) and passes through `q i` at the partial sum of
the first `i` consecutive distances (`TauCeti.Manifold.brokenGeodesic_apply_partialSum`).
Closing it up with the segment from `q n` back to `q 0` gives the closed broken geodesic, a free
Moore loop (`TauCeti.Manifold.brokenGeodesicLoop`). On the tuples of a cyclic distance cut
`𝓛ⁿM = {q | dist (q i) (q (i - 1)) ≤ δ i}` with all cut-offs below `r`, this is a continuous map

`geoⁿ : 𝓛ⁿM → 𝓛M`

(`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic`), the map of the finite-dimensional
approximation of the free loop space by broken geodesics. It sends constant tuples to constant
loops of length zero, and because the segment of length zero is a strict unit, it is strictly
compatible with the embedding `ιⁿ : 𝓛ⁿM → 𝓛ⁿ⁺¹M` repeating the first vertex
(`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirst`):
`geoⁿ⁺¹ ∘ ιⁿ = geoⁿ`, and so with its iterates
(`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate`).

## Main definitions

* `TauCeti.Manifold.normalPairPath`: the radial path from `x` to `y ∈ exp_x '' ball 0 r` when
  `ball 0 r` is normal at `x`.
* `TauCeti.Manifold.normalInterpolation`: the radial interpolation on those pairs.
* `TauCeti.Manifold.geodesicInterpolation`: the radial geodesics between points closer than `r`,
  on the unit interval.
* `TauCeti.Manifold.geodesicSegment`: the unit-speed geodesic segment between points at distance
  less than `r`, as a Moore path, continuous in its endpoints.
* `TauCeti.Manifold.brokenGeodesic`: the broken geodesic through a tuple of points.
* `TauCeti.Manifold.brokenGeodesicLoop`: the closed broken geodesic through a cyclic tuple.
* `TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic`: the map `geoⁿ` on a distance cut.

## Main results

* `TauCeti.Manifold.isPathInterpolation_normalInterpolation`: the radial paths interpolate
  pairs `(x, y)` with `ball 0 r` normal at `x` and `y ∈ exp_x '' ball 0 r`.
* `TauCeti.Manifold.geodesicInterpolation_eq_normalInterpolation`: both interpolations agree
  when the normal radius is uniform.
* `TauCeti.Manifold.dist_geodesicSegment_apply`: the geodesic segment travels at unit speed.
* `TauCeti.Manifold.dist_geodesicSegmentUnitPath`: distance on the unit-time parametrization
  scales by the distance between the endpoints.
* `TauCeti.Manifold.lipschitzWith_geodesicSegment`, `TauCeti.Manifold.lipschitzWith_brokenGeodesic`,
  `TauCeti.Manifold.lipschitzWith_brokenGeodesicLoop`: broken geodesics are `1`-Lipschitz.
* `TauCeti.Manifold.geodesicSegment_self`: the segment from a point to itself is the constant
  path of length zero.
* `TauCeti.Manifold.length_brokenGeodesic`, `TauCeti.Manifold.length_brokenGeodesicLoop`: the
  length of a broken geodesic is the sum of the distances between consecutive vertices.
* `TauCeti.Manifold.brokenGeodesic_apply_partialSum`,
  `TauCeti.Manifold.brokenGeodesicLoop_apply_partialSum`: a broken geodesic passes through its
  vertices at the partial sums of the distances between consecutive vertices.
* `TauCeti.Manifold.brokenGeodesicLoop_const`: a constant tuple gives the constant loop.
* `TauCeti.Manifold.geodesicInterpolation_brokenGeodesicLoop_apply`: the radial geodesic from a
  vertex of a closed broken geodesic to a point of the following arc runs along that arc.
* `TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirst`:
  `geoⁿ⁺¹ ∘ ιⁿ = geoⁿ`.
* `TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate`:
  `geoⁿ⁺ᵏ ∘ ιⁿ⁺ᵏ⁻¹ ∘ ⋯ ∘ ιⁿ = geoⁿ`.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section NormalPairs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### Interpolation on normal pairs -/

/-- The radial geodesic on the unit interval from `x` to `y ∈ exp_x '' ball 0 r` when
`ball 0 r` is normal at `x`. -/
def normalPairPath {r : ℝ} (p : normalDomainPairs I M r) : C(unitInterval, M) :=
  let v := riemannianLog I M p.val.1 (ball 0 r) p.val.2
  ⟨fun s ↦ riemannianExp I M p.val.1 ((s : ℝ) • v),
    (continuousOn_riemannianExp p.val.1).comp_continuous
      (continuous_subtypeVal.smul continuous_const) fun s ↦
        (mem_normalDomainPairs.mp p.property).1.smul_riemannianLog_mem_expDomain
          (mem_normalDomainPairs.mp p.property).2 s.property⟩

theorem normalPairPath_apply {r : ℝ} (p : normalDomainPairs I M r) (s : unitInterval) :
    normalPairPath p s =
      riemannianExp I M p.val.1 ((s : ℝ) • riemannianLog I M p.val.1 (ball 0 r) p.val.2) :=
  (rfl)

/-- The radial path starts at the first point of the pair. -/
@[simp] theorem normalPairPath_zero {r : ℝ} (p : normalDomainPairs I M r) :
    normalPairPath p 0 = p.val.1 := by
  simp [normalPairPath_apply]

/-- The radial path ends at the second point of the pair. -/
@[simp] theorem normalPairPath_one {r : ℝ} (p : normalDomainPairs I M r) :
    normalPairPath p 1 = p.val.2 := by
  rw [normalPairPath_apply, Icc.coe_one, one_smul]
  exact riemannianExp_riemannianLog (mem_normalDomainPairs.mp p.property).2

/-- Radial geodesics on normal pairs depend continuously on both endpoints. -/
theorem continuous_normalPairPath {r : ℝ} :
    Continuous (normalPairPath (I := I) (M := M) (r := r)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := normalDomainPairs I M r
  let w (z : P × unitInterval) : TangentBundle I M :=
    TotalSpace.mk' E z.1.val.1 (riemannianLog I M z.1.val.1 (ball 0 r) z.1.val.2)
  have hw : Continuous w :=
    contMDiffOn_totalSpaceMk_riemannianLog_normalDomainPairs.continuousOn.comp_continuous
      (continuous_subtypeVal.comp continuous_fst) fun z ↦ z.1.property
  let G (z : P × unitInterval) : TangentBundle I M :=
    TotalSpace.mk' E z.1.val.1 ((z.2 : ℝ) • (w z).snd)
  have hG : Continuous G := (continuous_subtypeVal.comp continuous_snd).smul_totalSpace hw
  exact continuousOn_riemannianExp_tangentBundle.comp_continuous hG fun z ↦
    (mem_normalDomainPairs.mp z.1.property).1.smul_riemannianLog_mem_expDomain
      (mem_normalDomainPairs.mp z.1.property).2 z.2.property

variable (I) in
open scoped Classical in
/-- Radial interpolation from `x` to `y` when `ball 0 r` is normal at `x` and
`y ∈ exp_x '' ball 0 r`. Outside these pairs the value is the constant path at `x`. -/
def normalInterpolation (r : ℝ) (p : M × M) : C(unitInterval, M) :=
  if h : p ∈ normalDomainPairs I M r then normalPairPath ⟨p, h⟩
  else ContinuousMap.const _ p.1

theorem normalInterpolation_of_mem {r : ℝ} {p : M × M}
    (hp : p ∈ normalDomainPairs I M r) :
    normalInterpolation I r p = normalPairPath ⟨p, hp⟩ := by
  simp only [normalInterpolation, dite_eq_left hp]

theorem normalInterpolation_of_notMem {r : ℝ} {p : M × M}
    (hp : p ∉ normalDomainPairs I M r) :
    normalInterpolation I r p = ContinuousMap.const _ p.1 := by
  simp only [normalInterpolation, dite_eq_right hp]

/-- On a normal pair, interpolation is the exponential of the scaled logarithm. -/
theorem normalInterpolation_apply {r : ℝ} {p : M × M}
    (hp : p ∈ normalDomainPairs I M r) (s : unitInterval) :
    normalInterpolation I r p s =
      riemannianExp I M p.1 ((s : ℝ) • riemannianLog I M p.1 (ball 0 r) p.2) := by
  rw [normalInterpolation_of_mem hp, normalPairPath_apply]

/-- The interpolation starts at the first point, including in the constant case. -/
@[simp] theorem normalInterpolation_apply_zero {r : ℝ} (p : M × M) :
    normalInterpolation I r p 0 = p.1 := by
  by_cases hp : p ∈ normalDomainPairs I M r
  · rw [normalInterpolation_of_mem hp, normalPairPath_zero]
  · rw [normalInterpolation_of_notMem hp, ContinuousMap.const_apply]

/-- On a normal pair the interpolation ends at the second point. -/
theorem normalInterpolation_apply_one {r : ℝ} {p : M × M}
    (hp : p ∈ normalDomainPairs I M r) :
    normalInterpolation I r p 1 = p.2 := by
  rw [normalInterpolation_of_mem hp, normalPairPath_one]

/-- Radial geodesics interpolate pairs `(x, y)` with `ball 0 r` normal at `x` and
`y ∈ exp_x '' ball 0 r`. -/
theorem isPathInterpolation_normalInterpolation (r : ℝ) :
    IsPathInterpolation (normalInterpolation I (M := M) r) (normalDomainPairs I M r) where
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_normalPairPath.congr ?_
    intro p
    simp only [Set.domRestrict_apply, normalInterpolation_of_mem p.property]
  apply_zero p _ := normalInterpolation_apply_zero p
  apply_one _ hp := normalInterpolation_apply_one hp
  apply_diag x hx := by
    ext s
    rw [normalInterpolation_apply hx, (mem_normalDomainPairs.mp hx).1.riemannianLog_self,
      smul_zero, riemannianExp_zero, ContinuousMap.const_apply]

end NormalPairs

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))

/-! ### Geodesic segments -/

section Segment

include hr

/-- For a uniform normal radius, the normal pairs are exactly the pairs at distance less than
that radius. -/
theorem mem_normalDomainPairs_iff_dist_lt (p : M × M) :
    p ∈ normalDomainPairs I M r ↔ dist p.1 p.2 < r := by
  constructor
  · intro hp
    have hy := (mem_normalDomainPairs.mp hp).2
    rw [(hr p.1).image_riemannianExp_ball_eq_ball subset_rfl] at hy
    simpa only [mem_ball, dist_comm] using hy
  · exact fun h ↦ mem_normalDomainPairs.mpr ⟨hr p.1,
      (hr p.1).mem_image_riemannianExp_ball subset_rfl h⟩

/-- The radial geodesic from `x` to `y` on the unit interval, as a continuous function of the
pair `(x, y)` of points at distance less than `r`. -/
def geodesicSegmentUnitPath : C({p : M × M // dist p.1 p.2 < r}, C(unitInterval, M)) :=
  ⟨fun p ↦ normalPairPath ⟨p.val, (mem_normalDomainPairs_iff_dist_lt hr p.val).2 p.property⟩,
    continuous_normalPairPath.comp (continuous_subtypeVal.subtype_mk _)⟩

theorem geodesicSegmentUnitPath_apply (p : {p : M × M // dist p.1 p.2 < r}) (s : unitInterval) :
    geodesicSegmentUnitPath hr p s =
      riemannianExp I M p.val.1 ((s : ℝ) • riemannianLog I M p.val.1 (ball 0 r) p.val.2) :=
  (rfl)

/-- The uniform-radius path is the normal-pair path for the same endpoints. -/
theorem geodesicSegmentUnitPath_eq_normalPairPath (p : {p : M × M // dist p.1 p.2 < r}) :
    geodesicSegmentUnitPath hr p =
      normalPairPath ⟨p.val, (mem_normalDomainPairs_iff_dist_lt hr p.val).2 p.property⟩ :=
  (rfl)

@[simp]
theorem geodesicSegmentUnitPath_zero (p : {p : M × M // dist p.1 p.2 < r}) :
    geodesicSegmentUnitPath hr p 0 = p.val.1 := by
  simp [geodesicSegmentUnitPath_apply]

@[simp]
theorem geodesicSegmentUnitPath_one (p : {p : M × M // dist p.1 p.2 < r}) :
    geodesicSegmentUnitPath hr p 1 = p.val.2 := by
  rw [geodesicSegmentUnitPath_apply, Set.Icc.coe_one, one_smul]
  exact riemannianExp_riemannianLog ((hr p.val.1).mem_image_riemannianExp_ball subset_rfl
      p.property)

theorem geodesicSegmentUnitPath_of_eq (p : {p : M × M // dist p.1 p.2 < r}) (hp : p.val.1 = p.val.2)
    (s : unitInterval) : geodesicSegmentUnitPath hr p s = p.val.1 := by
  rw [geodesicSegmentUnitPath_apply, ← hp, (hr _).riemannianLog_self, smul_zero,
    riemannianExp_zero]

/-- **Geodesic interpolation**: for points `x`, `y` at distance less than `r`, the radial geodesic
`s ↦ exp_x (s • log_x y)` from `x` to `y` on the unit interval, and the constant path at `x`
otherwise. -/
def geodesicInterpolation (p : M × M) : C(unitInterval, M) :=
  if h : dist p.1 p.2 < r then geodesicSegmentUnitPath hr ⟨p, h⟩ else ContinuousMap.const _ p.1

theorem geodesicInterpolation_of_dist_lt (p : M × M) (h : dist p.1 p.2 < r) :
    geodesicInterpolation hr p = geodesicSegmentUnitPath hr ⟨p, h⟩ := by
  simp only [geodesicInterpolation, h, ↓reduceDIte]

/-- With a globally normal radius, the local and uniform interpolations agree. -/
theorem geodesicInterpolation_eq_normalInterpolation (p : M × M) :
    geodesicInterpolation hr p = normalInterpolation I r p := by
  by_cases h : dist p.1 p.2 < r
  · have hp : p ∈ normalDomainPairs I M r :=
      (mem_normalDomainPairs_iff_dist_lt hr p).2 h
    rw [geodesicInterpolation_of_dist_lt hr p h, normalInterpolation_of_mem hp,
      geodesicSegmentUnitPath_eq_normalPairPath hr ⟨p, h⟩]
  · have hp : p ∉ normalDomainPairs I M r :=
      fun hp ↦ h ((mem_normalDomainPairs_iff_dist_lt hr p).1 hp)
    simp only [geodesicInterpolation, h, ↓reduceDIte, normalInterpolation_of_notMem hp]

/-- **The radial geodesics interpolate** between the points at distance less than `r`. -/
theorem isPathInterpolation_geodesicInterpolation :
    IsPathInterpolation (geodesicInterpolation hr) {p : M × M | dist p.1 p.2 < r} where
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((geodesicSegmentUnitPath hr).continuous.comp
      (continuous_subtypeVal.subtype_mk fun p : {p : M × M | dist p.1 p.2 < r} ↦ p.property)).congr
      fun p ↦ (geodesicInterpolation_of_dist_lt hr p.val p.property).symm
  apply_zero p hp := by
    rw [geodesicInterpolation_eq_normalInterpolation]
    exact (isPathInterpolation_normalInterpolation r).apply_zero p
      ((mem_normalDomainPairs_iff_dist_lt hr p).2 hp)
  apply_one p hp := by
    rw [geodesicInterpolation_eq_normalInterpolation]
    exact (isPathInterpolation_normalInterpolation r).apply_one p
      ((mem_normalDomainPairs_iff_dist_lt hr p).2 hp)
  apply_diag x hx := by
    rw [geodesicInterpolation_eq_normalInterpolation]
    exact (isPathInterpolation_normalInterpolation r).apply_diag x
      ((mem_normalDomainPairs_iff_dist_lt hr (x, x)).2 hx)

/-- **The geodesic segment** from `x` to `y`, for points at distance less than `r`: the Moore path
of length `dist x y` running along the radial geodesic `s ↦ exp_x (s • log_x y)` at unit speed,
so that it is at `exp_x (min (t / dist x y) 1 • log_x y)` at time `t`
(`TauCeti.Manifold.geodesicSegment_apply`). It depends continuously on the pair `(x, y)`, and the
segment from a point to itself is the constant path of length zero
(`TauCeti.Manifold.geodesicSegment_self`). -/
def geodesicSegment : C({p : M × M // dist p.1 p.2 < r}, MoorePath M) where
  toFun p := (MoorePath.ofUnitPath (geodesicSegmentUnitPath hr p)).rescale (nnDist p.val.1 p.val.2)
  continuous_toFun :=
    (continuous_rescale_ofUnitPath (isPathInterpolation_geodesicInterpolation hr)
      continuous_subtypeVal (by fun_prop) (fun p ↦ p.property) fun _ ↦ nnDist_eq_zero.1).congr
      fun p ↦ congrArg (fun f ↦ (MoorePath.ofUnitPath f).rescale (nnDist p.val.1 p.val.2))
        (geodesicInterpolation_of_dist_lt hr p.val p.property)

theorem geodesicSegment_def (p : {p : M × M // dist p.1 p.2 < r}) :
    geodesicSegment hr p =
      (MoorePath.ofUnitPath (geodesicSegmentUnitPath hr p)).rescale (nnDist p.val.1 p.val.2) :=
  (rfl)

@[simp]
theorem length_geodesicSegment (p : {p : M × M // dist p.1 p.2 < r}) :
    (geodesicSegment hr p).length = nnDist p.val.1 p.val.2 := by
  rw [geodesicSegment_def, MoorePath.length_rescale]

/-- The geodesic segment from `x` to `y` is at `exp_x (min (t / dist x y) 1 • log_x y)` at time
`t`. -/
theorem geodesicSegment_apply (p : {p : M × M // dist p.1 p.2 < r}) (t : ℝ≥0) :
    geodesicSegment hr p t = riemannianExp I M p.val.1
      (min ((t : ℝ) / dist p.val.1 p.val.2) 1 • riemannianLog I M p.val.1 (ball 0 r) p.val.2) := by
  rw [geodesicSegment_def, MoorePath.rescale_apply, MoorePath.ofUnitPath_apply,
    geodesicSegmentUnitPath_apply, Set.coe_projIcc]
  simp [min_comm, div_nonneg]

@[simp]
theorem source_geodesicSegment (p : {p : M × M // dist p.1 p.2 < r}) :
    (geodesicSegment hr p).source = p.val.1 := by
  rw [geodesicSegment_def, MoorePath.source_rescale, MoorePath.source_ofUnitPath,
    geodesicSegmentUnitPath_zero]

@[simp]
theorem target_geodesicSegment (p : {p : M × M // dist p.1 p.2 < r}) :
    (geodesicSegment hr p).target = p.val.2 := by
  rcases eq_or_ne (nnDist p.val.1 p.val.2) 0 with hp | hp
  · rw [geodesicSegment_def, hp, MoorePath.rescale_zero, MoorePath.target_refl,
      MoorePath.source_ofUnitPath, geodesicSegmentUnitPath_zero, nnDist_eq_zero.1 hp]
  · rw [geodesicSegment_def, MoorePath.target_rescale _ hp, MoorePath.target_ofUnitPath,
      geodesicSegmentUnitPath_one]

/-- At the time `s * dist x y`, the geodesic segment from `x` to `y` is at the point of parameter
`s` of the radial geodesic on the unit interval. -/
theorem geodesicSegment_apply_nnDist_mul (p : {p : M × M // dist p.1 p.2 < r})
    (s : unitInterval) :
    geodesicSegment hr p (nnDist p.val.1 p.val.2 * unitInterval.toNNReal s) =
      geodesicSegmentUnitPath hr p s := by
  rcases eq_or_ne (nnDist p.val.1 p.val.2) 0 with hp | hp
  · rw [geodesicSegmentUnitPath_of_eq hr p (nnDist_eq_zero.1 hp), hp, zero_mul,
      ← MoorePath.source_def, source_geodesicSegment]
  · rw [geodesicSegment_def, MoorePath.rescale_apply, MoorePath.length_ofUnitPath, one_mul,
      mul_div_cancel_left₀ _ hp, MoorePath.ofUnitPath_apply, unitInterval.coe_toNNReal,
      Set.projIcc_val]

/-- The geodesic segment between equal points is the constant Moore path of length zero. -/
theorem geodesicSegment_of_eq (p : {p : M × M // dist p.1 p.2 < r}) (hp : p.val.1 = p.val.2) :
    geodesicSegment hr p = MoorePath.refl p.val.1 := by
  rw [geodesicSegment_def, nnDist_eq_zero.2 hp, MoorePath.rescale_zero,
    MoorePath.source_ofUnitPath, geodesicSegmentUnitPath_zero]

/-- The geodesic segment from a point to itself is the constant Moore path of length zero. -/
@[simp]
theorem geodesicSegment_self (x : M) (hx : dist x x < r) :
    geodesicSegment hr ⟨(x, x), hx⟩ = MoorePath.refl x :=
  geodesicSegment_of_eq hr _ rfl

/-- **The geodesic segment travels at unit speed:** two of its points at times `s` and `t` up to
its length `dist x y` are at distance `|s - t|`. -/
theorem dist_geodesicSegment_apply (p : {p : M × M // dist p.1 p.2 < r}) {s t : ℝ≥0}
    (hs : s ≤ (geodesicSegment hr p).length) (ht : t ≤ (geodesicSegment hr p).length) :
    dist (geodesicSegment hr p s) (geodesicSegment hr p t) = |(s : ℝ) - t| := by
  obtain ⟨⟨x, y⟩, hxy⟩ := p
  rw [length_geodesicSegment] at hs ht
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hpos
  · have hd : nnDist x y = 0 := by rw [← NNReal.coe_eq_zero, coe_nnDist, ← h0]
    rw [hd, nonpos_iff_eq_zero] at hs ht
    simp [hs, ht]
  have hy := (hr x).mem_image_riemannianExp_ball subset_rfl hxy
  -- The logarithm `v = log_x y` has norm `dist x y`, and the segment is `exp_x ((t / ‖v‖) • v)`.
  have hnorm := (hr x).dist_eq_norm_riemannianLog_of_mem_ball subset_rfl
    (by rwa [mem_ball, dist_comm])
  have hmin : ‖riemannianLog I M x (ball 0 r) y‖ ≤
      dist x (riemannianExp I M x (riemannianLog I M x (ball 0 r) y)) := by
    rw [riemannianExp_riemannianLog hy, hnorm]
  have hs' : (s : ℝ) / dist x y ≤ 1 := (div_le_one hpos).2 (by exact_mod_cast hs)
  have ht' : (t : ℝ) / dist x y ≤ 1 := (div_le_one hpos).2 (by exact_mod_cast ht)
  rw [geodesicSegment_apply, geodesicSegment_apply, min_eq_left hs', min_eq_left ht',
    dist_riemannianExp_smul_riemannianExp_smul hmin ⟨by positivity, hs'⟩ ⟨by positivity, ht'⟩,
    ← hnorm, ← sub_div, abs_div, abs_of_pos hpos]
  field_simp

/-- The distance along a unit-time short segment is its end-to-end distance times
the distance between parameters. -/
theorem dist_geodesicSegmentUnitPath (x y : M) (hxy : dist x y < r) (s t : unitInterval) :
    dist (geodesicSegmentUnitPath hr ⟨(x, y), hxy⟩ s)
      (geodesicSegmentUnitPath hr ⟨(x, y), hxy⟩ t) = dist x y * dist s t := by
  rw [← geodesicSegment_apply_nnDist_mul hr _ s, ← geodesicSegment_apply_nnDist_mul hr _ t,
    dist_geodesicSegment_apply hr _]
  · simp only [NNReal.coe_mul, coe_nnDist, unitInterval.coe_toNNReal, Subtype.dist_eq,
      Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg dist_nonneg]
  all_goals
    rw [length_geodesicSegment]
    exact mul_le_of_le_one_right zero_le (unitInterval.toNNReal_le_one _)

/-- Every point of a unit-time short segment lies within the end-to-end distance of its start. -/
theorem dist_geodesicSegmentUnitPath_le_dist
    (p : {p : M × M // dist p.1 p.2 < r}) (s : unitInterval) :
    dist (geodesicSegmentUnitPath hr p s) p.val.1 ≤ dist p.val.1 p.val.2 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := p
  calc
    _ = dist (geodesicSegmentUnitPath hr ⟨(x, y), hxy⟩ s)
        (geodesicSegmentUnitPath hr ⟨(x, y), hxy⟩ 0) := by
      rw [geodesicSegmentUnitPath_zero]
    _ = dist x y * dist s 0 := dist_geodesicSegmentUnitPath hr x y hxy s 0
    _ ≤ _ := mul_le_of_le_one_right dist_nonneg (by
      rw [Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg s.property.1]
      exact s.property.2)

/-- The geodesic segment is `1`-Lipschitz in its time: it travels at unit speed up to its length,
and stops there. -/
theorem lipschitzWith_geodesicSegment (p : {p : M × M // dist p.1 p.2 < r}) :
    LipschitzWith 1 (geodesicSegment hr p) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [← MoorePath.apply_min_length (geodesicSegment hr p) s,
    ← MoorePath.apply_min_length (geodesicSegment hr p) t,
    dist_geodesicSegment_apply hr p (min_le_right _ _) (min_le_right _ _), NNReal.coe_one, one_mul,
    NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
  simpa using abs_min_sub_min_le_max (s : ℝ) (geodesicSegment hr p).length t
    (geodesicSegment hr p).length

end Segment

/-! ### Broken geodesics -/

section Broken

/-- If consecutive points of `q 0, …, q (n + 1)` are at distance less than `r`, so are those of
`q 1, …, q (n + 1)`. -/
private theorem forall_dist_tail_lt {n : ℕ} {q : Fin (n + 2) → M}
    (h : ∀ i : Fin (n + 1), dist (q i.castSucc) (q i.succ) < r) (i : Fin n) :
    dist (Fin.tail q i.castSucc) (Fin.tail q i.succ) < r := by
  simpa only [Fin.tail, Fin.succ_castSucc] using h i.succ

/-- The distances between consecutive vertices of `q 0, …, q (n + 1)`, after the first one, are
those of `q 1, …, q (n + 1)`. -/
private theorem tail_nnDist_castSucc_succ {n : ℕ} (q : Fin (n + 2) → M) :
    Fin.tail (fun k : Fin (n + 1) ↦ nnDist (q k.castSucc) (q k.succ)) =
      fun k : Fin n ↦ nnDist (Fin.tail q k.castSucc) (Fin.tail q k.succ) := by
  funext k
  simp only [Fin.tail, Fin.succ_castSucc]

include hr

/-- **The broken geodesic** through points `q 0, …, q n` whose consecutive distances are less than
`r`: the concatenation of the geodesic segments from `q i` to `q (i + 1)`, that is, the broken
Moore path of the geodesic interpolation in which each arc lasts the distance between its end
points. -/
def brokenGeodesic (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) : MoorePath M :=
  brokenMoorePath (isPathInterpolation_geodesicInterpolation hr) n q
    (fun i ↦ nnDist (q i.castSucc) (q i.succ)) fun i ↦ ⟨h i, nnDist_eq_zero.1⟩

/-- Broken geodesics are the broken Moore paths of the geodesic interpolation in which each arc
lasts the distance between its end points. -/
theorem brokenGeodesic_eq_brokenMoorePath (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) :
    brokenGeodesic hr n q h = brokenMoorePath (isPathInterpolation_geodesicInterpolation hr) n q
      (fun i ↦ nnDist (q i.castSucc) (q i.succ)) fun i ↦ ⟨h i, nnDist_eq_zero.1⟩ :=
  (rfl)

@[simp]
theorem brokenGeodesic_zero (q : Fin 1 → M) (h : ∀ i : Fin 0, dist (q i.castSucc) (q i.succ) < r) :
    brokenGeodesic hr 0 q h = MoorePath.refl (q 0) :=
  brokenMoorePath_zero _ _ _ _

@[simp]
theorem source_brokenGeodesic (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) :
    (brokenGeodesic hr n q h).source = q 0 :=
  source_brokenMoorePath _ _ _ _ _

@[simp]
theorem target_brokenGeodesic (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) :
    (brokenGeodesic hr n q h).target = q (Fin.last n) :=
  target_brokenMoorePath _ _ _ _ _

/-- The broken geodesic through `q 0, …, q (n + 1)` is the geodesic segment from `q 0` to `q 1`
followed by the broken geodesic through `q 1, …, q (n + 1)`. -/
theorem brokenGeodesic_succ (n : ℕ) (q : Fin (n + 2) → M)
    (h : ∀ i : Fin (n + 1), dist (q i.castSucc) (q i.succ) < r)
    (h' : ∀ i : Fin n, dist (Fin.tail q i.castSucc) (Fin.tail q i.succ) < r) :
    brokenGeodesic hr (n + 1) q h =
      (geodesicSegment hr ⟨(q (Fin.castSucc 0), q (Fin.succ 0)), h 0⟩).trans
        (brokenGeodesic hr n (Fin.tail q) h')
        (by
          rw [target_geodesicSegment]
          exact (source_brokenGeodesic hr n (Fin.tail q) h').symm) := by
  rw [brokenGeodesic, brokenMoorePath_succ _ n q _ _ fun i ↦ ⟨h' i, nnDist_eq_zero.1⟩]
  congr 1
  rw [geodesicSegment_def, geodesicInterpolation_of_dist_lt hr _ (h 0)]

/-- The broken geodesic only depends on its vertices. -/
theorem brokenGeodesic_congr {n : ℕ} {q q' : Fin (n + 1) → M}
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r)
    (h' : ∀ i : Fin n, dist (q' i.castSucc) (q' i.succ) < r) (hq : q = q') :
    brokenGeodesic hr n q h = brokenGeodesic hr n q' h' := by
  subst hq
  rfl

/-- The length of a broken geodesic is the sum of the distances between consecutive vertices. -/
@[simp]
theorem length_brokenGeodesic (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) :
    (brokenGeodesic hr n q h).length = ∑ i : Fin n, nnDist (q i.castSucc) (q i.succ) :=
  length_brokenMoorePath _ _ _ _ _

/-- The broken geodesic through a constant tuple is the constant path of length zero. -/
@[simp]
theorem brokenGeodesic_const (n : ℕ) (x : M)
    (h : ∀ i : Fin n, dist ((fun _ ↦ x : Fin (n + 1) → M) i.castSucc)
      ((fun _ ↦ x : Fin (n + 1) → M) i.succ) < r) :
    brokenGeodesic hr n (fun _ ↦ x) h = MoorePath.refl x := by
  induction n with
  | zero => exact brokenGeodesic_zero hr _ h
  | succ n ih =>
    rw [brokenGeodesic_succ hr n (fun _ ↦ x) h fun _ ↦ h 0]
    simp only [geodesicSegment_self, MoorePath.refl_trans]
    exact ih _

/-- The broken geodesics through the tuples whose consecutive distances are less than `r` depend
continuously on the tuple. -/
theorem continuous_brokenGeodesic (n : ℕ) :
    Continuous fun q : {q : Fin (n + 1) → M // ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r} ↦
      brokenGeodesic hr n q.val q.property :=
  continuous_brokenMoorePath _ n continuous_subtypeVal
    (continuous_pi fun _ ↦ ((continuous_apply _).comp continuous_subtypeVal).nnDist
      ((continuous_apply _).comp continuous_subtypeVal)) _

/-- Repeating the first vertex does not change the broken geodesic: the geodesic segment from
`q 0` to itself is the constant path of length zero, a strict unit for concatenation. -/
theorem brokenGeodesic_cons_of_eq (n : ℕ) {x : M} {q : Fin (n + 1) → M} (hx : x = q 0)
    (h : ∀ i : Fin (n + 1), dist ((Fin.cons x q : Fin (n + 2) → M) i.castSucc)
      ((Fin.cons x q : Fin (n + 2) → M) i.succ) < r)
    (h' : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) :
    brokenGeodesic hr (n + 1) (Fin.cons x q) h = brokenGeodesic hr n q h' := by
  rw [brokenGeodesic_succ hr n _ h (by simpa only [Fin.tail_cons] using h')]
  have hseg : geodesicSegment hr ⟨((Fin.cons x q : Fin (n + 2) → M) (Fin.castSucc 0),
      (Fin.cons x q : Fin (n + 2) → M) (Fin.succ 0)), h 0⟩ = MoorePath.refl x :=
    geodesicSegment_of_eq hr _ (by simp [hx])
  simp only [hseg, MoorePath.refl_trans]
  exact brokenGeodesic_congr hr _ _ (Fin.tail_cons _ _)

/-- A broken geodesic is `1`-Lipschitz in its time. -/
theorem lipschitzWith_brokenGeodesic (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) :
    LipschitzWith 1 (brokenGeodesic hr n q h) := by
  induction n with
  | zero =>
    rw [brokenGeodesic_zero]
    exact MoorePath.lipschitzWith_refl _ _
  | succ n ih =>
    rw [brokenGeodesic_succ hr n q h (forall_dist_tail_lt h)]
    exact MoorePath.lipschitzWith_trans _ (lipschitzWith_geodesicSegment hr _) (ih _ _)

/-- **The broken geodesic passes through its vertices at the partial sums of the distances:** it is
at `q i` at the time `d(q 0, q 1) + ⋯ + d(q (i - 1), q i)`. -/
theorem brokenGeodesic_apply_partialSum (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) (i : Fin (n + 1)) :
    brokenGeodesic hr n q h
      (Fin.partialSum (fun k : Fin n ↦ nnDist (q k.castSucc) (q k.succ)) i) = q i := by
  induction n with
  | zero =>
    rw [Fin.fin_one_eq_zero i, Fin.partialSum_zero, brokenGeodesic_zero, MoorePath.refl_apply]
  | succ n ih =>
    rw [brokenGeodesic_succ hr n q h (forall_dist_tail_lt h)]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.partialSum_zero, ← MoorePath.source_def, MoorePath.source_trans,
        source_geodesicSegment]
      exact congrArg q Fin.castSucc_zero
    · rw [Fin.partialSum_succ', tail_nnDist_castSucc_succ,
        ← length_geodesicSegment hr ⟨(q (Fin.castSucc 0), q (Fin.succ 0)), h 0⟩,
        MoorePath.trans_apply_length_add]
      exact ih (Fin.tail q) (forall_dist_tail_lt h) j

/-- **Between two vertices the broken geodesic runs along the geodesic segment joining them:** at
the time `d(q 0, q 1) + ⋯ + d(q (i - 1), q i) + t`, for `t ≤ d(q i, q (i + 1))`, it is at the point
of time `t` of the geodesic segment from `q i` to `q (i + 1)`. -/
theorem brokenGeodesic_apply_partialSum_add (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) (i : Fin n) {t : ℝ≥0}
    (ht : t ≤ nnDist (q i.castSucc) (q i.succ)) :
    brokenGeodesic hr n q h
      (Fin.partialSum (fun k : Fin n ↦ nnDist (q k.castSucc) (q k.succ)) i.castSucc + t) =
      geodesicSegment hr ⟨(q i.castSucc, q i.succ), h i⟩ t := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [brokenGeodesic_succ hr n q h (forall_dist_tail_lt h)]
    induction i using Fin.cases with
    | zero =>
      have h0 : Fin.partialSum (fun k : Fin (n + 1) ↦ nnDist (q k.castSucc) (q k.succ))
          (Fin.castSucc 0) = 0 := by
        rw [Fin.castSucc_zero, Fin.partialSum_zero]
      rw [h0, zero_add, MoorePath.trans_apply_of_le]
      rwa [length_geodesicSegment]
    | succ j =>
      have ht' : t ≤ nnDist (Fin.tail q j.castSucc) (Fin.tail q j.succ) := by
        simpa only [Fin.tail, Fin.succ_castSucc] using ht
      have hj : Fin.partialSum (fun k : Fin (n + 1) ↦ nnDist (q k.castSucc) (q k.succ))
          j.succ.castSucc = nnDist (q (Fin.castSucc 0)) (q (Fin.succ 0)) +
            Fin.partialSum (fun k : Fin n ↦ nnDist (Fin.tail q k.castSucc) (Fin.tail q k.succ))
              j.castSucc := by
        rw [← Fin.succ_castSucc, Fin.partialSum_succ', tail_nnDist_castSucc_succ]
      rw [hj, add_assoc (nnDist (q (Fin.castSucc 0)) (q (Fin.succ 0))),
        ← length_geodesicSegment hr ⟨(q (Fin.castSucc 0), q (Fin.succ 0)), h 0⟩,
        MoorePath.trans_apply_length_add, ih (Fin.tail q) (forall_dist_tail_lt h) j ht']
      simp only [Fin.tail, Fin.succ_castSucc]

/-- The length of a broken geodesic is the last partial sum of the distances between consecutive
vertices: the broken geodesic reaches its last vertex at its length. -/
theorem length_brokenGeodesic_eq_partialSum (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i : Fin n, dist (q i.castSucc) (q i.succ) < r) :
    (brokenGeodesic hr n q h).length =
      Fin.partialSum (fun k : Fin n ↦ nnDist (q k.castSucc) (q k.succ)) (Fin.last n) := by
  rw [length_brokenGeodesic, Fin.partialSum_last]

end Broken

/-! ### Closed broken geodesics -/

section Loop

/-- If every point of a cyclic tuple `q 0, …, q n` is at distance less than `r` from the preceding
one, `q n` preceding `q 0`, then consecutive points of `q 0, …, q n, q 0` are at distance less than
`r`. -/
private theorem forall_dist_snoc_lt {n : ℕ} {q : Fin (n + 1) → M}
    (h : ∀ i, dist (q i) (q (i - 1)) < r) (i : Fin (n + 1)) :
    dist ((Fin.snoc q (q 0) : Fin (n + 2) → M) i.castSucc)
      ((Fin.snoc q (q 0) : Fin (n + 2) → M) i.succ) < r := by
  rw [Fin.snoc_castSucc, Fin.snoc_self_zero_succ]
  exact dist_add_one_lt_of_forall_dist_sub_one_lt h i

/-- The edges of `q 0, …, q n, q 0` are the cyclic edges of `q`. -/
private theorem nnDist_snoc_castSucc_succ {n : ℕ} (q : Fin (n + 1) → M) :
    (fun k : Fin (n + 1) ↦ nnDist ((Fin.snoc q (q 0) : Fin (n + 2) → M) k.castSucc)
      ((Fin.snoc q (q 0) : Fin (n + 2) → M) k.succ)) = fun k ↦ nnDist (q k) (q (k + 1)) :=
  funext fun k ↦ by rw [Fin.snoc_castSucc, Fin.snoc_self_zero_succ]

include hr

/-- **The closed broken geodesic** through a cyclic tuple `q 0, …, q n` in which every point is at
distance less than `r` from the preceding one, `q n` preceding `q 0`: the free Moore loop at `q 0`
concatenating the geodesic segments from `q 0` to `q 1`, …, from `q (n - 1)` to `q n`, and from
`q n` back to `q 0`. -/
def brokenGeodesicLoop (n : ℕ) (q : Fin (n + 1) → M) (h : ∀ i, dist (q i) (q (i - 1)) < r) :
    MooreFreeLoopSpace M where
  toMoorePath := brokenGeodesic hr (n + 1) (Fin.snoc q (q 0)) (forall_dist_snoc_lt h)
  target_eq_source := by
    rw [target_brokenGeodesic, source_brokenGeodesic, Fin.snoc_last, Fin.snoc_apply_zero]

/-- The closed broken geodesic through `q 0, …, q n` is the broken geodesic through
`q 0, …, q n, q 0`. -/
theorem toMoorePath_brokenGeodesicLoop (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r)
    (h' : ∀ i : Fin (n + 1), dist ((Fin.snoc q (q 0) : Fin (n + 2) → M) i.castSucc)
      ((Fin.snoc q (q 0) : Fin (n + 2) → M) i.succ) < r) :
    (brokenGeodesicLoop hr n q h).toMoorePath = brokenGeodesic hr (n + 1) (Fin.snoc q (q 0)) h' :=
  (rfl)

@[simp]
theorem basepoint_brokenGeodesicLoop (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) :
    (brokenGeodesicLoop hr n q h).basepoint = q 0 := by
  rw [← MooreFreeLoopSpace.source_toMoorePath,
    toMoorePath_brokenGeodesicLoop hr n q h (forall_dist_snoc_lt h), source_brokenGeodesic,
    Fin.snoc_apply_zero]

/-- The length of the closed broken geodesic through a cyclic tuple is the sum of the distances
from each point to the preceding one. -/
@[simp]
theorem length_brokenGeodesicLoop (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) :
    (brokenGeodesicLoop hr n q h).length = ∑ i, nnDist (q i) (q (i - 1)) := by
  rw [← MooreFreeLoopSpace.length_toMoorePath,
    toMoorePath_brokenGeodesicLoop hr n q h (forall_dist_snoc_lt h), length_brokenGeodesic,
    ← Equiv.sum_comp (Equiv.addRight 1) fun i ↦ nnDist (q i) (q (i - 1))]
  simp only [Fin.snoc_castSucc, Fin.snoc_self_zero_succ, Equiv.coe_addRight, add_sub_cancel_right,
    nnDist_comm]

/-- The closed broken geodesic through a constant tuple is the constant loop of length zero. -/
@[simp]
theorem brokenGeodesicLoop_const (n : ℕ) (x : M)
    (h : ∀ i : Fin (n + 1), dist ((fun _ ↦ x : Fin (n + 1) → M) i)
      ((fun _ ↦ x : Fin (n + 1) → M) (i - 1)) < r) :
    brokenGeodesicLoop hr n (fun _ ↦ x) h = MooreFreeLoopSpace.const x := by
  ext1
  rw [toMoorePath_brokenGeodesicLoop hr n _ h (forall_dist_snoc_lt h),
    MooreFreeLoopSpace.toMoorePath_const, ← brokenGeodesic_const hr (n + 1) x (fun _ ↦ h 0)]
  refine brokenGeodesic_congr hr _ _ (funext fun i ↦ ?_)
  induction i using Fin.cases with
  | zero => rw [Fin.snoc_apply_zero]
  | succ j => rw [Fin.snoc_self_zero_succ]

/-- Repeating the first vertex of a cyclic tuple does not change its closed broken geodesic. -/
theorem brokenGeodesicLoop_cons (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r)
    (h' : ∀ i, dist ((Fin.cons (q 0) q : Fin (n + 2) → M) i)
      ((Fin.cons (q 0) q : Fin (n + 2) → M) (i - 1)) < r) :
    brokenGeodesicLoop hr (n + 1) (Fin.cons (q 0) q) h' = brokenGeodesicLoop hr n q h := by
  ext1
  rw [toMoorePath_brokenGeodesicLoop hr _ _ h' (forall_dist_snoc_lt h'),
    toMoorePath_brokenGeodesicLoop hr n q h (forall_dist_snoc_lt h)]
  have hq : (Fin.snoc (Fin.cons (q 0) q : Fin (n + 2) → M) ((Fin.cons (q 0) q : Fin (n + 2) → M) 0)
      : Fin (n + 3) → M) = Fin.cons (q 0) (Fin.snoc q (q 0) : Fin (n + 2) → M) := by
    rw [Fin.cons_zero, Fin.cons_snoc_eq_snoc_cons]
  rw [brokenGeodesic_congr hr _ (hq ▸ forall_dist_snoc_lt h') hq]
  exact brokenGeodesic_cons_of_eq hr (n + 1)
    (by rw [Fin.snoc_apply_zero]) _ _

/-- Repeating the first vertex of a cyclic tuple `k` more times, `(q₀, …, q₀, q₁, …, qₙ)` with `q₀`
repeated `k + 1` times, does not change its closed broken geodesic. -/
theorem brokenGeodesicLoop_repeatFirstIterate (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) (k : ℕ)
    (h' : ∀ j : Fin (n + k + 1),
      dist (q ⟨j - k, by omega⟩) (q ⟨(j - 1 : Fin (n + k + 1)) - k, by omega⟩) < r) :
    brokenGeodesicLoop hr (n + k) (fun j ↦ q ⟨j - k, by omega⟩) h' =
      brokenGeodesicLoop hr n q h := by
  induction k with
  -- For `k = 0` the tuple is `q`, since `j - 0` reduces to `j`.
  | zero => congr 1
  | succ k ih =>
    -- The edges of the tuple repeating `q₀` only `k` more times are edges of `q` or have length
    -- zero, so they are shorter than `r`.
    have hk : ∀ j : Fin (n + k + 1),
        dist (q ⟨j - k, by omega⟩) (q ⟨(j - 1 : Fin (n + k + 1)) - k, by omega⟩) < r :=
      fun j ↦ (dist_repeatFirstIterate_le q j).trans_lt (h _)
    -- Repeating `q₀` once more is `Fin.cons` of the first vertex.
    have hcons : (fun j : Fin (n + (k + 1) + 1) ↦ q ⟨j - (k + 1), by omega⟩) =
        Fin.cons (q ⟨(0 : Fin (n + k + 1)) - k, by omega⟩)
          (fun j : Fin (n + k + 1) ↦ q ⟨j - k, by omega⟩) := by
      refine funext fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
      · rw [Fin.cons_zero]
        exact congrArg q (Fin.ext (by simp))
      · rw [Fin.cons_succ]
        exact congrArg q (Fin.ext (by simp))
    calc _ = brokenGeodesicLoop hr (n + k + 1)
          (Fin.cons (q ⟨(0 : Fin (n + k + 1)) - k, by omega⟩)
            (fun j : Fin (n + k + 1) ↦ q ⟨j - k, by omega⟩))
          (fun i ↦ by rw [← hcons]; exact h' i) := by
          -- The tuples agree by `hcons`, and `n + (k + 1)` is `n + k + 1` by definition.
          simp only [hcons]
          rfl
      _ = _ := brokenGeodesicLoop_cons hr (n + k) _ hk _
      _ = _ := ih hk

/-- A closed broken geodesic is `1`-Lipschitz in its time. -/
theorem lipschitzWith_brokenGeodesicLoop (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) :
    LipschitzWith 1 (brokenGeodesicLoop hr n q h).toMoorePath := by
  rw [toMoorePath_brokenGeodesicLoop hr n q h (forall_dist_snoc_lt h)]
  exact lipschitzWith_brokenGeodesic hr _ _ _

/-- **The closed broken geodesic passes through its vertices at the partial sums of the distances:**
it is at `q i` at the time `d(q 0, q 1) + ⋯ + d(q (i - 1), q i)`. -/
theorem brokenGeodesicLoop_apply_partialSum (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) (i : Fin (n + 1)) :
    (brokenGeodesicLoop hr n q h).toMoorePath
      (Fin.partialSum (fun k ↦ nnDist (q k) (q (k + 1))) i.castSucc) = q i := by
  rw [toMoorePath_brokenGeodesicLoop hr n q h (forall_dist_snoc_lt h),
    ← nnDist_snoc_castSucc_succ q,
    brokenGeodesic_apply_partialSum, Fin.snoc_castSucc]

/-- **Between two vertices the closed broken geodesic runs along the geodesic segment joining
them:** at the time `d(q 0, q 1) + ⋯ + d(q (i - 1), q i) + t`, for `t ≤ d(q i, q (i + 1))`, it is
at the point of time `t` of the geodesic segment from `q i` to `q (i + 1)`, where `q (n + 1)` is
`q 0`. -/
theorem brokenGeodesicLoop_apply_partialSum_add (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) (i : Fin (n + 1)) {t : ℝ≥0}
    (ht : t ≤ nnDist (q i) (q (i + 1))) :
    (brokenGeodesicLoop hr n q h).toMoorePath
      (Fin.partialSum (fun k ↦ nnDist (q k) (q (k + 1))) i.castSucc + t) =
      geodesicSegment hr ⟨(q i, q (i + 1)), dist_add_one_lt_of_forall_dist_sub_one_lt h i⟩ t := by
  have hs := brokenGeodesic_apply_partialSum_add hr (n + 1) _ (forall_dist_snoc_lt h) i
    (t := t) (by rwa [Fin.snoc_castSucc, Fin.snoc_self_zero_succ])
  rw [nnDist_snoc_castSucc_succ q] at hs
  rw [toMoorePath_brokenGeodesicLoop hr n q h (forall_dist_snoc_lt h), hs]
  simp only [Fin.snoc_castSucc, Fin.snoc_self_zero_succ]

/-- **The initial parts of the arcs of a closed broken geodesic are radial geodesics.** Let `T` be
the time `d(q 0, q 1) + ⋯ + d(q (i - 1), q i)` at which the closed broken geodesic `γ` through `q`
passes through `q i`, and `d = d(q i, q (i + 1))`. For `a ∈ [0, 1]`, the radial geodesic from
`γ T = q i` to `γ (T + a d)` is at `γ (T + u a d)` at the parameter `u`: it runs along `γ`. -/
theorem geodesicInterpolation_brokenGeodesicLoop_apply (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) (i : Fin (n + 1)) (a u : unitInterval) :
    geodesicInterpolation hr ((brokenGeodesicLoop hr n q h).toMoorePath
        (Fin.partialSum (fun k ↦ nnDist (q k) (q (k + 1))) i.castSucc),
      (brokenGeodesicLoop hr n q h).toMoorePath
        (Fin.partialSum (fun k ↦ nnDist (q k) (q (k + 1))) i.castSucc +
          nnDist (q i) (q (i + 1)) * unitInterval.toNNReal a)) u =
      (brokenGeodesicLoop hr n q h).toMoorePath
        (Fin.partialSum (fun k ↦ nnDist (q k) (q (k + 1))) i.castSucc +
          nnDist (q i) (q (i + 1)) * unitInterval.toNNReal (u * a)) := by
  have hd : dist (q i) (q (i + 1)) < r := dist_add_one_lt_of_forall_dist_sub_one_lt h i
  set p : {p : M × M // dist p.1 p.2 < r} := ⟨(q i, q (i + 1)), hd⟩
  -- On its `i`-th arc the loop is the radial geodesic from `q i` to `q (i + 1)`.
  have key : ∀ b : unitInterval, (brokenGeodesicLoop hr n q h).toMoorePath
      (Fin.partialSum (fun k ↦ nnDist (q k) (q (k + 1))) i.castSucc +
        nnDist (q i) (q (i + 1)) * unitInterval.toNNReal b) = geodesicSegmentUnitPath hr p b :=
    fun b ↦ by
      rw [brokenGeodesicLoop_apply_partialSum_add hr n q h i
        (mul_le_of_le_one_right zero_le (unitInterval.toNNReal_le_one b))]
      exact geodesicSegment_apply_nnDist_mul hr p b
  have h0 := key 0
  rw [unitInterval.toNNReal_zero, mul_zero, add_zero, geodesicSegmentUnitPath_zero] at h0
  rw [h0, key a, key (u * a)]
  -- The point `y` at the parameter `a` is closer to `q i` than `r`.
  have hy : dist (q i) (geodesicSegmentUnitPath hr p a) < r := by
    rw [dist_comm]
    exact (dist_geodesicSegmentUnitPath_le_dist hr p a).trans_lt hd
  -- The logarithm of `y` at `q i` is `a • log_{q i} (q (i + 1))`.
  have hv : (a : ℝ) • riemannianLog I M (q i) (ball 0 r) (q (i + 1)) ∈
      ball (0 : TangentSpace I (q i)) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg a.property.1,
      ← (hr (q i)).dist_eq_norm_riemannianLog_of_mem_ball subset_rfl (by rwa [mem_ball, dist_comm])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg a.property.2) hd
  rw [geodesicInterpolation_of_dist_lt hr _ hy, geodesicSegmentUnitPath_apply]
  simp only [geodesicSegmentUnitPath_apply hr p a, geodesicSegmentUnitPath_apply hr p (u * a)]
  rw [(hr (q i)).riemannianLog_riemannianExp hv, smul_smul, Set.Icc.coe_mul]

/-- The closed broken geodesics through the cyclic tuples in which every point is at distance less
than `r` from the preceding one depend continuously on the tuple. -/
theorem continuous_brokenGeodesicLoop (n : ℕ) :
    Continuous fun q : {q : Fin (n + 1) → M // ∀ i, dist (q i) (q (i - 1)) < r} ↦
      brokenGeodesicLoop hr n q.val q.property := by
  refine MooreFreeLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 ?_
  have hsnoc : Continuous fun q : {q : Fin (n + 1) → M // ∀ i, dist (q i) (q (i - 1)) < r} ↦
      (⟨Fin.snoc q.val (q.val 0), forall_dist_snoc_lt q.property⟩ :
        {q : Fin (n + 2) → M // ∀ i : Fin (n + 1), dist (q i.castSucc) (q i.succ) < r}) :=
    (Continuous.finSnoc (A := fun _ ↦ M) continuous_subtypeVal
      ((continuous_apply 0).comp continuous_subtypeVal)).subtype_mk _
  exact (continuous_brokenGeodesic hr (n + 1)).comp hsnoc

/-- The length of the closed broken geodesic through `q 0, …, q n` is the last partial sum
`d(q 0, q 1) + ⋯ + d(q (n - 1), q n) + d(q n, q 0)` of its cyclic edges. -/
theorem length_brokenGeodesicLoop_eq_partialSum (n : ℕ) (q : Fin (n + 1) → M)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) :
    (brokenGeodesicLoop hr n q h).length =
      Fin.partialSum (fun k ↦ nnDist (q k) (q (k + 1))) (Fin.last (n + 1)) := by
  rw [← MooreFreeLoopSpace.length_toMoorePath,
    toMoorePath_brokenGeodesicLoop hr n q h (forall_dist_snoc_lt h), ← nnDist_snoc_castSucc_succ q,
    length_brokenGeodesic_eq_partialSum]

end Loop

/-! ### Broken geodesics on a distance cut -/

section Cut

include hr

/-- **The broken geodesics through the tuples of a distance cut**, `geoⁿ : 𝓛ⁿM → 𝓛M`: for cut-offs
`δ i < r`, the closed broken geodesic through each cyclic tuple of the distance cut
`{q | dist (q i) (q (i - 1)) ≤ δ i}`, as a continuous map to the free Moore loop space. -/
def cyclicDistanceCutBrokenGeodesic {n : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r) :
    C(cyclicDistanceCut (X := M) δ, MooreFreeLoopSpace M) where
  toFun q := brokenGeodesicLoop hr n q.val fun i ↦ (mem_cyclicDistanceCut.1 q.property i).trans_lt
      (hδ i)
  continuous_toFun := (continuous_brokenGeodesicLoop hr n).comp
    (continuous_subtypeVal.subtype_mk fun q ↦ fun i ↦
      (mem_cyclicDistanceCut.1 q.property i).trans_lt (hδ i))

@[simp]
theorem cyclicDistanceCutBrokenGeodesic_apply {n : ℕ} {δ : Fin (n + 1) → ℝ} (hδ : ∀ i, δ i < r)
    (q : cyclicDistanceCut (X := M) δ) :
    cyclicDistanceCutBrokenGeodesic hr hδ q =
      brokenGeodesicLoop hr n q.val fun i ↦ (mem_cyclicDistanceCut.1 q.property i).trans_lt (hδ i)
          :=
  (rfl)

/-- **`geoⁿ⁺¹ ∘ ιⁿ = geoⁿ`.** The broken geodesics through a tuple of a distance cut and through
the tuple obtained by repeating its first vertex (`TauCeti.cyclicDistanceCutRepeatFirst`) are equal
free Moore loops. -/
theorem cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirst {n : ℕ} {δ : Fin (n + 1) → ℝ}
    {δ' : Fin (n + 2) → ℝ} (hδ : ∀ i, δ i < r) (hδ' : ∀ i, δ' i < r) (h₀ : δ 0 ≤ δ' 0)
    (h₁ : 0 ≤ δ' 1) (h : ∀ i : Fin n, δ i.succ ≤ δ' i.succ.succ)
    (q : cyclicDistanceCut (X := M) δ) :
    cyclicDistanceCutBrokenGeodesic hr hδ' (cyclicDistanceCutRepeatFirst h₀ h₁ h q) =
      cyclicDistanceCutBrokenGeodesic hr hδ q := by
  simp only [cyclicDistanceCutBrokenGeodesic_apply, coe_cyclicDistanceCutRepeatFirst_apply]
  exact brokenGeodesicLoop_cons hr n q.val _ _

/-- **`geoⁿ⁺ᵏ ∘ ιⁿ⁺ᵏ⁻¹ ∘ ⋯ ∘ ιⁿ = geoⁿ`.** The broken geodesics through a tuple of a distance cut
and through the tuple obtained by repeating its first vertex `k` more times
(`TauCeti.cyclicDistanceCutRepeatFirstIterate`) are equal free Moore loops. -/
theorem cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutRepeatFirstIterate {n k : ℕ}
    {δ : Fin (n + 1) → ℝ} {δ' : Fin (n + k + 1) → ℝ} (hδ : ∀ i, δ i < r) (hδ' : ∀ j, δ' j < r)
    (h : ∀ j : Fin (n + k + 1), δ ⟨j - k, by omega⟩ ≤ δ' j) (q : cyclicDistanceCut (X := M) δ) :
    cyclicDistanceCutBrokenGeodesic hr hδ' (cyclicDistanceCutRepeatFirstIterate k h q) =
      cyclicDistanceCutBrokenGeodesic hr hδ q := by
  rw [cyclicDistanceCutBrokenGeodesic_apply, cyclicDistanceCutBrokenGeodesic_apply,
    ← brokenGeodesicLoop_repeatFirstIterate hr n q.val _ k
      fun j ↦ (dist_repeatFirstIterate_le q.val j).trans_lt
        ((mem_cyclicDistanceCut.1 q.property _).trans_lt (hδ _))]
  -- The two tuples agree pointwise.
  congr 1
  exact funext (coe_cyclicDistanceCutRepeatFirstIterate_apply k h q)

/-- The length of the closed broken geodesic through a tuple of a distance cut is at most the sum of
the cut-offs. -/
theorem length_cyclicDistanceCutBrokenGeodesic_le {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδ : ∀ i, δ i < r) (q : cyclicDistanceCut (X := M) δ) :
    ((cyclicDistanceCutBrokenGeodesic hr hδ q).length : ℝ) ≤ ∑ i, δ i := by
  rw [cyclicDistanceCutBrokenGeodesic_apply, length_brokenGeodesicLoop, NNReal.coe_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [coe_nnDist]
    exact mem_cyclicDistanceCut.1 q.property i

end Cut

end TauCeti.Manifold
