/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Analysis.Convex.Hull
import TauCeti.Topology.Algebra.Module.FiniteDimension.CompactNhds
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.HausdorffDistance.IsometricMul

/-!
# Constructions on convex bodies

A continuous linear map `f : V →L[ℝ] W` sends convex, compact, nonempty sets to convex, compact,
nonempty sets, so it pushes a convex body `K` of `V` forward to the convex body `K.map f` of `W`
with carrier `f '' K`. This operation respects Minkowski sums and dilations. It is how a convex body
is carried along a change of coordinates, for instance to transport the successive minima of a
lattice with respect to a body along a linear equivalence. A convex body with nonempty interior is a
compact neighbourhood of any interior point, so it forces the ambient Hausdorff real topological
vector space to be finite-dimensional (`ConvexBody.finiteDimensional_of_mem_interior`).

In a proper real seminormed space `V`, every closed metric ball `Metric.closedBall x r` of
nonnegative radius `r` is likewise convex, compact, and nonempty, giving `ConvexBody.closedBall`.

The closed unit ball `ConvexBody.closedUnitBall E` of a proper real seminormed space contains the
origin in its interior; in a real normed space, its dilates by `t ≥ 0` are the closed balls of
radius `t`. These facts identify successive minima for the closed unit ball with lengths of lattice
vectors.

For the Hausdorff pseudometric on convex bodies, the Minkowski sum with a fixed body is
`1`-Lipschitz (`ConvexBody.lipschitzWith_add_right`, `ConvexBody.lipschitzWith_add_left`), and the
image under a continuous linear map `f` is `‖f‖₊`-Lipschitz (`ConvexBody.lipschitzWith_map`). In a
Hausdorff real seminormed space, a point outside a convex body `K` lies outside every body close to
`K` (`ConvexBody.eventually_notMem_of_notMem`), and an interior point of `K` is an interior point
of every body close to `K` (`ConvexBody.eventually_mem_interior_of_mem_interior`).

## Main definitions

* `ConvexBody.map f K`: the image of the convex body `K` under the continuous linear map `f`.
* `ConvexBody.closedBall x r hr`: `Metric.closedBall x r` (`0 ≤ r`) as a convex body in a proper
  real seminormed space.
* `ConvexBody.closedUnitBall E`: the closed unit ball of a proper real seminormed space.

## References

The Hausdorff-metric results are adapted from the lean-MSSS project
(`https://github.com/bjbraams/lean-MSSS`, file `MSSS/StochasticGeometry/IntegralGeometry.lean`):
`lipschitzWith_add_right_convexBody`, `eventually_notMem_convexBody_of_notMem` and
`eventually_mem_convexBody_of_mem_interior`. The proofs were rewritten in the general setting.
-/

public section

open scoped Pointwise

namespace ConvexBody

section Map

variable {V W X : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace W] [AddCommGroup W] [Module ℝ W] [TopologicalSpace X] [AddCommGroup X]
  [Module ℝ X]

/-- The image of a convex body under a continuous linear map, as a convex body. -/
def map (f : V →L[ℝ] W) (K : ConvexBody V) : ConvexBody W where
  carrier := f '' K
  convex' := K.convex.linear_image f.toLinearMap
  isCompact' := K.isCompact.image f.continuous
  nonempty' := K.nonempty.image f

@[simp, norm_cast]
theorem coe_map (f : V →L[ℝ] W) (K : ConvexBody V) : (K.map f : Set W) = f '' K := (rfl)

@[simp]
theorem mem_map {f : V →L[ℝ] W} {K : ConvexBody V} {y : W} : y ∈ K.map f ↔ ∃ x ∈ K, f x = y := by
  simp only [← SetLike.mem_coe, coe_map, Set.mem_image]

@[simp]
theorem map_id (K : ConvexBody V) : K.map (ContinuousLinearMap.id ℝ V) = K :=
  ConvexBody.ext <| by simp

theorem map_comp (g : W →L[ℝ] X) (f : V →L[ℝ] W) (K : ConvexBody V) :
    K.map (g.comp f) = (K.map f).map g :=
  ConvexBody.ext <| by simp only [coe_map, ContinuousLinearMap.coe_comp, Set.image_comp]

/-- The image of the zero body is the zero body. -/
@[simp]
theorem map_zero (f : V →L[ℝ] W) : (0 : ConvexBody V).map f = 0 :=
  ConvexBody.ext <| by simp only [coe_map, coe_zero, Set.image_zero, _root_.map_zero,
    Set.singleton_zero]

/-- The image of a Minkowski sum is the Minkowski sum of the images. -/
@[simp]
theorem map_add [ContinuousAdd V] [ContinuousAdd W] (f : V →L[ℝ] W) (K L : ConvexBody V) :
    (K + L).map f = K.map f + L.map f :=
  ConvexBody.ext <| by simp only [coe_map, coe_add, Set.image_add]

/-- The image of a dilate is the dilate of the image. -/
@[simp]
theorem map_smul [ContinuousSMul ℝ V] [ContinuousSMul ℝ W] (f : V →L[ℝ] W) (c : ℝ)
    (K : ConvexBody V) : (c • K).map f = c • K.map f :=
  ConvexBody.ext <| by simp only [coe_map, coe_smul, image_smul_set]

end Map

/-- A convex body with an interior point lives in a finite-dimensional space: it contains a
compact neighbourhood of that point, so Riesz's theorem (`IsCompact.finiteDimensional_of_mem_nhds`)
applies. Here `E` is any Hausdorff real topological vector space. -/
theorem finiteDimensional_of_mem_interior {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : ConvexBody E} {x : E} (hK : x ∈ interior (K : Set E)) : FiniteDimensional ℝ E :=
  K.isCompact.finiteDimensional_of_mem_nhds ℝ (mem_interior_iff_mem_nhds.1 hK)

section ClosedBall

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- The closed ball `Metric.closedBall x r` of nonnegative radius in a proper real seminormed
space, packaged as a `ConvexBody`. -/
def closedBall (x : V) (r : ℝ) (hr : 0 ≤ r) : ConvexBody V where
  carrier := Metric.closedBall x r
  convex' := convex_closedBall x r
  isCompact' := isCompact_closedBall x r
  nonempty' := Metric.nonempty_closedBall.2 hr

/-- The carrier of `ConvexBody.closedBall x r hr` is `Metric.closedBall x r`. -/
@[simp, norm_cast]
theorem coe_closedBall (x : V) (r : ℝ) (hr : 0 ≤ r) :
    (closedBall x r hr : Set V) = Metric.closedBall x r :=
  (rfl)

/-- Membership in `ConvexBody.closedBall x r hr` reduces to `dist y x ≤ r`. -/
@[simp]
theorem mem_closedBall {x y : V} {r : ℝ} {hr : 0 ≤ r} :
    y ∈ closedBall x r hr ↔ dist y x ≤ r := by
  rw [← SetLike.mem_coe, coe_closedBall, Metric.mem_closedBall]

/-- For `0 < r`, the center `x` belongs to the interior of `ConvexBody.closedBall x r hr.le`. -/
theorem mem_interior_closedBall_self (x : V) {r : ℝ} (hr : 0 < r) :
    x ∈ interior (closedBall x r hr.le : Set V) := by
  rw [coe_closedBall]
  exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)

end ClosedBall

/-! ### The closed unit ball -/

section ClosedUnitBall

open Metric

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] in
/-- The closed unit ball of a proper real seminormed space, such as a finite-dimensional one, as a
convex body. -/
def closedUnitBall : ConvexBody E :=
  closedBall 0 1 zero_le_one

/-- The closed unit ball is the closed ball of radius `1` about the origin, as convex bodies. This
transfers results about `ConvexBody.closedBall` to `ConvexBody.closedUnitBall`. -/
theorem closedUnitBall_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] : closedUnitBall E = closedBall 0 1 zero_le_one := (rfl)

@[simp, norm_cast]
theorem coe_closedUnitBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] : (closedUnitBall E : Set E) = Metric.closedBall 0 1 := by
  rw [closedUnitBall_def, coe_closedBall]

/-- Membership in `ConvexBody.closedUnitBall E` reduces to `‖x‖ ≤ 1`. -/
@[simp]
theorem mem_closedUnitBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {x : E} : x ∈ closedUnitBall E ↔ ‖x‖ ≤ 1 := by
  rw [← SetLike.mem_coe, coe_closedUnitBall, mem_closedBall_zero_iff]

/-- A convex body whose carrier is the closed unit ball contains the origin in its interior. -/
theorem zero_mem_interior_of_coe_eq_closedBall {E : Type*} [PseudoMetricSpace E] [AddCommGroup E]
    [Module ℝ E] {K : ConvexBody E} (hK : (K : Set E) = Metric.closedBall 0 1) :
    0 ∈ interior (K : Set E) := by
  rw [hK]
  exact mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)

/-- The origin belongs to the interior of `ConvexBody.closedUnitBall E`. This is a `simp↓` lemma so
that it applies before `ConvexBody.coe_closedUnitBall` rewrites the carrier. -/
@[simp↓]
theorem zero_mem_interior_closedUnitBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] : 0 ∈ interior (closedUnitBall E : Set E) :=
  zero_mem_interior_of_coe_eq_closedBall coe_closedUnitBall

/-- In a real normed space, for a convex body `K` that is the closed unit ball and `t ≥ 0`, the
dilate `t • K` is the closed ball of radius `t`. -/
theorem mem_smul_iff_norm_le_of_coe_eq_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ConvexBody E} (hK : (K : Set E) = Metric.closedBall 0 1) {t : ℝ}
    (ht : 0 ≤ t) {x : E} : x ∈ t • (K : Set E) ↔ ‖x‖ ≤ t := by
  rw [hK, smul_unitClosedBall_of_nonneg ht, mem_closedBall_zero_iff]

/-- In a real normed space, for `t ≥ 0`, the dilate `t • closedUnitBall E` is the closed ball of
radius `t`. This is a `simp↓` lemma so that it applies before `ConvexBody.coe_closedUnitBall`
rewrites the carrier. -/
@[simp↓]
theorem mem_smul_closedUnitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {t : ℝ} (ht : 0 ≤ t) {x : E} :
    x ∈ t • (closedUnitBall E : Set E) ↔ ‖x‖ ≤ t :=
  mem_smul_iff_norm_le_of_coe_eq_closedBall coe_closedUnitBall ht

end ClosedUnitBall

/-! ### The Hausdorff pseudometric -/

section Hausdorff

open Filter Metric
open scoped Topology

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Taking the Minkowski sum with a fixed convex body `B` is `1`-Lipschitz for the Hausdorff
pseudometric: `edist (K + B) (L + B) ≤ edist K L`. -/
theorem lipschitzWith_add_right (B : ConvexBody V) :
    LipschitzWith 1 fun K : ConvexBody V ↦ K + B := fun K L ↦ by
  simpa only [ENNReal.coe_one, one_mul, ← hausdorffEDist_coe, coe_add,
    hausdorffEDist_self, add_zero] using
    hausdorffEDist_add_add_le (K : Set V) B L B

/-- Taking the Minkowski sum with a fixed convex body `B` on the left is `1`-Lipschitz for the
Hausdorff pseudometric. -/
theorem lipschitzWith_add_left (B : ConvexBody V) :
    LipschitzWith 1 fun K : ConvexBody V ↦ B + K := by
  simpa only [add_comm B] using lipschitzWith_add_right B

/-- The image under a continuous linear map `f` is `‖f‖₊`-Lipschitz for the Hausdorff
pseudometric: `edist (K.map f) (L.map f) ≤ ‖f‖₊ * edist K L`. -/
theorem lipschitzWith_map {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →L[ℝ] W) : LipschitzWith ‖f‖₊ (map f) := fun K L ↦ by
  rw [← hausdorffEDist_coe, ← hausdorffEDist_coe, coe_map, coe_map]
  exact f.lipschitzWith.hausdorffEDist_image_le_of_nonempty K.nonempty L.nonempty

variable [T2Space V]

/-- A point outside a convex body `K` lies outside every convex body close enough to `K` in the
Hausdorff metric. -/
theorem eventually_notMem_of_notMem {K : ConvexBody V} {x : V} (hx : x ∉ K) :
    ∀ᶠ L in 𝓝 K, x ∉ L := by
  have hpos := (K.isClosed.notMem_iff_infDist_pos K.nonempty).1 hx
  filter_upwards [ball_mem_nhds K hpos] with L hL hxL
  rw [mem_ball, ← hausdorffDist_coe] at hL
  exact (infDist_le_hausdorffDist_of_mem hxL hausdorffEDist_ne_top).not_gt hL

/-- An interior point of a convex body `K` is an interior point of every convex body close enough to
`K` in the Hausdorff metric. -/
theorem eventually_mem_interior_of_mem_interior {K : ConvexBody V} {x : V}
    (hx : x ∈ interior (K : Set V)) : ∀ᶠ L : ConvexBody V in 𝓝 K, x ∈ interior (L : Set V) := by
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  filter_upwards [ball_mem_nhds K (half_pos hε)] with L hL
  have hKL : hausdorffDist (K : Set V) L < ε / 2 := by
    rw [hausdorffDist_coe]
    exact Metric.mem_ball'.mp hL
  have h : Metric.closedBall x (ε / 2) ⊆ closure (convexHull ℝ (L : Set V)) :=
    TauCeti.closedBall_subset_closure_convexHull_of_forall_exists_dist_le (half_pos hε).le
      (by rwa [add_halves, K.convex.convexHull_eq]) fun a ha ↦ by
        obtain ⟨b, hb, hab⟩ := exists_dist_lt_of_hausdorffDist_lt ha hKL hausdorffEDist_ne_top
        exact ⟨b, hb, (dist_comm b a).trans_le hab.le⟩
  rw [L.convex.convexHull_eq, L.isClosed.closure_eq] at h
  exact mem_interior_iff_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds x (half_pos hε)) h)

end Hausdorff

end ConvexBody
