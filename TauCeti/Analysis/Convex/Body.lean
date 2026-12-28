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

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Distance
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Constructions on convex bodies

A continuous linear map `f : V →L[ℝ] W` sends convex, compact, nonempty sets to convex, compact,
nonempty sets, so it pushes a convex body `K` of `V` forward to the convex body `K.map f` of `W`
with carrier `f '' K`. This is how a convex body is carried along a change of coordinates, for
instance to transport the successive minima of a lattice with respect to a body along a linear
equivalence. A convex body with `0` in its interior is a compact neighbourhood of `0`, so it forces
the ambient normed space to be finite-dimensional
(`ConvexBody.finiteDimensional_of_zero_mem_interior`).

In a proper real seminormed space `V`, every closed metric ball `Metric.closedBall x r` of
nonnegative radius `r` is likewise convex, compact, and nonempty, giving `ConvexBody.closedBall`.

The closed unit ball `ConvexBody.closedUnitBall E` has dilates given by closed balls of radius
`t ≥ 0` and contains the origin in its interior. These facts identify successive minima for the
closed unit ball with lengths of lattice vectors.

For the Hausdorff metric on convex bodies, the Minkowski sum with a fixed body is `1`-Lipschitz
(`ConvexBody.lipschitzWith_add_right`, `ConvexBody.lipschitzWith_add_left`), and the image under
a continuous linear map `f` is `‖f‖₊`-Lipschitz (`ConvexBody.lipschitzWith_map`). In a real normed
space, a point outside a convex body `K` lies outside every body close to `K`
(`ConvexBody.eventually_notMem_of_notMem`), and an interior point of `K` lies in every body close
to `K` (`ConvexBody.eventually_mem_of_mem_interior`), since a ball about it lies in a small
neighbourhood of each such body (`Convex.mem_closure_of_ball_subset_cthickening`).

## Main definitions

* `ConvexBody.map f K`: the image of the convex body `K` under the continuous linear map `f`.
* `ConvexBody.closedBall x r hr`: `Metric.closedBall x r` (`0 ≤ r`) as a convex body in a proper
  real seminormed space.
* `ConvexBody.closedUnitBall E`: the closed unit ball of a proper real normed space.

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
theorem mem_map {f : V →L[ℝ] W} {K : ConvexBody V} {y : W} : y ∈ K.map f ↔ ∃ x ∈ K, f x = y :=
  Iff.rfl

@[simp]
theorem map_id (K : ConvexBody V) : K.map (ContinuousLinearMap.id ℝ V) = K :=
  ConvexBody.ext (Set.image_id _)

theorem map_comp (g : W →L[ℝ] X) (f : V →L[ℝ] W) (K : ConvexBody V) :
    K.map (g.comp f) = (K.map f).map g :=
  ConvexBody.ext (Set.image_comp g f _)

end Map

/-- A convex body with `0` in its interior lives in a finite-dimensional space: it contains a
compact neighbourhood of `0`, so `E` is locally compact (Riesz's theorem). -/
theorem finiteDimensional_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E)) : FiniteDimensional ℝ E :=
  haveI := K.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (mem_interior_iff_mem_nhds.1 hK)
  .of_locallyCompactSpace ℝ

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
    y ∈ closedBall x r hr ↔ dist y x ≤ r :=
  Metric.mem_closedBall

/-- For `0 < r`, the center `x` belongs to the interior of `ConvexBody.closedBall x r hr.le`. -/
theorem mem_interior_closedBall_self (x : V) {r : ℝ} (hr : 0 < r) :
    x ∈ interior (closedBall x r hr.le : Set V) :=
  Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)

end ClosedBall

/-! ### The closed unit ball -/

section ClosedUnitBall

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The closed unit ball of a proper real normed space, such as a finite-dimensional one, as a
convex body. -/
def closedUnitBall [ProperSpace E] : ConvexBody E :=
  closedBall 0 1 zero_le_one

@[simp, norm_cast]
theorem coe_closedUnitBall [ProperSpace E] :
    (closedUnitBall E : Set E) = Metric.closedBall 0 1 := (rfl)

variable {K : ConvexBody E}

/-- For a convex body `K` that is the closed unit ball and `t ≥ 0`, the dilate `t • K` is the
closed ball of radius `t`. -/
theorem mem_smul_iff_norm_le_of_coe_eq_closedBall (hK : (K : Set E) = Metric.closedBall 0 1) {t : ℝ}
    (ht : 0 ≤ t) {x : E} : x ∈ t • (K : Set E) ↔ ‖x‖ ≤ t := by
  rw [hK, smul_closedBall t 0 zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_nonneg ht,
    mul_one, mem_closedBall_zero_iff]

/-- A convex body that is the closed unit ball contains the origin in its interior. -/
theorem zero_mem_interior_of_coe_eq_closedBall (hK : (K : Set E) = Metric.closedBall 0 1) :
    0 ∈ interior (K : Set E) := by
  rw [hK]
  exact mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)

end ClosedUnitBall

/-! ### The Hausdorff metric -/

section Hausdorff

open Filter Metric
open scoped Topology

variable {V : Type*}

/-- Taking the Minkowski sum with a fixed convex body `B` is `1`-Lipschitz for the Hausdorff
metric: `edist (K + B) (L + B) ≤ edist K L`. -/
theorem lipschitzWith_add_right [SeminormedAddCommGroup V] [NormedSpace ℝ V] (B : ConvexBody V) :
    LipschitzWith 1 fun K : ConvexBody V ↦ K + B := by
  /- A point `x + b` of `K + B` is as close to the translate `L + b ⊆ L + B` as `x` is to `L`. -/
  have key {K L : ConvexBody V} {z : V} (hz : z ∈ (K : Set V) + B) :
      infEDist z ((L : Set V) + B) ≤ edist K L := by
    obtain ⟨x, hx, b, hb, rfl⟩ := hz
    calc infEDist (x + b) ((L : Set V) + B)
        ≤ infEDist (x + b) ((· + b) '' (L : Set V)) :=
          infEDist_anti (Set.image_subset_iff.2 fun y hy ↦ Set.add_mem_add hy hb)
      _ = infEDist x L := infEDist_image (isometry_add_right b)
      _ ≤ edist K L := hausdorffEDist_coe K L ▸ infEDist_le_hausdorffEDist_of_mem hx
  refine fun K L ↦ ?_
  rw [ENNReal.coe_one, one_mul, ← hausdorffEDist_coe, coe_add, coe_add]
  exact hausdorffEDist_le_of_infEDist (fun z hz ↦ key hz)
    (fun z hz ↦ edist_comm K L ▸ key hz)

/-- Taking the Minkowski sum with a fixed convex body `B` on the left is `1`-Lipschitz for the
Hausdorff metric. -/
theorem lipschitzWith_add_left [SeminormedAddCommGroup V] [NormedSpace ℝ V] (B : ConvexBody V) :
    LipschitzWith 1 fun K : ConvexBody V ↦ B + K := by
  simpa only [add_comm B] using lipschitzWith_add_right B

/-- The image under a continuous linear map `f` is `‖f‖₊`-Lipschitz for the Hausdorff metric:
`edist (K.map f) (L.map f) ≤ ‖f‖₊ * edist K L`. -/
theorem lipschitzWith_map {W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (f : V →L[ℝ] W) :
    LipschitzWith ‖f‖₊ (map f) := by
  intro K L
  rw [← hausdorffEDist_coe, ← hausdorffEDist_coe, coe_map, coe_map]
  exact f.lipschitzWith.hausdorffEDist_image_le_of_nonempty K.nonempty L.nonempty

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point outside a convex body `K` lies outside every convex body close enough to `K` in the
Hausdorff metric. -/
theorem eventually_notMem_of_notMem {K : ConvexBody V} {x : V} (hx : x ∉ K) :
    ∀ᶠ L in 𝓝 K, x ∉ L := by
  have hpos := (K.isClosed.notMem_iff_infDist_pos K.nonempty).1 hx
  filter_upwards [ball_mem_nhds K hpos] with L hL hxL
  rw [mem_ball, ← hausdorffDist_coe] at hL
  exact (infDist_le_hausdorffDist_of_mem hxL hausdorffEDist_ne_top).not_gt hL

/-- An interior point of a convex body `K` lies in every convex body close enough to `K` in the
Hausdorff metric. -/
theorem eventually_mem_of_mem_interior {K : ConvexBody V} {x : V}
    (hx : x ∈ interior (K : Set V)) : ∀ᶠ L in 𝓝 K, x ∈ L := by
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 isOpen_interior x hx
  filter_upwards [ball_mem_nhds K hε] with L hL
  rw [mem_ball', ← hausdorffDist_coe] at hL
  refine L.isClosed.closure_subset
    (L.convex.mem_closure_of_ball_subset_cthickening hε fun z hz ↦ ?_)
  exact thickening_subset_cthickening _ _ <| (mem_thickening_iff_infDist_lt L.nonempty).2 <|
    (infDist_le_hausdorffDist_of_mem (interior_subset (hball hz)) hausdorffEDist_ne_top).trans_lt hL

end Hausdorff

end ConvexBody
