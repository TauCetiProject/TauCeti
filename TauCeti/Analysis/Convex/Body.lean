/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension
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
to `K` (`ConvexBody.eventually_mem_of_mem_interior`, by separating the point from a body that
misses it).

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
  rcases eq_or_ne ‖f‖₊ 0 with h0 | h0
  · /- Here `f` collapses distances, and two nonempty sets of points at distance `0` from each
    other are at Hausdorff distance `0`. -/
    have key (K L : ConvexBody V) : ∀ y ∈ f '' (K : Set V), infEDist y (f '' (L : Set V)) ≤ 0 := by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨z, hz⟩ := L.nonempty
      calc infEDist (f x) (f '' (L : Set V))
          ≤ edist (f x) (f z) := infEDist_le_edist_of_mem (Set.mem_image_of_mem f hz)
        _ ≤ ‖f‖₊ * edist x z := f.lipschitzWith x z
        _ = 0 := by rw [h0, ENNReal.coe_zero, zero_mul]
    rw [h0, ENNReal.coe_zero, zero_mul]
    exact hausdorffEDist_le_of_infEDist (key K L) (key L K)
  · exact f.lipschitzWith.hausdorffEDist_image_le h0 K L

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
  filter_upwards [ball_mem_nhds K (half_pos hε)] with L hL
  by_contra hxL
  /- Separate `x` from `L` by a functional `f`, and move from `x` by almost `ε` in a direction
  where `f` grows at least at half its norm; the point reached lies in `K` but is farther than
  `ε / 2` from `L`. -/
  obtain ⟨f, u, hfL, hfx⟩ := geometric_hahn_banach_closed_point L.convex L.isClosed hxL
  rcases (norm_nonneg f).eq_or_lt with hf | hf
  · obtain ⟨y, hy⟩ := L.nonempty
    have h0 := f.opNorm_zero_iff.1 hf.symm
    simp only [h0, zero_apply] at hfL hfx
    exact (hfL y hy).not_gt hfx
  obtain ⟨w, hw, hfw⟩ : ∃ w : V, ‖w‖ < 1 ∧ ‖f‖ / 2 < f w := by
    obtain ⟨w, hw, hfw⟩ := f.exists_lt_apply_of_lt_opNorm (half_lt_self hf)
    rcases le_total 0 (f w) with h | h
    · exact ⟨w, hw, by rwa [Real.norm_of_nonneg h] at hfw⟩
    · exact ⟨-w, by rwa [norm_neg], by rwa [map_neg, ← Real.norm_of_nonpos h]⟩
  have hz : x + ε • w ∈ K := interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε hw
  have hKL : hausdorffDist (K : Set V) L < ε / 2 := by rw [hausdorffDist_coe, dist_comm]; exact hL
  obtain ⟨y, hy, hzy⟩ := exists_dist_lt_of_hausdorffDist_lt hz hKL hausdorffEDist_ne_top
  have hle : f (x + ε • w - y) ≤ ‖f‖ * dist (x + ε • w) y :=
    dist_eq_norm (x + ε • w) y ▸ (le_abs_self _).trans (f.le_opNorm _)
  rw [map_sub, map_add, map_smul, smul_eq_mul] at hle
  nlinarith [hfL y hy, mul_lt_mul_of_pos_left hfw hε, mul_le_mul_of_nonneg_left hzy.le hf.le]

end Hausdorff

end ConvexBody
