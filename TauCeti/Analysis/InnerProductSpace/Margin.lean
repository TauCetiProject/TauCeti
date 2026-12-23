/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

-- Proof-only: compactness of the convex hull of a finite set, the convexity of a closed
-- half-space, the variational inequality of a nearest point of a convex set, and the normalized
-- vector in the unit ball, and the norm of `(‖c‖ ^ 2)⁻¹ • c`.
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# The maximum margin is the distance to the convex hull

Let `a : ι → E` be a nonempty finite family in a real inner product space. The margin of a
direction `w` on `a` is the least inner product `⟪w, a i⟫` (`TauCeti.margin`). This file proves
that the largest margin of a direction in the closed unit ball is the distance
`Metric.infDist 0 (convexHull ℝ (Set.range a))` from the origin to the convex hull of the family,
and that, when this distance is positive, a nearest point `c` of the hull gives the only
maximizing direction `‖c‖⁻¹ • c` (`TauCeti.isGreatest_margin`).

The upper bound holds because the half-space `{z | margin a w ≤ ⟪w, z⟫}` is convex and contains
the family, hence the hull, and `⟪w, c⟫ ≤ ‖c‖` for `‖w‖ ≤ 1`. The lower bound comes from the
variational inequality of a nearest point `c` of the hull, which gives `‖c‖ ^ 2 ≤ ⟪c, a i⟫` for
every `i`. A nearest point exists because the hull of a finite set is compact.

Dividing by the maximum margin gives the norm-minimization form of the same problem: when the
distance `d` is positive, the least norm of a direction of margin at least `1` is `d⁻¹`, and the
only direction of margin at least `1` and least norm is `(‖c‖ ^ 2)⁻¹ • c`
(`TauCeti.isMinOn_norm_setOf_one_le_margin_iff`, `TauCeti.margin_inv_norm_sq_smul_eq_one`).
Applied to the family `i ↦ y i • x i` of a labelled sample, this is the homogeneous hard-margin
problem of a support vector machine, minimizing `‖w‖` subject to `1 ≤ y i * ⟪w, x i⟫`
(Shalev-Shwartz and Ben-David, *Understanding Machine Learning*, (15.3)).

The closed unit ball cannot be replaced by the unit sphere: for the family `(1, -1)` in `ℝ` the
origin lies in the hull, the largest margin is `0`, attained only at `w = 0`, and every unit
direction has margin `-1`.

## Main definitions

* `TauCeti.margin a w`: the least inner product `⟪w, a i⟫` over a nonempty finite family `a`.

## Main results

* `TauCeti.le_margin_iff`, `TauCeti.lt_margin_iff`, `TauCeti.margin_le_iff`,
  `TauCeti.margin_lt_iff`, `TauCeti.margin_le_inner`, `TauCeti.exists_margin_eq_inner`: the
  margin is the least of the inner products `⟪w, a i⟫`.
* `TauCeti.margin_zero`, `TauCeti.margin_smul_of_nonneg`: the margin of the zero direction is `0`,
  and the margin is positively homogeneous in the direction.
* `TauCeti.margin_le_inner_of_mem_convexHull`: the margin is at most `⟪w, c⟫` for every point `c`
  of the convex hull of the family.
* `TauCeti.margin_le_infDist`: a direction in the closed unit ball has margin at most the
  distance from the origin to the convex hull.
* `TauCeti.exists_mem_convexHull_norm_eq_infDist`: the convex hull has a nearest point to the
  origin.
* `TauCeti.margin_inv_norm_smul_eq`: a nearest point `c` of the hull to the origin gives the
  direction `‖c‖⁻¹ • c` of margin `‖c‖`.
* `TauCeti.eq_inv_norm_smul_of_margin_eq`: if `c` lies in the hull and `0 < ‖c‖`, the only
  direction in the closed unit ball with margin `‖c‖` is `‖c‖⁻¹ • c`.
* `TauCeti.isGreatest_margin`: the maximum margin over the closed unit ball is the distance from
  the origin to the convex hull, and for a positive distance the maximizing direction is unique.
* `TauCeti.one_le_norm_mul_norm_of_one_le_margin`,
  `TauCeti.one_le_infDist_mul_norm_of_one_le_margin`: a direction of margin at least `1` has norm
  at least `‖c‖⁻¹` for each point `c` of the hull, hence at least `d⁻¹`, where `d` is the distance
  from the origin to the hull.
* `TauCeti.eq_inv_norm_sq_smul_of_one_le_margin`: for a point `c` of the hull, the only direction
  of margin at least `1` and norm at most `‖c‖⁻¹` is `(‖c‖ ^ 2)⁻¹ • c`.
* `TauCeti.isMinOn_norm_setOf_one_le_margin_iff`: for a point `c` of the hull such that
  `(‖c‖ ^ 2)⁻¹ • c` has margin at least `1`, the shortest direction of margin at least `1` is
  exactly `(‖c‖ ^ 2)⁻¹ • c`; by `TauCeti.margin_inv_norm_sq_smul_eq_one`, this applies to a
  nearest point at a positive distance.
* `TauCeti.existsUnique_isMinOn_norm_setOf_one_le_margin`: when the distance is positive, there
  is exactly one shortest direction of margin at least `1`.
* `TauCeti.infDist_pos_of_one_le_margin`: if some direction has margin at least `1`, then
  `0 < d`.
* `TauCeti.isLeast_norm_image_setOf_one_le_margin`, `TauCeti.exists_one_le_margin_iff`: the least
  norm of a direction of margin at least `1` is `d⁻¹`, and such a direction exists exactly when
  `0 < d`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.3), p. 205.
-/

public section

open Finset Metric Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [Nonempty ι]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The margin of the direction `w` on a nonempty finite family `a`: the least inner product
`⟪w, a i⟫`. -/
noncomputable def margin (a : ι → E) (w : E) : ℝ :=
  univ.inf' univ_nonempty fun i => ⟪w, a i⟫

/-- The margin of `w` on `a` is the infimum over `Finset.univ` of the inner products
`⟪w, a i⟫`. -/
theorem margin_def (a : ι → E) (w : E) :
    margin a w = univ.inf' univ_nonempty fun i => ⟪w, a i⟫ :=
  (rfl)

/-- A real number is at most the margin of `w` on `a` if and only if it is at most each inner
product `⟪w, a i⟫`. -/
@[simp]
theorem le_margin_iff {a : ι → E} {w : E} {r : ℝ} : r ≤ margin a w ↔ ∀ i, r ≤ ⟪w, a i⟫ := by
  simp [margin_def]

/-- A real number is less than the margin of `w` on `a` if and only if it is less than each inner
product `⟪w, a i⟫`. -/
@[simp]
theorem lt_margin_iff {a : ι → E} {w : E} {r : ℝ} : r < margin a w ↔ ∀ i, r < ⟪w, a i⟫ := by
  simp [margin_def]

/-- The margin of `w` on `a` is at most a real number `r` if and only if some inner product
`⟪w, a i⟫` is at most `r`. -/
@[simp]
theorem margin_le_iff {a : ι → E} {w : E} {r : ℝ} : margin a w ≤ r ↔ ∃ i, ⟪w, a i⟫ ≤ r := by
  simp [margin_def]

/-- The margin of `w` on `a` is less than a real number `r` if and only if some inner product
`⟪w, a i⟫` is less than `r`. -/
@[simp]
theorem margin_lt_iff {a : ι → E} {w : E} {r : ℝ} : margin a w < r ↔ ∃ i, ⟪w, a i⟫ < r := by
  simp [margin_def]

/-- The margin of `w` on `a` is at most each inner product `⟪w, a i⟫`. -/
theorem margin_le_inner (a : ι → E) (w : E) (i : ι) : margin a w ≤ ⟪w, a i⟫ :=
  le_margin_iff.1 le_rfl i

/-- The margin of `w` on `a` is attained: it is the inner product `⟪w, a i⟫` for some `i`. -/
theorem exists_margin_eq_inner (a : ι → E) (w : E) : ∃ i, margin a w = ⟪w, a i⟫ :=
  let ⟨i, _, h⟩ := exists_mem_eq_inf' univ_nonempty fun i => ⟪w, a i⟫
  ⟨i, h⟩

/-- The zero direction has margin `0` on every family. -/
@[simp]
theorem margin_zero (a : ι → E) : margin a 0 = 0 := by
  simp [margin_def]

/-- Scaling the direction by a nonnegative real number scales the margin by that number. -/
theorem margin_smul_of_nonneg (a : ι → E) (w : E) {c : ℝ} (hc : 0 ≤ c) :
    margin a (c • w) = c * margin a w := by
  simp only [margin_def, real_inner_smul_left]
  exact (apply_inf'_eq_inf'_comp univ_nonempty (fun x => c * x) fun _ _ =>
    (monotone_mul_left_of_nonneg hc).map_min).symm

/-- The margin of `w` on `a` is at most `⟪w, c⟫` for every point `c` of the convex hull of the
family. -/
theorem margin_le_inner_of_mem_convexHull (a : ι → E) (w : E) {c : E}
    (hc : c ∈ convexHull ℝ (range a)) : margin a w ≤ ⟪w, c⟫ := by
  refine convexHull_min (t := {z | margin a w ≤ ⟪w, z⟫})
    (range_subset_iff.2 (margin_le_inner a w)) ?_ hc
  simpa only [real_inner_comm w] using convex_setOf_le_inner w (margin a w)

/-- A direction in the closed unit ball has margin at most the norm of each point of the convex
hull of the family. -/
theorem margin_le_norm_of_mem_convexHull (a : ι → E) {w : E} (hw : ‖w‖ ≤ 1) {c : E}
    (hc : c ∈ convexHull ℝ (range a)) : margin a w ≤ ‖c‖ :=
  (margin_le_inner_of_mem_convexHull a w hc).trans <|
    (real_inner_le_norm w c).trans (mul_le_of_le_one_left (norm_nonneg c) hw)

/-- A direction in the closed unit ball has margin at most the distance from the origin to the
convex hull of the family. -/
theorem margin_le_infDist (a : ι → E) {w : E} (hw : ‖w‖ ≤ 1) :
    margin a w ≤ infDist 0 (convexHull ℝ (range a)) :=
  (le_infDist (range_nonempty a).convexHull).2 fun c hc => by
    simpa only [dist_zero_left] using margin_le_norm_of_mem_convexHull a hw hc

/-- The convex hull of a nonempty finite family has a point `c` nearest to the origin:
`‖c‖ = infDist 0 (convexHull ℝ (range a))`. -/
theorem exists_mem_convexHull_norm_eq_infDist {κ : Type*} [Finite κ] [Nonempty κ] (a : κ → E) :
    ∃ c ∈ convexHull ℝ (range a), ‖c‖ = infDist 0 (convexHull ℝ (range a)) := by
  obtain ⟨c, hc, hdist⟩ :=
    ((finite_range a).isCompact_convexHull (𝕜 := ℝ)).exists_infDist_eq_dist
      (range_nonempty a).convexHull 0
  exact ⟨c, hc, by rw [hdist, dist_zero_left]⟩

/-- A direction of margin at least `1` has norm at least `‖c‖⁻¹` for every point `c` of the convex
hull of the family, in the form `1 ≤ ‖c‖ * ‖w‖`. -/
theorem one_le_norm_mul_norm_of_one_le_margin {a : ι → E} {w : E} (hw : 1 ≤ margin a w) {c : E}
    (hc : c ∈ convexHull ℝ (range a)) : 1 ≤ ‖c‖ * ‖w‖ :=
  hw.trans <| (margin_le_inner_of_mem_convexHull a w hc).trans <|
    (real_inner_le_norm w c).trans_eq (mul_comm _ _)

/-- A direction of margin at least `1` satisfies `1 ≤ d * ‖w‖`, where `d` is the distance from the
origin to the convex hull of the family. So `d` is positive and `d⁻¹ ≤ ‖w‖`. -/
theorem one_le_infDist_mul_norm_of_one_le_margin {a : ι → E} {w : E} (hw : 1 ≤ margin a w) :
    1 ≤ infDist 0 (convexHull ℝ (range a)) * ‖w‖ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hw0 : 0 < ‖w‖ := by
    have := one_le_norm_mul_norm_of_one_le_margin hw
      (subset_convexHull ℝ (range a) (mem_range_self i))
    exact pos_of_mul_pos_right (one_pos.trans_le this) (norm_nonneg _)
  rw [← div_le_iff₀ hw0]
  refine (le_infDist (range_nonempty a).convexHull).2 fun c hc => ?_
  rw [dist_zero_left, div_le_iff₀ hw0]
  exact one_le_norm_mul_norm_of_one_le_margin hw hc

/-- If some direction has margin at least `1`, the convex hull of the family lies at a positive
distance from the origin. -/
theorem infDist_pos_of_one_le_margin {a : ι → E} {w : E} (hw : 1 ≤ margin a w) :
    0 < infDist 0 (convexHull ℝ (range a)) :=
  pos_of_mul_pos_left (one_pos.trans_le (one_le_infDist_mul_norm_of_one_le_margin hw))
    (norm_nonneg w)

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nearest point `c` of the convex hull of the family to the origin gives the direction
`‖c‖⁻¹ • c` of margin `‖c‖`. -/
theorem margin_inv_norm_smul_eq (a : ι → E) {c : E} (hc : c ∈ convexHull ℝ (range a))
    (hnorm : ‖c‖ = infDist 0 (convexHull ℝ (range a))) : margin a (‖c‖⁻¹ • c) = ‖c‖ := by
  refine le_antisymm (margin_le_norm_of_mem_convexHull a ?_ hc) (le_margin_iff.2 fun i => ?_)
  · exact mem_closedBall_zero_iff.1 (inv_norm_smul_mem_unitClosedBall c)
  · have hvar := inner_sub_sub_nonpos_of_norm_sub_eq_infDist (convex_convexHull ℝ (range a)) hc
      (by rwa [zero_sub, norm_neg]) (a i) (subset_convexHull ℝ (range a) (mem_range_self i))
    have hle : ‖c‖ ^ 2 ≤ ⟪c, a i⟫ := by
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hvar
      linarith
    rw [real_inner_smul_left]
    calc ‖c‖ = ‖c‖⁻¹ * ‖c‖ ^ 2 := by rw [sq, ← mul_assoc, inv_mul_mul_self]
      _ ≤ ‖c‖⁻¹ * ⟪c, a i⟫ := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (norm_nonneg c))

/-- **Uniqueness of the maximizing direction.** If `c` is a point of the convex hull of the
family with `0 < ‖c‖`, then a direction in the closed unit ball with margin `‖c‖` is `‖c‖⁻¹ • c`.
-/
theorem eq_inv_norm_smul_of_margin_eq (a : ι → E) {c : E} (hc : c ∈ convexHull ℝ (range a))
    (hpos : 0 < ‖c‖) {w : E} (hw : ‖w‖ ≤ 1) (hmargin : margin a w = ‖c‖) : w = ‖c‖⁻¹ • c := by
  have h₁ : ‖c‖ ≤ ⟪w, c⟫ := hmargin ▸ margin_le_inner_of_mem_convexHull a w hc
  have h₂ := real_inner_le_norm w c
  have hw₁ : ‖w‖ = 1 := le_antisymm hw (le_of_mul_le_mul_right (by linarith) hpos)
  have hsmul : ‖c‖ • w = c := by
    rw [inner_eq_norm_mul_iff_real.1 (by rw [hw₁] at h₂ ⊢; linarith), hw₁, one_smul]
  exact (eq_inv_smul_iff₀ hpos.ne').2 hsmul

/-- **The maximum margin is the distance to the convex hull.** Over the closed unit ball, the
largest margin on a nonempty finite family is the distance from the origin to the convex hull of
the family. When this distance is positive, every point `c` of the hull at that distance gives
the only maximizing direction `‖c‖⁻¹ • c`. -/
theorem isGreatest_margin (a : ι → E) :
    IsGreatest (margin a '' closedBall 0 1) (infDist 0 (convexHull ℝ (range a))) ∧
      ∀ c ∈ convexHull ℝ (range a), ‖c‖ = infDist 0 (convexHull ℝ (range a)) →
        0 < ‖c‖ → ∀ w ∈ closedBall (0 : E) 1, margin a w = ‖c‖ → w = ‖c‖⁻¹ • c := by
  refine ⟨⟨?_, ?_⟩, fun c hc _ hpos w hw hmargin =>
    eq_inv_norm_smul_of_margin_eq a hc hpos (mem_closedBall_zero_iff.1 hw) hmargin⟩
  · obtain ⟨c, hc, hnorm⟩ := exists_mem_convexHull_norm_eq_infDist a
    exact ⟨‖c‖⁻¹ • c, inv_norm_smul_mem_unitClosedBall c,
      by rw [margin_inv_norm_smul_eq a hc hnorm, hnorm]⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact margin_le_infDist a (mem_closedBall_zero_iff.1 hw)

/-! ### The shortest direction of margin `1`

Dividing a maximizing direction by the maximum margin turns the maximum-margin problem into the
problem of a direction of least norm among those of margin at least `1`. -/

/-- A nearest point `c` of the convex hull to the origin, at a positive distance, gives the
direction `(‖c‖ ^ 2)⁻¹ • c` of margin `1`. -/
theorem margin_inv_norm_sq_smul_eq_one (a : ι → E) {c : E} (hc : c ∈ convexHull ℝ (range a))
    (hnorm : ‖c‖ = infDist 0 (convexHull ℝ (range a))) (hpos : 0 < ‖c‖) :
    margin a ((‖c‖ ^ 2)⁻¹ • c) = 1 := by
  rw [sq, mul_inv, ← smul_smul, margin_smul_of_nonneg a _ (inv_nonneg.2 (norm_nonneg c)),
    margin_inv_norm_smul_eq a hc hnorm, inv_mul_cancel₀ hpos.ne']

/-- **Uniqueness of the shortest direction of margin `1`.** If `c` is a point of the convex hull
of the family, the only direction of margin at least `1` and norm at most `‖c‖⁻¹` is
`(‖c‖ ^ 2)⁻¹ • c`. -/
theorem eq_inv_norm_sq_smul_of_one_le_margin (a : ι → E) {c : E}
    (hc : c ∈ convexHull ℝ (range a)) {w : E} (hw : 1 ≤ margin a w)
    (hnorm : ‖w‖ ≤ ‖c‖⁻¹) : w = (‖c‖ ^ 2)⁻¹ • c := by
  -- A direction of margin at least `1` forces `0 < ‖c‖`.
  have hpos : 0 < ‖c‖ :=
    pos_of_mul_pos_left (one_pos.trans_le (one_le_norm_mul_norm_of_one_le_margin hw hc))
      (norm_nonneg w)
  have hv : ‖‖c‖ • w‖ ≤ 1 := by
    rw [norm_smul, norm_norm, ← mul_inv_cancel₀ hpos.ne']
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg c)
  have hm : margin a (‖c‖ • w) = ‖c‖ := by
    refine le_antisymm (margin_le_norm_of_mem_convexHull a hv hc) ?_
    rw [margin_smul_of_nonneg a w (norm_nonneg c)]
    exact le_mul_of_one_le_right (norm_nonneg c) hw
  calc w = ‖c‖⁻¹ • (‖c‖ • w) := (inv_smul_smul₀ hpos.ne' w).symm
    _ = (‖c‖ ^ 2)⁻¹ • c := by
      rw [eq_inv_norm_smul_of_margin_eq a hc hpos hv hm, smul_smul, sq, mul_inv]

/-- **The shortest direction of margin `1`.** Let `c` be a point of the convex hull of the family
such that `(‖c‖ ^ 2)⁻¹ • c` has margin at least `1`, for instance a nearest point to the origin at
a positive distance (`TauCeti.margin_inv_norm_sq_smul_eq_one`). A direction has margin at least
`1` and least norm among the directions of margin at least `1` exactly when it is
`(‖c‖ ^ 2)⁻¹ • c`. -/
theorem isMinOn_norm_setOf_one_le_margin_iff (a : ι → E) {c : E}
    (hc : c ∈ convexHull ℝ (range a)) (hc₁ : 1 ≤ margin a ((‖c‖ ^ 2)⁻¹ • c)) {w : E} :
    (1 ≤ margin a w ∧ IsMinOn (‖·‖) {v | 1 ≤ margin a v} w) ↔ w = (‖c‖ ^ 2)⁻¹ • c := by
  have hpos : 0 < ‖c‖ :=
    pos_of_mul_pos_left (one_pos.trans_le (one_le_norm_mul_norm_of_one_le_margin hc₁ hc))
      (norm_nonneg _)
  refine ⟨fun ⟨hw, hmin⟩ => eq_inv_norm_sq_smul_of_one_le_margin a hc hw ?_, ?_⟩
  · rw [← norm_inv_norm_sq_smul c]
    exact isMinOn_iff.1 hmin _ hc₁
  · rintro rfl
    refine ⟨hc₁, isMinOn_iff.2 fun v hv => ?_⟩
    rw [norm_inv_norm_sq_smul, inv_le_iff_one_le_mul₀' hpos]
    exact one_le_norm_mul_norm_of_one_le_margin hv hc

/-- **The least norm of a direction of margin `1`.** When the convex hull of the family lies at a
positive distance `d` from the origin, the norms of the directions of margin at least `1` have
least element `d⁻¹`. -/
theorem isLeast_norm_image_setOf_one_le_margin (a : ι → E)
    (hpos : 0 < infDist 0 (convexHull ℝ (range a))) :
    IsLeast ((‖·‖) '' {w | 1 ≤ margin a w}) (infDist 0 (convexHull ℝ (range a)))⁻¹ := by
  obtain ⟨c, hc, hnorm⟩ := exists_mem_convexHull_norm_eq_infDist a
  refine ⟨⟨(‖c‖ ^ 2)⁻¹ • c, (margin_inv_norm_sq_smul_eq_one a hc hnorm (hnorm ▸ hpos)).ge, ?_⟩, ?_⟩
  · rw [← hnorm]
    exact norm_inv_norm_sq_smul c
  · rintro _ ⟨w, hw, rfl⟩
    rw [inv_le_iff_one_le_mul₀' hpos]
    exact one_le_infDist_mul_norm_of_one_le_margin hw

/-- Some direction has margin at least `1` exactly when the convex hull of the family lies at a
positive distance from the origin. -/
theorem exists_one_le_margin_iff (a : ι → E) :
    (∃ w, 1 ≤ margin a w) ↔ 0 < infDist 0 (convexHull ℝ (range a)) :=
  ⟨fun ⟨_, hw⟩ => infDist_pos_of_one_le_margin hw, fun hpos =>
    let ⟨⟨w, hw, _⟩, _⟩ := isLeast_norm_image_setOf_one_le_margin a hpos
    ⟨w, hw⟩⟩

/-- When the convex hull of the family lies at a positive distance from the origin, exactly one
direction has margin at least `1` and least norm among the directions of margin at least `1`. -/
theorem existsUnique_isMinOn_norm_setOf_one_le_margin (a : ι → E)
    (hpos : 0 < infDist 0 (convexHull ℝ (range a))) :
    ∃! w, 1 ≤ margin a w ∧ IsMinOn (‖·‖) {v | 1 ≤ margin a v} w := by
  obtain ⟨c, hc, hnorm⟩ := exists_mem_convexHull_norm_eq_infDist a
  have hiff := fun w => isMinOn_norm_setOf_one_le_margin_iff a hc
    (margin_inv_norm_sq_smul_eq_one a hc hnorm (hnorm ▸ hpos)).ge (w := w)
  exact ⟨(‖c‖ ^ 2)⁻¹ • c, (hiff _).2 rfl, fun w hw => (hiff w).1 hw⟩

end Normed

end TauCeti
