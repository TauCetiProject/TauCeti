/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import TauCeti.Analysis.Complex.Sector.Germ
public import TauCeti.Dynamics.Billiard.PolygonalTable
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.Convex.Between
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.JordanPolygon
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ray
import TauCeti.Dynamics.Billiard.PolygonalTable.HalfDisc

/-!
# Interior angles of a polygonal billiard table

Near a point `v` of its frontier, a polygonal table `P` is a circular sector with vertex `v`, of
some opening `α ∈ (0, 2π)`. The number `α` is the *interior angle* of the table at `v`
(`TauCeti.PolygonalTable.interiorAngle`); it is measured inside `P`, so at a vertex of a hole it
is the angle outside the polygon bounding the hole. At a point of the relative interior of a side
the angle is `π`. At the start of a side `s` the table is one of the two sectors cut out by `s` and
the previous side, so the interior angle is the unoriented angle between these two sides or `2π`
minus this angle; it is the unoriented angle itself when the table is convex.

For the table bounded by a simple polygon with `n` vertices, the interior angles sum to
`(n - 2) * π` (`TauCeti.PolygonalTable.sum_interiorAngle_ofSimplePolygon`).

## Main definitions

* `TauCeti.PolygonalTable.interiorAngle`: the interior angle `α_v ∈ (0, 2π)` of a table at a point
  `v` of its frontier.
* `TauCeti.PolygonalTable.vertexMultiplicity`: the numerator `m` of an interior angle `π m / n` in
  lowest terms.

## Main results

* `TauCeti.PolygonalTable.exists_isSectorAt_interiorAngle`: near a point of its frontier, a table
  is a sector whose opening is the interior angle.
* `TauCeti.PolygonalTable.interiorAngle_eq_pi_of_mem_sideInterior`: the angle at a point of the
  relative interior of a side is `π`.
* `TauCeti.PolygonalTable.interiorAngle_start_eq_or`: the angle at a vertex in terms of the two
  sides through it.
* `TauCeti.PolygonalTable.interiorAngle_start_of_convex`: the angle at a vertex of a convex table.
* `TauCeti.PolygonalTable.sum_interiorAngle_ofSimplePolygon`: **the angle sum of a simple
  polygon**.
* `TauCeti.PolygonalTable.interiorAngle_ofSimplePolygon_toSimplePolygon`: the interior angles of a
  triangle, as a polygonal table, are its angles.
* `TauCeti.PolygonalTable.exists_interiorAngle_eq_vertexMultiplicity`: an interior angle that is a
  rational multiple of `π` is `π m / n` in lowest terms, where `m > 0` is the multiplicity.

## References

* N. Chernov, R. Markarian, *Chaotic Billiards*, Mathematical Surveys and Monographs 127, AMS
  (2006), Chapter 2.
* C. Boldrighini, M. Keane, F. Marchetti, *Billiards in polygons*, Ann. Probab. 6 (1978),
  532–540, Section 2.
-/

public section

open InnerProductGeometry Metric Set Topology ComplexConjugate
open scoped EuclideanGeometry Real

namespace TauCeti

namespace PolygonalTable

variable (T : PolygonalTable)

/-- The **interior angle** `α_v ∈ (0, 2π)` of a polygonal table at a point `v` of its frontier: the
opening of the sector with which the table coincides near `v`. It is `0` off the frontier. -/
noncomputable def interiorAngle (v : ℂ) : ℝ :=
  sectorAngle T.carrier v

/-- The interior angle is the opening of the table at the point. -/
theorem interiorAngle_def (v : ℂ) : T.interiorAngle v = sectorAngle T.carrier v :=
  (rfl)

variable {T}

/-- The interior angle has the junk value `0` off the frontier. -/
theorem interiorAngle_eq_zero_of_notMem_frontier {v : ℂ} (hv : v ∉ frontier T.carrier) :
    T.interiorAngle v = 0 :=
  sectorAngle_eq_zero_of_notMem_frontier hv

/-- If the table is a sector at `v`, its interior angle at `v` is the opening of this sector. -/
theorem interiorAngle_eq_of_isSectorAt {v : ℂ} {u : Circle} {α : ℝ}
    (h : IsSectorAt T.carrier v u α) : T.interiorAngle v = α :=
  h.sectorAngle_eq

variable (T)

/-- Near a point `c`, the frontier of the table is the union of the sides through `c`. -/
private theorem eventually_mem_frontier_iff (c : ℂ) :
    ∀ᶠ z in 𝓝 c, z ∈ frontier T.carrier ↔ ∃ t : T.Side, c ∈ T.side t ∧ z ∈ T.side t := by
  obtain ⟨r, hr, hrf⟩ := T.exists_ball_inter_frontier_subset_biUnion_side c
  filter_upwards [ball_mem_nhds c hr] with z hz
  refine ⟨fun hzf => ?_, fun ⟨t, _, hzt⟩ => T.side_subset_frontier t hzt⟩
  simpa using hrf ⟨hz, hzf⟩

/-- **The table is a sector at each of its vertices.** At the start of a side `s`, its opening is
the angle between `s` and the previous side, or `2 * π` minus this angle. -/
theorem exists_isSectorAt_start (s : T.Side) : ∃ α u, IsSectorAt T.carrier s.start u α ∧
    (α = angle (s.finish - s.start) ((Side.next.symm s).start - s.start) ∨
      α = 2 * π - angle (s.finish - s.start) ((Side.next.symm s).start - s.start)) := by
  have hside : T.side (Side.next.symm s) = segment ℝ s.start (Side.next.symm s).start := by
    rw [side_eq_segment, Side.finish_symm_next, segment_symm]
  have hne : (Side.next.symm s).start ≠ s.start := fun h =>
    Side.start_ne_finish T (Side.next.symm s) (h.trans (Side.finish_symm_next s).symm)
  refine exists_isSectorAt_of_segment T.isClosed_carrier
    (T.frontier_subset_closure_interior (T.vertexSet_subset_frontier s.start_mem_vertexSet))
    (not_sameRay_of_segment_inter_subset (s.start_ne_finish T).symm hne ?_) ?_
  · rw [← side_eq_segment, ← hside, side_inter_side_symm_next]
  · filter_upwards [T.eventually_mem_frontier_iff s.start] with z hz
    rw [hz, ← side_eq_segment, ← hside]
    constructor
    · rintro ⟨t, ht, hzt⟩
      rcases T.start_mem_side_iff.1 ht with rfl | rfl
      · exact .inl hzt
      · exact .inr (by rwa [Equiv.symm_apply_apply])
    · rintro (h | h)
      · exact ⟨s, s.start_mem_side, h⟩
      · exact ⟨_, T.start_mem_side_iff.2 (.inr (Equiv.apply_symm_apply _ _)), h⟩

variable {T} in
/-- **The table is a half-plane at a point of the relative interior of a side.** -/
theorem exists_isSectorAt_of_mem_sideInterior {s : T.Side} {p : ℂ} (hp : p ∈ T.sideInterior s) :
    ∃ u, IsSectorAt T.carrier p u π := by
  have hp' := hp
  rw [sideInterior_eq_openSegment] at hp'
  have hps : p ≠ s.start := fun h => s.start_notMem_sideInterior (h ▸ hp)
  have hpf : p ≠ s.finish := fun h => s.finish_notMem_sideInterior (h ▸ hp)
  have hw : Sbtw ℝ s.start p s.finish :=
    ⟨mem_segment_iff_wbtw.1 (openSegment_subset_segment ℝ _ _ hp'), hps, hpf⟩
  have hsub : segment ℝ p s.start ∪ segment ℝ p s.finish = T.side s := by
    rw [side_eq_segment, segment_symm ℝ p s.start,
      segment_eq_union_of_mem_segment (openSegment_subset_segment ℝ _ _ hp')]
  have hπ : angle (s.start - p) (s.finish - p) = π := hw.angle₁₂₃_eq_pi
  have hray : ¬ SameRay ℝ (s.start - p) (s.finish - p) := fun h => by
    obtain ⟨r, hr, hrf⟩ := h.exists_pos_left (sub_ne_zero.2 hps.symm) (sub_ne_zero.2 hpf.symm)
    rw [← hrf, angle_smul_right_of_pos _ _ hr, angle_self (sub_ne_zero.2 hps.symm)] at hπ
    exact Real.pi_ne_zero hπ.symm
  obtain ⟨α, u, hu, hα⟩ := exists_isSectorAt_of_segment T.isClosed_carrier
    (T.frontier_subset_closure_interior (T.sideInterior_subset_frontier s hp)) hray (by
      filter_upwards [T.eventually_mem_frontier_iff p] with z hz
      rw [hz, hsub]
      refine ⟨fun ⟨t, ht, hzt⟩ => ?_, fun h => ⟨s, T.sideInterior_subset_side s hp, h⟩⟩
      obtain rfl : t = s := by_contra fun hts => T.notMem_side_of_mem_sideInterior hp hts ht
      exact hzt)
  rw [hπ] at hα
  obtain rfl : α = π := by rcases hα with h | h <;> linarith
  exact ⟨u, hu⟩

variable {T}

/-- **The interior angle at a point of the relative interior of a side is `π`.** -/
theorem interiorAngle_eq_pi_of_mem_sideInterior {s : T.Side} {p : ℂ} (hp : p ∈ T.sideInterior s) :
    T.interiorAngle p = π :=
  let ⟨_, hu⟩ := exists_isSectorAt_of_mem_sideInterior hp
  interiorAngle_eq_of_isSectorAt hu

/-- **Near a point of its frontier, a polygonal table is a sector** whose opening is the interior
angle. -/
theorem exists_isSectorAt_interiorAngle {v : ℂ} (hv : v ∈ frontier T.carrier) :
    ∃ u, IsSectorAt T.carrier v u (T.interiorAngle v) := by
  rw [interiorAngle_def]
  refine exists_isSectorAt_sectorAngle ?_
  by_cases hvv : v ∈ T.vertexSet
  · obtain ⟨s, rfl⟩ := T.mem_vertexSet_iff.1 hvv
    obtain ⟨α, u, hu, -⟩ := T.exists_isSectorAt_start s
    exact ⟨α, u, hu⟩
  · obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hv hvv
    obtain ⟨u, hu⟩ := exists_isSectorAt_of_mem_sideInterior hs
    exact ⟨π, u, hu⟩

/-- The interior angle at a point of the frontier lies in `(0, 2π)`. -/
theorem interiorAngle_mem_Ioo {v : ℂ} (hv : v ∈ frontier T.carrier) :
    T.interiorAngle v ∈ Ioo 0 (2 * π) :=
  let ⟨_, hu⟩ := exists_isSectorAt_interiorAngle hv
  hu.mem_Ioo

variable (T)

/-- The interior angle at the start of a side is the angle between this side and the previous one,
or `2 * π` minus this angle. -/
theorem interiorAngle_start_eq_or (s : T.Side) :
    T.interiorAngle s.start =
        angle (s.finish - s.start) ((Side.next.symm s).start - s.start) ∨
      T.interiorAngle s.start =
        2 * π - angle (s.finish - s.start) ((Side.next.symm s).start - s.start) := by
  obtain ⟨α, u, hu, h⟩ := T.exists_isSectorAt_start s
  rwa [interiorAngle_eq_of_isSectorAt hu]

/-- The cosine of the interior angle at the start of a side is the cosine of the angle between this
side and the previous one. -/
theorem cos_interiorAngle_start (s : T.Side) : Real.cos (T.interiorAngle s.start) =
    Real.cos (angle (s.finish - s.start) ((Side.next.symm s).start - s.start)) := by
  rcases T.interiorAngle_start_eq_or s with h | h <;> simp [h, Real.cos_two_pi_sub]

/-- **The interior angle at a vertex is `π` exactly when the vertex is flat**, that is, when it lies
on the open segment between the neighbouring vertices. -/
theorem interiorAngle_start_eq_pi_iff (s : T.Side) :
    T.interiorAngle s.start = π ↔ Sbtw ℝ (Side.next.symm s).start s.start s.finish := by
  rw [← EuclideanGeometry.angle_eq_pi_iff_sbtw, EuclideanGeometry.angle_comm,
    EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  rcases T.interiorAngle_start_eq_or s with h | h <;> rw [h]
  constructor <;> intro <;> linarith

/-- The interior angles of a convex table are at most `π`. -/
theorem interiorAngle_le_pi_of_convex (hT : Convex ℝ T.carrier) (v : ℂ) :
    T.interiorAngle v ≤ π :=
  sectorAngle_le_pi_of_convex hT v

/-- **The interior angle at a vertex of a convex table** is the angle between the two sides meeting
there. -/
theorem interiorAngle_start_of_convex (hT : Convex ℝ T.carrier) (s : T.Side) :
    T.interiorAngle s.start =
      angle (s.finish - s.start) ((Side.next.symm s).start - s.start) := by
  refine (T.interiorAngle_start_eq_or s).elim id fun h => ?_
  have h₁ := T.interiorAngle_le_pi_of_convex hT s.start
  have h₂ := angle_le_pi (s.finish - s.start) ((Side.next.symm s).start - s.start)
  linarith

/-- The interior angle at vertex `j + 1` of a convex table bounded by a simple polygon is the angle
between the directions from this vertex to the vertices `j + 2` and `j`. -/
theorem interiorAngle_ofSimplePolygon_of_convex (p : SimplePolygon ℝ ℂ)
    (hp : Convex ℝ (ofSimplePolygon p).carrier) (j : Fin p.numVertices) :
    (ofSimplePolygon p).interiorAngle (p.toPolygon (finRotate _ j)) =
      angle (p.toPolygon (finRotate _ (finRotate _ j)) - p.toPolygon (finRotate _ j))
        (p.toPolygon j - p.toPolygon (finRotate _ j)) := by
  have h := (ofSimplePolygon p).interiorAngle_start_of_convex hp
    (ofSimplePolygonSideEquiv p (finRotate _ j))
  simpa using h

/-- The interior angle at vertex `j + 1` of a simple polygon is `π` exactly when this vertex lies
on the open segment between the vertices `j` and `j + 2`. -/
theorem interiorAngle_ofSimplePolygon_eq_pi_iff (p : SimplePolygon ℝ ℂ) (j : Fin p.numVertices) :
    (ofSimplePolygon p).interiorAngle (p.toPolygon (finRotate _ j)) = π ↔
      Sbtw ℝ (p.toPolygon j) (p.toPolygon (finRotate _ j))
        (p.toPolygon (finRotate _ (finRotate _ j))) := by
  have h := (ofSimplePolygon p).interiorAngle_start_eq_pi_iff
    (ofSimplePolygonSideEquiv p (finRotate _ j))
  simpa using h

/-- **The angle sum of a simple polygon**: the interior angles of the table bounded by a simple
polygon with `n` vertices sum to `(n - 2) * π`. -/
theorem sum_interiorAngle_ofSimplePolygon (p : SimplePolygon ℝ ℂ) :
    ∑ j, (ofSimplePolygon p).interiorAngle (p.toPolygon j) = (p.numVertices - 2) * π := by
  set T := ofSimplePolygon p with hT
  have hC := p.isSimple.isJordanCurve_boundary
  have hint : interior T.carrier = _ := interior_ofSimplePolygon_carrier p
  have hf : frontier (interior T.carrier) = frontier T.carrier := by
    rw [hint, hC.frontier_filledHull_sdiff, frontier_ofSimplePolygon_carrier]
  have hstart (j : Fin p.numVertices) := Side.start_ofSimplePolygonSideEquiv p j
  have hinj : Function.Injective p.toPolygon := fun i j h =>
    (ofSimplePolygonSideEquiv p).injective
      (Side.start_injective T ((hstart i).trans (h.trans (hstart j).symm)))
  have hvf (j : Fin p.numVertices) : p.toPolygon j ∈ frontier T.carrier :=
    T.vertexSet_subset_frontier (hstart j ▸ Side.start_mem_vertexSet T _)
  have hsum := exponent_sum_eq_neg_two_of_isJordanCurve_frontier
    (fun j => T.interiorAngle (p.toPolygon j) / π - 1) (fun j => ?_) isOpen_interior
    T.isConnected_interior (T.isCompact_carrier.isBounded.subset interior_subset)
    (by rw [hf, frontier_ofSimplePolygon_carrier]; exact hC) hinj ?_ fun j => ?_
  · rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    rw [← div_eq_iff Real.pi_ne_zero]
    linarith
  · have h := interiorAngle_mem_Ioo (hvf j)
    rw [mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ Real.pi_pos,
      div_lt_iff₀ Real.pi_pos]
    constructor <;> linarith [h.1, h.2]
  · -- Near a point off the vertices, the table is a half-disc.
    intro w hw hwv
    rw [hf] at hw
    obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hw (by
      rw [hT, vertexSet_ofSimplePolygon]
      rintro ⟨j, rfl⟩
      exact hwv j rfl)
    obtain ⟨r, hr, ε, hε, hrf⟩ := exists_halfDisc hs
    have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨r, hr, w, ε * s.direction, mul_ne_zero hε0 s.direction.coe_ne_zero, fun z hz => ?_⟩
    rw [(hrf z hz).1, sideHeight_def, ← Complex.im_ofReal_mul]
    have hquot : (z - w) / (ε * s.direction) = ε * (conj (s.direction : ℂ) * (z - w)) := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      rcases hε with rfl | rfl <;> push_cast <;> field_simp
    rw [hquot]
  · -- Near a vertex, it is a sector.
    obtain ⟨u, hu⟩ := exists_isSectorAt_interiorAngle (hvf j)
    obtain ⟨r, hr, hrf⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_nhdsWithin_iff.1 hu.eventually_mem_interior_iff)
    refine ⟨r, hr, u, u.coe_ne_zero, fun z hz hzv => ?_⟩
    rw [hrf z hz hzv, sub_add_cancel, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The interior angle at vertex `j` of a simple polygon is the angle at this vertex between the
directions to the next and the previous vertex, or `2π` minus this angle. -/
theorem interiorAngle_ofSimplePolygon_eq_or (p : SimplePolygon ℝ ℂ) (j : Fin p.numVertices) :
    (ofSimplePolygon p).interiorAngle (p.toPolygon j) =
        ∠ (p.toPolygon (finRotate _ j)) (p.toPolygon j) (p.toPolygon ((finRotate _).symm j)) ∨
      (ofSimplePolygon p).interiorAngle (p.toPolygon j) = 2 * π -
        ∠ (p.toPolygon (finRotate _ j)) (p.toPolygon j)
          (p.toPolygon ((finRotate _).symm j)) := by
  have h := (ofSimplePolygon p).interiorAngle_start_eq_or (ofSimplePolygonSideEquiv p j)
  simpa only [Side.start_ofSimplePolygonSideEquiv, Side.finish_ofSimplePolygonSideEquiv,
    Side.symm_next_ofSimplePolygonSideEquiv, EuclideanGeometry.angle, vsub_eq_sub] using h

/-- **The interior angles of a triangle**, as a polygonal table, are its angles. -/
theorem interiorAngle_ofSimplePolygon_toSimplePolygon (t : Affine.Triangle ℝ ℂ) (i : Fin 3) :
    (ofSimplePolygon t.toSimplePolygon).interiorAngle (t.points i) =
      ∠ (t.points (i + 1)) (t.points i) (t.points (i + 2)) := by
  -- Each interior angle is the angle `θ` of the triangle or `2π - θ`, hence at least `θ`, and both
  -- families of angles sum to `π`.
  have hle (i : Fin 3) : ∠ (t.points (i + 1)) (t.points i) (t.points (i + 2)) ≤
      (ofSimplePolygon t.toSimplePolygon).interiorAngle (t.points i) := by
    have h₁ : finRotate 3 i = i + 1 := finRotate_apply i
    have h₂ : (finRotate 3).symm i = i + 2 := by
      revert i
      decide
    -- The vertices of `t.toSimplePolygon` are the points of `t`, by definition.
    have h : (ofSimplePolygon t.toSimplePolygon).interiorAngle (t.points i) =
          ∠ (t.points (finRotate 3 i)) (t.points i) (t.points ((finRotate 3).symm i)) ∨
        (ofSimplePolygon t.toSimplePolygon).interiorAngle (t.points i) =
          2 * π - ∠ (t.points (finRotate 3 i)) (t.points i) (t.points ((finRotate 3).symm i)) :=
      interiorAngle_ofSimplePolygon_eq_or t.toSimplePolygon i
    rw [h₁, h₂] at h
    have hpi := EuclideanGeometry.angle_le_pi (t.points (i + 1)) (t.points i) (t.points (i + 2))
    rcases h with h | h <;> rw [h]
    linarith
  have hsum : ∑ i : Fin 3, (ofSimplePolygon t.toSimplePolygon).interiorAngle (t.points i) = π := by
    refine (sum_interiorAngle_ofSimplePolygon t.toSimplePolygon).trans ?_
    rw [Affine.Triangle.toSimplePolygon_numVertices]
    norm_num
  have hsum' : ∑ i : Fin 3, ∠ (t.points (i + 1)) (t.points i) (t.points (i + 2)) = π := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (t.points 2)
      (t.independent.injective.ne (show (1 : Fin 3) ≠ 0 by decide))
    rw [Fin.sum_univ_three, ← h,
      EuclideanGeometry.angle_comm (t.points 0) (t.points 1) (t.points 2),
      EuclideanGeometry.angle_comm (t.points 2) (t.points 0) (t.points 1),
      EuclideanGeometry.angle_comm (t.points 1) (t.points 2) (t.points 0)]
    -- The indices `i + 1` and `i + 2` reduce in `Fin 3`.
    change ∠ (t.points 1) (t.points 0) (t.points 2) + ∠ (t.points 2) (t.points 1) (t.points 0) +
      ∠ (t.points 0) (t.points 2) (t.points 1) = _
    ring
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 (hsum'.trans hsum.symm) i
    (Finset.mem_univ i)).symm

/-! ### The multiplicity of a vertex -/

open Classical in
/-- The **multiplicity** of a point `v` of the frontier of a table: the numerator `m` of its
interior angle `π m / n`, in lowest terms. It is `0` if the angle is not a rational multiple of `π`.
-/
noncomputable def vertexMultiplicity (v : ℂ) : ℕ :=
  if h : ∃ q : ℚ, T.interiorAngle v = q * π then h.choose.num.natAbs else 0

variable {T}

/-- If the interior angle is `π m / n` in lowest terms, the multiplicity is `m`. -/
theorem vertexMultiplicity_eq {v : ℂ} {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (hα : T.interiorAngle v = π * m / n) : T.vertexMultiplicity v = m := by
  have h : ∃ q : ℚ, T.interiorAngle v = q * π := ⟨m / n, by rw [hα]; push_cast; ring⟩
  have hq : h.choose = (m : ℚ) / n := by
    have h₁ := h.choose_spec.symm.trans hα
    rw [mul_div_assoc, mul_comm, mul_right_inj' Real.pi_ne_zero] at h₁
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact h₁)
  rw [vertexMultiplicity, dite_eq_left h, hq]
  have := Rat.num_div_eq_of_coprime (a := m) (b := n) (by lia) (by simpa using hmn)
  rw [Int.cast_natCast, Int.cast_natCast] at this
  rw [this, Int.natAbs_natCast]

/-- The multiplicity is `0` if the interior angle is not a rational multiple of `π`. -/
theorem vertexMultiplicity_eq_zero {v : ℂ} (h : ¬ ∃ q : ℚ, T.interiorAngle v = q * π) :
    T.vertexMultiplicity v = 0 := by
  rw [vertexMultiplicity, dite_eq_right h]

/-- If the interior angle at a vertex, or another point of the frontier, is a rational multiple of
`π`, it is `π m / n` in lowest terms, where `m > 0` is the multiplicity of the point. -/
theorem exists_interiorAngle_eq_vertexMultiplicity {v : ℂ} (hv : v ∈ frontier T.carrier)
    (hq : ∃ q : ℚ, T.interiorAngle v = q * π) :
    0 < T.vertexMultiplicity v ∧ ∃ n : ℕ, n ≠ 0 ∧ (T.vertexMultiplicity v).Coprime n ∧
      T.interiorAngle v = π * T.vertexMultiplicity v / n := by
  obtain ⟨q, hq⟩ := hq
  have hpos := (interiorAngle_mem_Ioo hv).1
  have hq0 : 0 < q := by
    rw [hq] at hpos
    exact_mod_cast pos_of_mul_pos_left hpos Real.pi_pos.le
  have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq0.le)
  have hα : T.interiorAngle v = π * q.num.natAbs / q.den := by
    have h₁ : (q : ℝ) = (q.num.natAbs : ℝ) / q.den := by
      have h₂ : ((q.num.natAbs : ℤ) : ℝ) = q.num := by rw [hnum]
      rw [Int.cast_natCast] at h₂
      rw [h₂]
      exact Rat.cast_def q
    rw [hq, h₁]
    ring
  have hm := vertexMultiplicity_eq q.den_nz q.reduced hα
  rw [hm]
  exact ⟨Int.natAbs_pos.2 (Rat.num_pos.2 hq0).ne', q.den, q.den_nz, q.reduced, hα⟩

end PolygonalTable

end TauCeti
