/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PhaseSpace
public import TauCeti.Dynamics.Billiard.PolygonalTable.InteriorAngle
public import TauCeti.Dynamics.Billiard.PolygonalTable.Trajectory
public import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Complex.PlaneSeparation.Convex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The unit square as a polygonal billiard table

The polygon with vertices `0, 1, 1 + i, i` in this order is simple
(`TauCeti.Examples.UnitSquare.isSimple_squarePolygon`): its edges are the four sides of the unit
square, and two distinct sides meet only at the common vertex of consecutive sides. Its boundary
is the frontier of the closed unit square `[0, 1] × [0, 1]`
(`TauCeti.Examples.UnitSquare.boundary_squarePolygon`), so the polygonal table it bounds
(`TauCeti.Examples.UnitSquare.unitSquareTable`) has as carrier the closed unit square
(`TauCeti.Examples.UnitSquare.carrier_unitSquareTable`), `n = 4` vertices and `h = 0` holes
(`TauCeti.Examples.UnitSquare.ncard_vertexSet_unitSquareTable`,
`TauCeti.Examples.UnitSquare.numHoles_unitSquareTable`).

More generally, the image `TauCeti.Examples.UnitSquare.square a ha b` of the square polygon under
`z ↦ a * z + b`, for `a > 0`, bounds the closed square with corners `b` and `b + a * (1 + i)`
(`TauCeti.Examples.UnitSquare.carrier_ofSimplePolygon_square`), and its interior angles are `π / 2`
(`TauCeti.Examples.UnitSquare.interiorAngle_square`). So the four interior angles of the unit square
are `π / 2` (`TauCeti.Examples.UnitSquare.interiorAngle_unitSquareTable`), and their sum is
`2 * π = (n - 2) * π` (`TauCeti.Examples.UnitSquare.sum_interiorAngle_unitSquareTable`).

The Liouville probability measure `μ_P` of its phase space gives the states whose position lies in
the square `[0, 1/2] × [0, 1/2]` the mass `1/4`
(`TauCeti.Examples.UnitSquare.liouville_position_preimage_quarter`): the position is well defined
on the phase space, since the identification of states at the sides keeps the position
(`TauCeti.Examples.UnitSquare.position`), and `μ_P` is the area of the position set, divided by
the area `1` of the table, the directions contributing a factor `2π / 2π`.

The state at the center `(1 + i)/2` with direction `1` points inward, flies freely for time `1/2`
(`TauCeti.Examples.UnitSquare.flightTime_center_one`) and hits the right side at `1 + i/2`, a point
of the relative interior of the side from `1` to `1 + i`, whose direction is `i`. There the
direction is reflected to `σ(1) = i² = −1`: the first collision state is `(1 + i/2, −1)`
(`TauCeti.Examples.UnitSquare.collisionState_center_one`). More generally, the horizontal free
flights from a point `x + iy` of the square with `0 < y < 1` take the time `1 - x` in the direction
`1` and `x` in the direction `−1` (`TauCeti.Examples.UnitSquare.flightTime_one`,
`TauCeti.Examples.UnitSquare.flightTime_neg_one`).
-/

open Complex Set MeasureTheory
open scoped ENNReal Real ComplexConjugate

public noncomputable section

namespace TauCeti.Examples.UnitSquare

/-- The polygon with vertices `0, 1, 1 + i, i`, in counterclockwise order. -/
def squarePolygon : Polygon ℂ 4 := ⟨![0, 1, 1 + I, I]⟩

/-- The first vertex of the square polygon is `0`. -/
@[simp] theorem squarePolygon_zero : squarePolygon 0 = 0 := (rfl)

/-- The second vertex of the square polygon is `1`. -/
@[simp] theorem squarePolygon_one : squarePolygon 1 = 1 := (rfl)

/-- The third vertex of the square polygon is `1 + I`. -/
@[simp] theorem squarePolygon_two : squarePolygon 2 = 1 + I := (rfl)

/-- The fourth vertex of the square polygon is `I`. -/
@[simp] theorem squarePolygon_three : squarePolygon 3 = I := (rfl)

/-- The edges of the square polygon, as horizontal and vertical segments. -/
theorem edgeSet_squarePolygon (i : Fin 4) :
    squarePolygon.edgeSet ℝ i =
      ![Icc 0 1 ×ℂ {0}, {1} ×ℂ Icc 0 1, Icc 0 1 ×ℂ {1}, {0} ×ℂ Icc 0 1] i := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
  fin_cases i
  · rw [segment_eq_reProdIm_of_im_eq] <;> simp [squarePolygon]
  · rw [segment_eq_reProdIm_of_re_eq] <;> simp [squarePolygon]
  · rw [segment_eq_reProdIm_of_im_eq] <;> simp [squarePolygon, uIcc_of_ge]
  · rw [segment_eq_reProdIm_of_re_eq] <;> simp [squarePolygon, uIcc_of_ge]

/-- **The square polygon is simple.** -/
theorem isSimple_squarePolygon : squarePolygon.IsSimple ℝ := by
  refine ⟨fun i => ?_, fun i j x hij hi hj => ?_⟩
  · rw [finRotate_apply]
    fin_cases i <;> simp [squarePolygon, Complex.ext_iff]
  · rw [edgeSet_squarePolygon] at hi hj
    rw [finRotate_apply, finRotate_apply]
    fin_cases i <;> fin_cases j <;>
      simp_all [mem_reProdIm, Complex.ext_iff]

/-- The unit square as a simple polygon. -/
def squareSimplePolygon : SimplePolygon ℝ ℂ where
  numVertices := 4
  toPolygon := squarePolygon
  isSimple := isSimple_squarePolygon

/-- The boundary of the square polygon is the frontier of the closed unit square
`Rectangle 0 (1 + I) = [0, 1] × [0, 1]`. -/
theorem boundary_squarePolygon : squarePolygon.boundary ℝ = frontier (Rectangle 0 (1 + I)) := by
  rw [frontier_rectangle, Polygon.boundary]
  ext x
  simp only [mem_iUnion, edgeSet_squarePolygon, mem_union, mem_reProdIm, mem_singleton_iff,
    mem_insert_iff, zero_re, zero_im, add_re, add_im, one_re, one_im, I_re, I_im, add_zero,
    zero_add, uIcc_of_le zero_le_one]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [mem_reProdIm] at hi <;> tauto
  · rintro (⟨h1, h | h⟩ | ⟨h | h, h2⟩)
    · exact ⟨0, by simpa [mem_reProdIm] using ⟨h1, h⟩⟩
    · exact ⟨2, by simpa [mem_reProdIm] using ⟨h1, h⟩⟩
    · exact ⟨3, by simpa [mem_reProdIm] using ⟨h, h2⟩⟩
    · exact ⟨1, by simpa [mem_reProdIm] using ⟨h, h2⟩⟩

/-- The polygonal billiard table bounded by the unit square. -/
def unitSquareTable : PolygonalTable :=
  PolygonalTable.ofSimplePolygon squareSimplePolygon

/-- The unit-square table has no holes. -/
theorem numHoles_unitSquareTable : unitSquareTable.numHoles = 0 :=
  PolygonalTable.ofSimplePolygon_numHoles _

/-- **The carrier of the unit-square table is the closed unit square** `[0, 1] × [0, 1]`. -/
theorem carrier_unitSquareTable : unitSquareTable.carrier = Rectangle 0 (1 + I) := by
  rw [unitSquareTable, PolygonalTable.ofSimplePolygon_carrier]
  -- `squareSimplePolygon.toPolygon` is `squarePolygon` by definition; its type
  -- `Polygon ℂ squareSimplePolygon.numVertices` only unfolds to `Polygon ℂ 4`, so we `change`.
  change filledHull (squarePolygon.boundary ℝ) = _
  rw [boundary_squarePolygon,
    (convex_rectangle 0 (1 + I)).filledHull_frontier
      (interior_rectangle_nonempty (by simp) (by simp)) (isCompact_rectangle 0 (1 + I)).isBounded,
    (isClosed_rectangle 0 (1 + I)).closure_eq]

/-- The vertices of the unit-square table are the vertices of the square polygon. -/
theorem vertexSet_unitSquareTable :
    unitSquareTable.vertexSet = range squarePolygon.vertices := by
  rw [unitSquareTable, PolygonalTable.vertexSet_ofSimplePolygon]
  -- As in `carrier_unitSquareTable`, `squareSimplePolygon.toPolygon` is `squarePolygon` by
  -- definition, up to the dependent vertex count.
  rfl

/-- **The unit-square table has four vertices.** -/
theorem ncard_vertexSet_unitSquareTable : unitSquareTable.vertexSet.ncard = 4 := by
  have hinj : Function.Injective squarePolygon.vertices := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [squarePolygon, Complex.ext_iff]
  rw [vertexSet_unitSquareTable, ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The sides of the unit square: side `j` runs from vertex `j` to vertex `j + 1`. -/
def squareSide (j : Fin 4) : unitSquareTable.Side :=
  PolygonalTable.ofSimplePolygonSideEquiv squareSimplePolygon j

/-- Side `j` of the unit square starts at vertex `j`. -/
@[simp]
theorem start_squareSide (j : Fin 4) : (squareSide j).start = squarePolygon j :=
  PolygonalTable.Side.start_ofSimplePolygonSideEquiv squareSimplePolygon j

/-- Side `j` of the unit square ends at vertex `j + 1`. -/
@[simp]
theorem finish_squareSide (j : Fin 4) : (squareSide j).finish = squarePolygon (j + 1) :=
  -- As in `carrier_unitSquareTable`, the vertex count only unfolds to `4`.
  (PolygonalTable.Side.finish_ofSimplePolygonSideEquiv squareSimplePolygon j).trans
    (congrArg squarePolygon.vertices (finRotate_apply j))

/-- Every side of the unit-square table is one of the four sides of the square. -/
theorem squareSide_surjective : Function.Surjective squareSide :=
  (PolygonalTable.ofSimplePolygonSideEquiv squareSimplePolygon).surjective

/-! ### Squares

The square with corners `b` and `b + a * (1 + i)`, for `a > 0`, is the image of the unit square
polygon under `z ↦ a * z + b`. It bounds the closed square, and its interior angles are `π / 2`.
-/

/-- The affine map `z ↦ a * z + b` of the plane, for real `a`. -/
def scaleAdd (a : ℝ) (b : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  a • AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ b

@[simp]
theorem scaleAdd_apply (a : ℝ) (b z : ℂ) : scaleAdd a b z = a * z + b := by
  simp [scaleAdd]

theorem scaleAdd_injective {a : ℝ} (ha : a ≠ 0) (b : ℂ) : Function.Injective (scaleAdd a b) := by
  intro z w h
  simpa [ha] using h

/-- The square with vertices `b, b + a, b + a + a * i, b + a * i`, as a simple polygon. -/
@[expose] def square (a : ℝ) (ha : a ≠ 0) (b : ℂ) : SimplePolygon ℝ ℂ where
  numVertices := 4
  toPolygon := squarePolygon.map (scaleAdd a b)
  isSimple := isSimple_squarePolygon.map (scaleAdd_injective ha b)

/-- The vertices of `square a ha b` are the images `a * z + b` of the vertices `z` of the unit
square polygon. -/
@[simp]
theorem square_toPolygon_apply (a : ℝ) (ha : a ≠ 0) (b : ℂ) (j : Fin 4) :
    (square a ha b).toPolygon j = a * squarePolygon j + b :=
  (Polygon.map_apply _ _ _).trans (scaleAdd_apply a b _)

/-- The square polygon bounds the closed square with opposite corners `b` and `b + a + a * i`. -/
theorem boundary_square {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (square a ha.ne' b).toPolygon.boundary ℝ = frontier (Rectangle b (b + a * (1 + I))) := by
  -- By definition `square a ha b` has `4` vertices and polygon `squarePolygon.map (scaleAdd a b)`;
  -- its vertex count only unfolds to `4`, so we `change`.
  change (squarePolygon.map (scaleAdd a b)).boundary ℝ = _
  rw [Polygon.boundary_map, boundary_squarePolygon, frontier_rectangle, frontier_rectangle]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [mem_union, mem_reProdIm, uIcc_of_le zero_le_one, mem_insert_iff,
      mem_singleton_iff, zero_re, zero_im, add_re, add_im, one_re, one_im, I_re, I_im, add_zero,
      zero_add, mem_Icc, scaleAdd_apply, re_ofReal_mul, im_ofReal_mul, mul_one,
      uIcc_of_le (le_add_of_nonneg_right ha.le)] at hw ⊢
    rcases hw with ⟨⟨h₁, h₂⟩, h | h⟩ | ⟨h | h, ⟨h₁, h₂⟩⟩
    · exact .inl ⟨⟨by nlinarith, by nlinarith⟩, .inl (by rw [h]; ring)⟩
    · exact .inl ⟨⟨by nlinarith, by nlinarith⟩, .inr (by rw [h]; ring)⟩
    · exact .inr ⟨.inl (by rw [h]; ring), ⟨by nlinarith, by nlinarith⟩⟩
    · exact .inr ⟨.inr (by rw [h]; ring), ⟨by nlinarith, by nlinarith⟩⟩
  · intro hz
    have hz' : scaleAdd a b ((z - b) / a) = z := by
      simp [mul_div_cancel₀, ha.ne']
    refine ⟨(z - b) / a, ?_, hz'⟩
    simp only [mem_union, mem_reProdIm, uIcc_of_le zero_le_one, mem_insert_iff,
      mem_singleton_iff, zero_re, zero_im, add_re, add_im, one_re, one_im, I_re, I_im, add_zero,
      zero_add, mem_Icc, re_ofReal_mul, im_ofReal_mul, mul_one, div_ofReal_re, div_ofReal_im,
      sub_re, sub_im, uIcc_of_le (le_add_of_nonneg_right ha.le)] at hz ⊢
    simp only [le_div_iff₀ ha, div_le_iff₀ ha, div_eq_iff ha.ne', zero_mul, one_mul]
    rcases hz with ⟨⟨h₁, h₂⟩, h | h⟩ | ⟨h | h, ⟨h₁, h₂⟩⟩
    · exact .inl ⟨⟨by linarith, by linarith⟩, .inl (by linarith)⟩
    · exact .inl ⟨⟨by linarith, by linarith⟩, .inr (by linarith)⟩
    · exact .inr ⟨.inl (by linarith), ⟨by linarith, by linarith⟩⟩
    · exact .inr ⟨.inr (by linarith), ⟨by linarith, by linarith⟩⟩

/-- The table bounded by a square is the closed square. -/
theorem carrier_ofSimplePolygon_square {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (PolygonalTable.ofSimplePolygon (square a ha.ne' b)).carrier =
      Rectangle b (b + a * (1 + I)) := by
  rw [PolygonalTable.ofSimplePolygon_carrier, boundary_square ha,
    (convex_rectangle _ _).filledHull_frontier
      (interior_rectangle_nonempty (by simp [ha.ne']) (by simp [ha.ne']))
      (isCompact_rectangle _ _).isBounded, (isClosed_rectangle _ _).closure_eq]

/-- The interior angles of a square are `π / 2`. -/
theorem interiorAngle_square {a : ℝ} (ha : 0 < a) (b : ℂ)
    (j : Fin (square a ha.ne' b).numVertices) :
    (PolygonalTable.ofSimplePolygon (square a ha.ne' b)).interiorAngle
      ((square a ha.ne' b).toPolygon j) = π / 2 := by
  obtain ⟨k, rfl⟩ := (finRotate _).surjective j
  rw [PolygonalTable.interiorAngle_ofSimplePolygon_of_convex _
    (carrier_ofSimplePolygon_square ha b ▸ convex_rectangle _ _)]
  -- The number of vertices of `square` is `4` by definition, as in `boundary_square`.
  change Fin 4 at k
  change InnerProductGeometry.angle
    ((square a ha.ne' b).toPolygon (finRotate 4 (finRotate 4 k)) -
      (square a ha.ne' b).toPolygon (finRotate 4 k))
    ((square a ha.ne' b).toPolygon k - (square a ha.ne' b).toPolygon (finRotate 4 k)) = π / 2
  rw [square_toPolygon_apply, square_toPolygon_apply, square_toPolygon_apply,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, Complex.inner,
    finRotate_apply, finRotate_apply]
  fin_cases k <;> simp

/-- **The interior angles of the unit square are `π / 2`.** This is the case `a = 1`, `b = 0` of
`TauCeti.Examples.UnitSquare.interiorAngle_square`: the interior angle depends only on the carrier,
which is the closed unit square for both tables. -/
theorem interiorAngle_unitSquareTable (j : Fin 4) :
    unitSquareTable.interiorAngle (squarePolygon j) = π / 2 := by
  have h := interiorAngle_square one_pos 0 j
  rw [square_toPolygon_apply, PolygonalTable.interiorAngle_def,
    carrier_ofSimplePolygon_square one_pos] at h
  rw [PolygonalTable.interiorAngle_def, carrier_unitSquareTable]
  simpa using h

/-- **The interior angles of the unit square sum to `2 * π`.** -/
theorem sum_interiorAngle_unitSquareTable :
    ∑ j, unitSquareTable.interiorAngle (squarePolygon j) = 2 * π := by
  refine (PolygonalTable.sum_interiorAngle_ofSimplePolygon squareSimplePolygon).trans ?_
  norm_num [squareSimplePolygon]

/-- The position of a state of the unit-square table: the identification of states at the sides
keeps the position. -/
def position : unitSquareTable.PhaseSpace → ℂ :=
  PolygonalTable.PhaseSpace.lift (fun p => (p.1 : ℂ)) fun p q h => by
    rcases PolygonalTable.phaseRel_iff.1 h with rfl | ⟨h1, -⟩
    · rfl
    · rw [h1]

/-- The position of the class of a state is its base point. -/
@[simp]
theorem position_mk (p : unitSquareTable.carrier × Circle) :
    position (PolygonalTable.PhaseSpace.mk p) = p.1 :=
  PolygonalTable.PhaseSpace.lift_mk _ _ p

/-- The position is measurable. -/
theorem measurable_position : Measurable position :=
  PolygonalTable.PhaseSpace.measurable_lift (continuous_subtypeVal.comp continuous_fst).measurable

/-- **The Liouville measure of a quarter of the unit square.** The states of the unit-square table
whose position lies in `[0, 1/2] × [0, 1/2]` have Liouville measure `1/4`. -/
theorem liouville_position_preimage_quarter :
    unitSquareTable.liouville (position ⁻¹' (Icc 0 (1 / 2) ×ℂ Icc 0 (1 / 2))) =
      ENNReal.ofReal (1 / 4) := by
  set Q : Set ℂ := Icc 0 (1 / 2) ×ℂ Icc 0 (1 / 2)
  have hQm : MeasurableSet Q := measurableSet_Icc.reProdIm measurableSet_Icc
  have hQ : Q ⊆ unitSquareTable.carrier := by
    rw [carrier_unitSquareTable]
    intro x hx
    simp only [Q, mem_reProdIm, mem_Icc] at hx
    rw [mem_rectangle_iff (by simp) (by simp)]
    simp only [zero_re, zero_im, add_re, add_im, one_re, one_im, I_re, I_im, add_zero, zero_add]
    exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
  have hpre : PolygonalTable.PhaseSpace.mk ⁻¹' (position ⁻¹' Q) =
      ((↑) ⁻¹' Q : Set unitSquareTable.carrier) ×ˢ univ := by
    ext p
    simp
  have hvolQ : volume Q = ENNReal.ofReal (1 / 4) := by
    rw [volume_reProdIm, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hvol : volume (Rectangle 0 (1 + I)) = 1 := by
    rw [Rectangle, volume_reProdIm]
    simp
  have h2π : ENNReal.ofReal (2 * π) ≠ 0 := by simp [Real.pi_pos]
  rw [unitSquareTable.liouville_apply (measurable_position hQm), hpre, Measure.prod_prod,
    comap_subtypeVal_apply unitSquareTable.isClosed_carrier.measurableSet,
    image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hQ, hvolQ,
    circleArcLength_univ, carrier_unitSquareTable, hvol]
  -- `(2π · 1)⁻¹ · (1/4 · 2π) = 1/4`
  rw [mul_one, mul_left_comm, ENNReal.inv_mul_cancel h2π ENNReal.ofReal_ne_top, mul_one]

/-! ### A trajectory from the center -/

section Trajectory

open PolygonalTable

/-- The center of the unit square. -/
abbrev center : ℂ := (1 + I) / 2

theorem interior_carrier_unitSquareTable :
    interior unitSquareTable.carrier = Ioo 0 1 ×ℂ Ioo 0 1 := by
  rw [carrier_unitSquareTable, interior_rectangle (by simp) (by simp)]
  simp

/-- The center of the unit square lies in the interior of the table. -/
theorem center_mem_interior : center ∈ interior unitSquareTable.carrier := by
  rw [interior_carrier_unitSquareTable]
  exact ⟨by norm_num [center], by norm_num [center]⟩

/-- The state at the center of the unit square with direction `1` points inward. -/
theorem pointsInward_center_one : unitSquareTable.PointsInward center 1 :=
  pointsInward_of_mem_interior center_mem_interior 1

/-- The center, written as `x + iy`. -/
theorem center_eq : center = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I := by
  push_cast
  ring

/-- From `x + iy` with `0 < y < 1`, in a horizontal direction `v = s`, the free flight time is `τ`
when the point at time `τ` lies on a vertical side and the points at times in `(0, τ)` lie strictly
between the vertical sides. -/
private theorem flightTime_horizontal {x y s τ : ℝ} {v : Circle} (hv : (v : ℂ) = s)
    (hy : 0 < y) (hy1 : y < 1) (hτ : 0 < τ) (hend : x + τ * s = 0 ∨ x + τ * s = 1)
    (hmid : ∀ t, 0 < t → t < τ → 0 < x + t * s ∧ x + t * s < 1) :
    unitSquareTable.flightTime (x + y * I) v = τ := by
  rw [flightTime_def]
  refine IsLeast.csInf_eq ⟨⟨hτ, ?_⟩, fun t (htf : 0 < t ∧ _) => ?_⟩
  · rw [carrier_unitSquareTable, frontier_rectangle]
    refine Or.inr ⟨?_, ?_⟩
    · simpa [hv] using hend
    · simp [hv, uIcc_of_le, hy.le, hy1.le]
  · obtain ⟨ht, hf⟩ := htf
    by_contra! h
    obtain ⟨h0, h1⟩ := hmid t ht h
    refine Set.disjoint_left.1 disjoint_interior_frontier ?_ hf
    rw [interior_carrier_unitSquareTable, mem_reProdIm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simpa [hv]

/-- From `x + iy`, in a horizontal direction `v = s` along which no later point lies between the
vertical sides, the trajectory leaves the unit square: the free flight time is the junk value
`0`. -/
private theorem flightTime_horizontal_eq_zero {x y s : ℝ} {v : Circle} (hv : (v : ℂ) = s)
    (h : ∀ t, 0 < t → x + t * s ∉ Icc 0 1) : unitSquareTable.flightTime (x + y * I) v = 0 := by
  rw [flightTime_def]
  refine (congrArg sInf (Set.eq_empty_of_forall_notMem fun t (htf : 0 < t ∧ _) => ?_)).trans
    Real.sInf_empty
  have hm := unitSquareTable.isClosed_carrier.frontier_subset htf.2
  rw [carrier_unitSquareTable, mem_rectangle_iff (by simp) (by simp)] at hm
  exact h t htf.1 (by simpa [hv] using hm.1)

/-- From a point `x + iy` of the unit square with `0 ≤ x ≤ 1` and `0 < y < 1`, the free flight time
in the direction `1` is `1 - x`. -/
theorem flightTime_one {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y < 1) :
    unitSquareTable.flightTime (x + y * I) 1 = 1 - x := by
  rcases hx1.lt_or_eq with hx1 | rfl
  · refine flightTime_horizontal (s := 1) (by simp) hy hy1 (by linarith) (Or.inr (by ring))
      fun t ht ht' => ⟨by linarith, by linarith⟩
  · rw [sub_self]
    exact flightTime_horizontal_eq_zero (s := 1) (by simp) fun t ht h => by linarith [h.2]

/-- From a point `x + iy` of the unit square with `0 ≤ x ≤ 1` and `0 < y < 1`, the free flight time
in the direction `−1` is `x`. -/
theorem flightTime_neg_one {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y < 1) :
    unitSquareTable.flightTime (x + y * I) (-1) = x := by
  rcases hx.lt_or_eq with hx | rfl
  · refine flightTime_horizontal (s := -1) (by simp) hy hy1 hx (Or.inl (by ring))
      fun t ht ht' => ⟨by linarith, by linarith⟩
  · exact flightTime_horizontal_eq_zero (s := -1) (by simp) fun t ht h => by linarith [h.1]

/-- **From the center in direction `1`, the free flight time is `1/2`.** -/
theorem flightTime_center_one : unitSquareTable.flightTime center 1 = 1 / 2 := by
  rw [center_eq, flightTime_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- From the center in direction `1`, the trajectory hits the frontier at `1 + i/2`. -/
theorem hitPoint_center_one : unitSquareTable.hitPoint center 1 = 1 + I / 2 := by
  rw [hitPoint_def, flightTime_center_one]
  push_cast
  ring

/-- The right side of the unit square, from `1` to `1 + i`, has direction `i`. -/
theorem coe_direction_squareSide_one : ((squareSide 1).direction : ℂ) = I := by
  simp [Side.coe_direction]

/-- The left side of the unit square, from `i` to `0`, has direction `−i`. -/
theorem coe_direction_squareSide_three : ((squareSide 3).direction : ℂ) = -I := by
  simp [Side.coe_direction]

/-- The point `1 + i/2` lies in the relative interior of the right side. -/
theorem one_add_I_div_two_mem_sideInterior :
    1 + I / 2 ∈ unitSquareTable.sideInterior (squareSide 1) := by
  rw [sideInterior_eq_openSegment, start_squareSide, finish_squareSide, openSegment_eq_image']
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [Fin.isValue, squarePolygon_one, show (1 + 1 : Fin 4) = 2 from rfl, squarePolygon_two,
    add_sub_cancel_left, real_smul]
  push_cast
  ring

/-- The point `i/2` lies in the relative interior of the left side. -/
theorem I_div_two_mem_sideInterior : I / 2 ∈ unitSquareTable.sideInterior (squareSide 3) := by
  rw [sideInterior_eq_openSegment, start_squareSide, finish_squareSide, openSegment_eq_image']
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [Fin.isValue, squarePolygon_three, show (3 + 1 : Fin 4) = 0 from rfl,
    squarePolygon_zero, zero_sub, real_smul]
  push_cast
  ring

/-- **The first collision state from the center in direction `1` is `(1 + i/2, −1)`.** -/
theorem collisionState_center_one :
    unitSquareTable.collisionState (center, 1) 1 = (1 + I / 2, -1) := by
  have h1 : (unitSquareTable.collisionState (center, 1) 1).1 = 1 + I / 2 := by
    rw [collisionState_one_fst]
    exact hitPoint_center_one
  have h1' := h1 ▸ one_add_I_div_two_mem_sideInterior
  refine Prod.ext h1 (Subtype.ext ?_)
  rw [collisionState_succ_snd_of_mem_sideInterior (n := 0) h1', collisionState_zero,
    Billiard.coe_directionReflection, Billiard.sideReflection_apply, coe_direction_squareSide_one]
  simp

end Trajectory

end TauCeti.Examples.UnitSquare
