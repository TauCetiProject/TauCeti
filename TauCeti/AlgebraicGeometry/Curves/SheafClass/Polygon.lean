/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.SheafClass
public import TauCeti.Order.HarderNarasimhan.ConcaveFunction

/-!
# The polygon of a Harder–Narasimhan type

Let `τ = (c₁, …, cₙ)` be a Harder–Narasimhan type: classes `cᵢ = (rᵢ, dᵢ)` with decreasing slopes,
as the quotients of the Harder–Narasimhan filtration of a coherent sheaf on a curve have them. Its
*polygon* is the graph of a concave function on `[0, r₁ + ⋯ + rₙ]`, with one segment of horizontal
length `rᵢ` and slope `dᵢ / rᵢ` for each class of positive rank. At most one class, the first, has
rank zero; it is the class of the torsion subsheaf, and the polygon starts at its degree
`τ.torsionDegree`. For types of torsion-free sheaves the polygon starts at `0`.

The *excess* of `τ` over a slope `t` is `∑ max (dᵢ - t rᵢ) 0`. The polygon and the excess determine
each other: the value of the polygon at `x` is the least value of `t x + τ.excess t`. This gives the
comparison of polygons used here: for two types of the same total rank, one polygon lies below the
other exactly when its excess over every slope is at most that of the other. The excess is easier to
compare for two sheaves, because it is the largest value of `deg G - t rk G` for the
subsheaves `G`; see `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isGreatest_excess_hnType`.

The polygon is the concave polygon `Multiset.hnPolygon` of the pairs `(rᵢ, dᵢ / rᵢ)`, raised by
the torsion degree.

## Main definitions

* `TauCeti.CurveSheafClass.HNType.polygon`: the polygon as a function on `ℚ`.
* `TauCeti.CurveSheafClass.HNType.excess`: the excess over a slope.

## Main results

* `TauCeti.CurveSheafClass.HNType.polygon_zero` and
  `TauCeti.CurveSheafClass.HNType.polygon_rank_total`: the endpoints of the polygon.
* `TauCeti.CurveSheafClass.HNType.isLeast_polygon`: the polygon in terms of the excess.
* `TauCeti.CurveSheafClass.HNType.concaveOn_polygon`: the polygon is concave.
* `TauCeti.CurveSheafClass.HNType.polygon_le_polygon_iff`: comparison of polygons by the excess.

## References

* S. S. Shatz, *The decomposition and specialization of algebraic families of vector bundles*,
  Compositio Math. 35 (1977), §§1–3.
-/

public section

namespace TauCeti.CurveSheafClass.HNType

variable {τ τ' : HNType}

/-- The *excess* of a Harder–Narasimhan type over a slope `t`: the sum of `max (d - t r) 0` over its
classes `(r, d)`. -/
def excess (τ : HNType) (t : ℚ) : ℚ :=
  (τ.classes.map fun c ↦ max (c.degree - t * c.rank) 0).sum

/-- The excess over `t` is the sum of `max (d - t r) 0` over the classes `(r, d)`. -/
theorem excess_def (τ : HNType) (t : ℚ) :
    τ.excess t = (τ.classes.map fun c ↦ max (c.degree - t * c.rank) 0).sum :=
  (rfl)

/-- The *torsion degree* of a Harder–Narasimhan type: the sum of the degrees of its classes of rank
zero. For the type of a coherent sheaf such a class is the class of the torsion subsheaf. -/
def torsionDegree (τ : HNType) : ℤ :=
  (τ.classes.map fun c ↦ if c.rank = 0 then c.degree else 0).sum

/-- The torsion degree is the sum of the degrees of the classes of rank zero. -/
theorem torsionDegree_def (τ : HNType) :
    τ.torsionDegree = (τ.classes.map fun c ↦ if c.rank = 0 then c.degree else 0).sum :=
  (rfl)

/-- The ranks and slopes `(r, d / r)` of the classes of a Harder–Narasimhan type. A class of rank
zero gives the pair `(0, 0)`, which does not contribute to the polygon of the pairs. -/
def pieces (τ : HNType) : Multiset (ℚ × ℚ) :=
  τ.classes.map fun c ↦ ((c.rank : ℚ), (c.degree / c.rank : ℚ))

/-- The pieces are the pairs `(r, d / r)` for the classes `(r, d)`. -/
theorem pieces_def (τ : HNType) :
    τ.pieces = τ.classes.map fun c ↦ ((c.rank : ℚ), (c.degree / c.rank : ℚ)) :=
  (rfl)

/-- The ranks of the pieces are nonnegative. -/
theorem fst_nonneg_of_mem_pieces {p : ℚ × ℚ} (hp : p ∈ τ.pieces) : 0 ≤ p.1 := by
  rw [pieces_def, Multiset.mem_coe, List.mem_map] at hp
  obtain ⟨c, -, rfl⟩ := hp
  exact Nat.cast_nonneg _

/-- The ranks of the pieces add up to the total rank. -/
@[simp]
theorem sum_fst_pieces (τ : HNType) : (τ.pieces.map Prod.fst).sum = τ.total.rank := by
  rw [pieces_def, total_def, rank_list_sum, Multiset.map_coe, Multiset.sum_coe, List.map_map,
    Nat.cast_list_sum, List.map_map]
  rfl

/-- The torsion degree and the degrees of the pieces add up to the total degree. -/
theorem torsionDegree_add_sum_mul_pieces (τ : HNType) :
    τ.torsionDegree + (τ.pieces.map fun p ↦ p.1 * p.2).sum = τ.total.degree := by
  rw [pieces_def, total_def, degree_list_sum, Multiset.map_coe, Multiset.sum_coe, List.map_map,
    torsionDegree_def, Int.cast_list_sum, Int.cast_list_sum, List.map_map, List.map_map,
    ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun c _ ↦ ?_)
  simp only [Function.comp_apply]
  split_ifs with h
  · simp [h]
  · have : (c.rank : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
    rw [mul_div_cancel₀ _ this, Int.cast_zero, zero_add]

/-- The excess is the excess of the pieces, raised by the torsion degree. -/
theorem excess_eq_torsionDegree_add (τ : HNType) (t : ℚ) :
    τ.excess t = τ.torsionDegree + τ.pieces.hnExcess t := by
  rw [excess_def, torsionDegree_def, pieces_def, Multiset.hnExcess_def, Multiset.map_coe,
    Multiset.sum_coe, List.map_map, Int.cast_list_sum, List.map_map, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun c hc ↦ ?_)
  simp only [Function.comp_apply]
  split_ifs with h
  · have := (τ.isNonzeroEffective c hc).degree_pos_of_rank_eq_zero h
    simp [h, this.le]
  · have : (c.rank : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_sub, mul_div_cancel₀ _ this, mul_zero,
      Int.cast_zero, zero_add, mul_comm t]

/-- The *Harder–Narasimhan polygon* of a type, as a function on `ℚ`: on the interval from `0` to the
total rank it starts at the torsion degree and has for each class `(r, d)` of positive rank a
segment of horizontal length `r` and slope `d / r`, in the order of decreasing slopes. Outside this
interval it is constant. -/
def polygon (τ : HNType) (x : ℚ) : ℚ :=
  τ.torsionDegree + τ.pieces.hnPolygon x

/-- The polygon is the concave polygon of the pieces, raised by the torsion degree. -/
theorem polygon_def (τ : HNType) (x : ℚ) :
    τ.polygon x = τ.torsionDegree + τ.pieces.hnPolygon x :=
  (rfl)

/-- The polygon starts at the torsion degree. -/
@[simp]
theorem polygon_zero (τ : HNType) : τ.polygon 0 = τ.torsionDegree := by
  rw [polygon_def, Multiset.hnPolygon_apply_zero fun _ ↦ fst_nonneg_of_mem_pieces, add_zero]

/-- The polygon ends at the total degree. -/
@[simp]
theorem polygon_rank_total (τ : HNType) : τ.polygon τ.total.rank = τ.total.degree := by
  rw [polygon_def, ← sum_fst_pieces, Multiset.hnPolygon_sum_fst fun _ ↦ fst_nonneg_of_mem_pieces,
    torsionDegree_add_sum_mul_pieces]

/-- **The polygon as a Legendre transform.** For `x` between `0` and the total rank, the value of
the polygon at `x` is the least value of `t x + τ.excess t`. -/
theorem isLeast_polygon (τ : HNType) {x : ℚ} (hx : 0 ≤ x) (hxτ : x ≤ τ.total.rank) :
    IsLeast (Set.range fun t ↦ t * x + τ.excess t) (τ.polygon x) := by
  rw [← sum_fst_pieces] at hxτ
  have h := (OrderIso.addLeft (τ.torsionDegree : ℚ)).monotone.map_isLeast
    (Multiset.isLeast_hnPolygon hx hxτ)
  rw [← Set.range_comp] at h
  simpa only [Function.comp_def, OrderIso.addLeft_apply, excess_eq_torsionDegree_add, polygon_def,
    add_left_comm] using h

/-- The polygon is concave between `0` and the total rank. -/
theorem concaveOn_polygon (τ : HNType) : ConcaveOn ℚ (Set.Icc 0 (τ.total.rank : ℚ)) τ.polygon := by
  rw [← sum_fst_pieces]
  exact (concaveOn_const _ (convex_Icc _ _)).add (Multiset.concaveOn_hnPolygon τ.pieces)

/-- **Comparison of polygons.** For two Harder–Narasimhan types of the same total rank, one polygon
lies on or below the other exactly when its excess over every slope is at most that of the other.
The total degrees and the torsion degrees may differ. -/
theorem polygon_le_polygon_iff (h : τ.total.rank = τ'.total.rank) :
    τ.polygon ≤ τ'.polygon ↔ τ.excess ≤ τ'.excess := by
  simpa only [Pi.le_def, polygon_def, excess_eq_torsionDegree_add] using
    Multiset.add_hnPolygon_le_add_hnPolygon_iff (fun _ ↦ fst_nonneg_of_mem_pieces)
      (by simp [h]) _ _

end TauCeti.CurveSheafClass.HNType
