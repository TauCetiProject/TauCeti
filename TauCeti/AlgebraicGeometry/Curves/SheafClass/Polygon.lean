/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.SheafClass
public import TauCeti.Order.HarderNarasimhan.ConcaveFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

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
* `TauCeti.CurveSheafClass.HNType.polygon_rank_sum_add` and
  `TauCeti.CurveSheafClass.HNType.polygon_rank_sum`: the segments and the vertices of the polygon.
* `TauCeti.CurveSheafClass.HNType.torsionDegree_eq_zero_iff`: the polygon starts at `0` exactly when
  no class has rank zero.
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

/-- The pieces are the pairs `(r, d / r)` for the classes `(r, d)`. -/
@[simp]
theorem mem_pieces_iff {p : ℚ × ℚ} :
    p ∈ τ.pieces ↔ ∃ c ∈ τ.classes, ((c.rank : ℚ), (c.degree / c.rank : ℚ)) = p := by
  rw [pieces_def, Multiset.mem_coe, List.mem_map]

/-- The ranks of the pieces are nonnegative. -/
theorem fst_nonneg_of_mem_pieces {p : ℚ × ℚ} (hp : p ∈ τ.pieces) : 0 ≤ p.1 := by
  obtain ⟨c, -, rfl⟩ := mem_pieces_iff.1 hp
  exact Nat.cast_nonneg _

/-- A sum over the pieces is a sum over the classes. -/
private lemma sum_map_pieces (τ : HNType) (g : ℚ × ℚ → ℚ) :
    (τ.pieces.map g).sum = (τ.classes.map fun c ↦ g (c.rank, c.degree / c.rank)).sum := by
  rw [pieces_def, Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def]

/-- The defining sum of the torsion degree, in `ℚ`. -/
private lemma cast_torsionDegree (τ : HNType) :
    (τ.torsionDegree : ℚ) =
      (τ.classes.map fun c ↦ if c.rank = 0 then (c.degree : ℚ) else 0).sum := by
  simp only [torsionDegree_def, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_ite,
    Int.cast_zero]

/-- The sum of `d - t r` over a list of classes `(r, d)` is its value at the sum of the list. -/
private lemma sum_map_degree_sub (l : List CurveSheafClass) (t : ℚ) :
    (l.map fun c ↦ (c.degree - t * c.rank : ℚ)).sum = l.sum.degree - t * l.sum.rank := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, ih, degree_add, rank_add, Int.cast_add, Nat.cast_add]
    ring

private lemma nonneg_of_mem_map_ite_rank {d : ℤ}
    (hd : d ∈ τ.classes.map fun c ↦ if c.rank = 0 then c.degree else 0) : 0 ≤ d := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  split_ifs with h
  · exact ((τ.isNonzeroEffective c hc).degree_pos_of_rank_eq_zero h).le
  · exact le_rfl

/-- The torsion degree is nonnegative. -/
theorem torsionDegree_nonneg (τ : HNType) : 0 ≤ τ.torsionDegree := by
  rw [torsionDegree_def]
  exact List.sum_nonneg fun _ ↦ nonneg_of_mem_map_ite_rank

/-- The torsion degree is zero exactly when no class has rank zero, as for the type of a
torsion-free sheaf. In that case the polygon starts at `0`. -/
theorem torsionDegree_eq_zero_iff : τ.torsionDegree = 0 ↔ ∀ c ∈ τ.classes, c.rank ≠ 0 := by
  rw [torsionDegree_def]
  refine ⟨fun h c hc h0 ↦ ?_, fun h ↦
    List.sum_eq_zero (List.forall_mem_map.2 fun c hc ↦ ite_eq_right (h c hc))⟩
  have h' := List.all_zero_of_le_zero_le_of_sum_eq_zero (fun _ ↦ nonneg_of_mem_map_ite_rank) h
    (List.mem_map_of_mem hc)
  rw [ite_eq_left h0] at h'
  exact ((τ.isNonzeroEffective c hc).degree_pos_of_rank_eq_zero h0).ne' h'

/-- The ranks of the pieces add up to the total rank. -/
@[simp]
theorem sum_fst_pieces (τ : HNType) : (τ.pieces.map Prod.fst).sum = τ.total.rank := by
  rw [sum_map_pieces, total_def, rank_list_sum, Nat.cast_list_sum, List.map_map, Function.comp_def]

/-- The torsion degree and the degrees of the pieces add up to the total degree. -/
theorem torsionDegree_add_sum_mul_pieces (τ : HNType) :
    τ.torsionDegree + (τ.pieces.map fun p ↦ p.1 * p.2).sum = τ.total.degree := by
  have h := sum_map_degree_sub τ.classes 0
  simp only [zero_mul, sub_zero] at h
  rw [cast_torsionDegree, sum_map_pieces, ← List.sum_map_add, total_def, ← h]
  refine congrArg _ (List.map_congr_left fun c _ ↦ ?_)
  split_ifs with h
  · simp [h]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h), zero_add]

/-- The excess is the excess of the pieces, raised by the torsion degree. -/
theorem excess_eq_torsionDegree_add (τ : HNType) (t : ℚ) :
    τ.excess t = τ.torsionDegree + τ.pieces.hnExcess t := by
  rw [excess_def, cast_torsionDegree, Multiset.hnExcess_def, sum_map_pieces, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun c hc ↦ ?_)
  split_ifs with h
  · have := (τ.isNonzeroEffective c hc).degree_pos_of_rank_eq_zero h
    simp [h, this.le]
  · rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_sub,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h), mul_zero, zero_add, mul_comm t]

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

/-- To the left of `0` the polygon is constant, equal to the torsion degree. -/
theorem polygon_of_nonpos (τ : HNType) {x : ℚ} (hx : x ≤ 0) : τ.polygon x = τ.torsionDegree := by
  rw [polygon_def, Multiset.hnPolygon_eq_zero_of_nonpos (fun _ ↦ fst_nonneg_of_mem_pieces) hx,
    add_zero]

/-- To the right of the total rank the polygon is constant, equal to the total degree. -/
theorem polygon_of_rank_total_le (τ : HNType) {x : ℚ} (hx : τ.total.rank ≤ x) :
    τ.polygon x = τ.total.degree := by
  rw [← sum_fst_pieces] at hx
  rw [polygon_def, Multiset.hnPolygon_of_sum_fst_le (fun _ ↦ fst_nonneg_of_mem_pieces) hx,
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

/-- If the slopes of the classes in an initial part `l₁` are at least `t` and the others at most
`t`, only `l₁` contributes to the excess over `t`. -/
private lemma excess_eq_of_classes_eq_append {l₁ l₂ : List CurveSheafClass}
    (h : τ.classes = l₁ ++ l₂) {t : ℚ} (h₁ : ∀ a ∈ l₁, (t : WithTop ℚ) ≤ a.slope)
    (h₂ : ∀ a ∈ l₂, a.slope ≤ t) : τ.excess t = l₁.sum.degree - t * l₁.sum.rank := by
  have e₁ : l₁.map (fun a ↦ max (a.degree - t * a.rank : ℚ) 0) =
      l₁.map fun a ↦ (a.degree - t * a.rank : ℚ) :=
    List.map_congr_left fun a ha ↦ max_eq_left (sub_nonneg.2
      ((τ.isNonzeroEffective a (h ▸ List.mem_append_left _ ha)).coe_le_slope_iff.1 (h₁ a ha)))
  have e₂ : (l₂.map fun a ↦ max (a.degree - t * a.rank : ℚ) 0).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun a ha ↦
      max_eq_right (sub_nonpos.2 (slope_le_coe_iff.1 (h₂ a ha)).2))
  rw [excess_def, h, List.map_append, List.sum_append, e₁, e₂, sum_map_degree_sub, add_zero]

/-- The value of `deg - t rk` on the classes before `c`, plus its positive part at `c`, is at most
the excess. -/
private lemma add_max_le_excess {l₁ l₂ : List CurveSheafClass} {c : CurveSheafClass}
    (h : τ.classes = l₁ ++ c :: l₂) (t : ℚ) :
    l₁.sum.degree - t * l₁.sum.rank + max (c.degree - t * c.rank : ℚ) 0 ≤ τ.excess t := by
  rw [excess_def, h, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    ← sum_map_degree_sub]
  exact add_le_add (List.sum_le_sum fun a _ ↦ le_max_left _ _) (le_add_of_nonneg_right
    (List.sum_nonneg (List.forall_mem_map.2 fun a _ ↦ le_max_right _ _)))

/-- **The segments of the polygon.** For a class `c` of positive rank, with the classes `l₁` before
it, the polygon is linear of slope `deg c / rk c` on the interval of length `rk c` which starts at
the total rank of `l₁`. Its value there is the total degree of `l₁`. -/
theorem polygon_rank_sum_add {l₁ l₂ : List CurveSheafClass} {c : CurveSheafClass}
    (h : τ.classes = l₁ ++ c :: l₂) (hc : c.rank ≠ 0) {x : ℚ} (hx : 0 ≤ x) (hxc : x ≤ c.rank) :
    τ.polygon (l₁.sum.rank + x) = l₁.sum.degree + x * (c.degree / c.rank) := by
  have hc' : (0 : ℚ) < c.rank := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
  have hpw := τ.pairwise_slope_lt
  rw [h, List.pairwise_append, List.pairwise_cons] at hpw
  refine (τ.isLeast_polygon (by positivity) ?_).unique ⟨⟨c.degree / c.rank, ?_⟩, ?_⟩
  · rw [total_def, h, List.sum_append, List.sum_cons, rank_add, rank_add, Nat.cast_add,
      Nat.cast_add]
    linarith [(l₂.sum.rank.cast_nonneg : (0 : ℚ) ≤ _)]
  · dsimp only
    rw [excess_eq_of_classes_eq_append h]
    · ring
    · rw [← slope_of_rank_ne_zero hc]
      exact fun a ha ↦ (hpw.2.2 a ha c List.mem_cons_self).le
    · rw [← slope_of_rank_ne_zero hc]
      exact List.forall_mem_cons.2 ⟨le_rfl, fun a ha ↦ (hpw.2.1.1 a ha).le⟩
  · rintro _ ⟨t, rfl⟩
    have h₁ : x * (c.degree / c.rank) - t * x ≤ max (c.degree - t * c.rank : ℚ) 0 := by
      calc x * (c.degree / c.rank) - t * x
          = x / c.rank * (c.degree - t * c.rank) := by field_simp
        _ ≤ x / c.rank * max (c.degree - t * c.rank : ℚ) 0 := by gcongr; exact le_max_left _ _
        _ ≤ max (c.degree - t * c.rank : ℚ) 0 :=
          mul_le_of_le_one_left (le_max_right _ _) ((div_le_one hc').2 hxc)
    dsimp only
    linarith [add_max_le_excess h t]

/-- **The vertices of the polygon.** If `l₁` is an initial part of the list of classes which
contains the class of rank zero, if there is one, then the polygon passes through the point `(rk l₁,
deg l₁)`, where `rk l₁` and `deg l₁` are the total rank and degree of `l₁`. -/
theorem polygon_rank_sum {l₁ l₂ : List CurveSheafClass} (h : τ.classes = l₁ ++ l₂)
    (h₂ : ∀ c ∈ l₂, c.rank ≠ 0) : τ.polygon l₁.sum.rank = l₁.sum.degree := by
  cases l₂ with
  | nil =>
    rw [List.append_nil] at h
    rw [← h, ← total_def, polygon_rank_total]
  | cons c l₂ =>
    simpa using polygon_rank_sum_add h (h₂ c List.mem_cons_self) le_rfl (Nat.cast_nonneg _)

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
