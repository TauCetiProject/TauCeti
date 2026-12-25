/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Dynamics.Billiard.PolygonalTable.InteriorAngle
public import TauCeti.Dynamics.Billiard.PolygonalTable.ReflectionGroup

import Mathlib.Analysis.Complex.Angle

/-!
# Rational polygons through their interior angles

At a vertex of a polygonal table the direction of the boundary turns by `±α` plus an odd multiple
of `π`, where `α` is the interior angle there
(`TauCeti.PolygonalTable.exists_arg_sub_arg_eq_interiorAngle`). So the turning angle is a rational
multiple of `π` exactly when `α` is, and then the two rational numbers have the same denominator.
For the table bounded by a simple polygon this restates the angle criterion through the interior
angles: the reflection group is finite exactly when every interior angle is a rational multiple of
`π`, and for interior angles `α_v = π m_v / n_v` in lowest terms it is the dihedral group of order
`2N`, where `N` is the least common multiple of the `n_v`.

The interior angle at a vertex is the unoriented angle `θ` between the two sides there or
`2π - θ`, and these have the same denominator as well. So the order of the group can be computed
from the unoriented angles at the vertices, without deciding which of them are reflex.

For a table with holes the interior angles do not decide finiteness, since they do not see the angle
between the sides of a hole and the sides of the outer boundary; see
`TauCeti.PolygonalTable.finite_reflectionGroup_iff` for the criterion in that generality. One
implication remains: if the reflection group is finite, the interior angles are rational multiples
of `π`.

## Main results

* `TauCeti.PolygonalTable.exists_interiorAngle_eq_of_finite_reflectionGroup`: if the reflection
  group of a table, with or without holes, is finite, its interior angles are rational multiples of
  `π`.
* `TauCeti.PolygonalTable.finite_reflectionGroup_ofSimplePolygon_iff_interiorAngle`: **the angle
  criterion for simple polygons**.
* `TauCeti.PolygonalTable.natCard_reflectionGroup_ofSimplePolygon_of_interiorAngle` and
  `TauCeti.PolygonalTable.nonempty_mulEquiv_dihedralGroup_of_interiorAngle`: the reflection group
  of a simple polygon with interior angles `q_v π`, `q_v` rational, is the dihedral group of order
  `2N`, with `N` the least common multiple of the denominators of the `q_v`.
* `TauCeti.PolygonalTable.natCard_reflectionGroup_ofSimplePolygon_of_angle`: the same order from the
  unoriented angles at the vertices.
* `TauCeti.PolygonalTable.finite_reflectionGroup_ofSimplePolygon_toSimplePolygon_iff` and
  `TauCeti.PolygonalTable.natCard_reflectionGroup_ofSimplePolygon_toSimplePolygon`: the case of a
  triangle, in terms of its angles.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
* A. N. Zemlyakov, A. B. Katok, *Topological transitivity of billiards in polygons*, Mat. Zametki
  18 (1975), 291–300.
-/

public section

open Complex Real EuclideanGeometry

namespace TauCeti.PolygonalTable

/-! ### Turning angles and interior angles -/

/-- The difference of the arguments of `u` and `-w` is the angle between `u` and `w`, up to sign and
up to an odd multiple of `π`. -/
private theorem exists_arg_sub_arg_neg_eq {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ k : ℤ, arg u - arg (-w) = InnerProductGeometry.angle u w + (2 * k + 1) * π ∨
      arg u - arg (-w) = -InnerProductGeometry.angle u w + (2 * k + 1) * π := by
  have h : ((arg u - arg (-w) : ℝ) : Real.Angle) = ((arg (u / w) - π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, arg_neg_coe_angle hw, arg_div_coe_angle hu hw,
      sub_add_eq_sub_sub]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  refine ⟨k - 1, ?_⟩
  rw [angle_eq_abs_arg hu hw]
  push_cast
  rcases abs_choice (arg (u / w)) with h | h <;> rw [h]
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- **At a vertex of a table the boundary turns by the interior angle**, up to sign and up to an odd
multiple of `π`: here `s` is a side, starting at the vertex, and the argument of the previous side
is subtracted from its argument. -/
theorem exists_arg_sub_arg_eq_interiorAngle {T : PolygonalTable} (s : T.Side) :
    ∃ k : ℤ,
      arg (s.finish - s.start) -
          arg ((Side.next.symm s).finish - (Side.next.symm s).start) =
        T.interiorAngle s.start + (2 * k + 1) * π ∨
      arg (s.finish - s.start) -
          arg ((Side.next.symm s).finish - (Side.next.symm s).start) =
        -T.interiorAngle s.start + (2 * k + 1) * π := by
  have hu : s.finish - s.start ≠ 0 := sub_ne_zero.2 s.start_ne_finish.symm
  have hw : (Side.next.symm s).start - s.start ≠ 0 := by
    have h := (Side.next.symm s).start_ne_finish
    rw [Side.finish_symm_next] at h
    exact sub_ne_zero.2 h
  obtain ⟨k, hk⟩ := exists_arg_sub_arg_neg_eq hu hw
  rw [neg_sub] at hk
  rw [Side.finish_symm_next]
  rcases T.interiorAngle_start_eq_or s with h | h
  · exact ⟨k, by rwa [h]⟩
  · rcases hk with hk | hk
    · exact ⟨k + 1, .inr (by rw [hk, h]; push_cast; ring)⟩
    · exact ⟨k - 1, .inl (by rw [hk, h]; push_cast; ring)⟩

/-- If `t = ±α + (2k + 1) π` and `α = q π` with `q` rational, then `t` is a rational multiple of
`π` with the same denominator. -/
private theorem exists_rat_eq_and_den_eq {t α : ℝ} {k : ℤ}
    (h : t = α + (2 * k + 1) * π ∨ t = -α + (2 * k + 1) * π) {q : ℚ} (hα : α = q * π) :
    ∃ q' : ℚ, t = q' * π ∧ q'.den = q.den := by
  rcases h with h | h
  · refine ⟨q + (2 * k + 1 : ℤ), ?_, Rat.add_intCast_den _ _⟩
    rw [h, hα]
    push_cast
    ring
  · refine ⟨-q + (2 * k + 1 : ℤ), ?_, (Rat.add_intCast_den _ _).trans (Rat.neg_den q)⟩
    rw [h, hα]
    push_cast
    ring

/-- The relation `t = ±α + (2k + 1) π` is symmetric in `t` and `α`. -/
private theorem exists_eq_symm {t α : ℝ} {k : ℤ}
    (h : t = α + (2 * k + 1) * π ∨ t = -α + (2 * k + 1) * π) :
    ∃ l : ℤ, α = t + (2 * l + 1) * π ∨ α = -t + (2 * l + 1) * π := by
  rcases h with h | h
  · exact ⟨-k - 1, .inl (by rw [h]; push_cast; ring)⟩
  · exact ⟨k, .inr (by rw [h]; ring)⟩

/-- **If the reflection group of a table is finite, its interior angles are rational multiples of
`π`.** The table may have holes. The converse holds for the table bounded by a simple polygon
(`finite_reflectionGroup_ofSimplePolygon_iff_interiorAngle`) but not in general. At a point `v`
which is not a vertex the angle is `π` or `0`, whether or not the group is finite. -/
theorem exists_interiorAngle_eq_of_finite_reflectionGroup (T : PolygonalTable)
    [Finite T.reflectionGroup] (v : ℂ) : ∃ q : ℚ, T.interiorAngle v = q * π := by
  by_cases hvf : v ∈ frontier T.carrier
  swap
  · exact ⟨0, by rw [interiorAngle_eq_zero_of_notMem_frontier hvf, Rat.cast_zero, zero_mul]⟩
  by_cases hv : v ∈ T.vertexSet
  swap
  · obtain ⟨s, hs, -⟩ := T.existsUnique_mem_sideInterior hvf hv
    exact ⟨1, by rw [interiorAngle_eq_pi_of_mem_sideInterior hs, Rat.cast_one, one_mul]⟩
  obtain ⟨s, rfl⟩ := T.mem_vertexSet_iff.1 hv
  obtain ⟨q, hq⟩ := T.finite_reflectionGroup_iff.1 inferInstance s (Side.next.symm s)
  obtain ⟨k, hk⟩ := exists_arg_sub_arg_eq_interiorAngle s
  obtain ⟨l, hl⟩ := exists_eq_symm hk
  obtain ⟨q', hq', -⟩ := exists_rat_eq_and_den_eq hl hq
  exact ⟨q', hq'⟩

/-! ### Simple polygons -/

/-- At vertex `j + 1` of a simple polygon the edges `j` and `j + 1` turn by the interior angle, up
to sign and up to an odd multiple of `π`. -/
theorem exists_arg_sub_arg_eq_interiorAngle_ofSimplePolygon (p : SimplePolygon ℝ ℂ)
    (j : Fin p.numVertices) :
    ∃ k : ℤ,
      arg (p.toPolygon (finRotate _ (finRotate _ j)) - p.toPolygon (finRotate _ j)) -
          arg (p.toPolygon (finRotate _ j) - p.toPolygon j) =
        (ofSimplePolygon p).interiorAngle (p.toPolygon (finRotate _ j)) + (2 * k + 1) * π ∨
      arg (p.toPolygon (finRotate _ (finRotate _ j)) - p.toPolygon (finRotate _ j)) -
          arg (p.toPolygon (finRotate _ j) - p.toPolygon j) =
        -(ofSimplePolygon p).interiorAngle (p.toPolygon (finRotate _ j)) + (2 * k + 1) * π := by
  have h := exists_arg_sub_arg_eq_interiorAngle (ofSimplePolygonSideEquiv p (finRotate _ j))
  simpa only [Side.start_ofSimplePolygonSideEquiv, Side.finish_ofSimplePolygonSideEquiv,
    Side.symm_next_ofSimplePolygonSideEquiv, Equiv.symm_apply_apply] using h

/-- **The angle criterion for simple polygons.** The reflection group of the table bounded by a
simple polygon is finite exactly when every interior angle of the polygon is a rational multiple
of `π`. -/
theorem finite_reflectionGroup_ofSimplePolygon_iff_interiorAngle (p : SimplePolygon ℝ ℂ) :
    Finite (ofSimplePolygon p).reflectionGroup ↔ ∀ j : Fin p.numVertices, ∃ q : ℚ,
      (ofSimplePolygon p).interiorAngle (p.toPolygon j) = q * π := by
  rw [finite_reflectionGroup_ofSimplePolygon_iff,
    ← (finRotate p.numVertices).forall_congr_right (q := fun j ↦ ∃ q : ℚ,
      (ofSimplePolygon p).interiorAngle (p.toPolygon j) = q * π)]
  refine forall_congr' fun j ↦ ?_
  obtain ⟨k, hk⟩ := exists_arg_sub_arg_eq_interiorAngle_ofSimplePolygon p j
  obtain ⟨l, hl⟩ := exists_eq_symm hk
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨q', hq', -⟩ := exists_rat_eq_and_den_eq hl hq
    exact ⟨q', hq'⟩
  · rintro ⟨q, hq⟩
    obtain ⟨q', hq', -⟩ := exists_rat_eq_and_den_eq hk hq
    exact ⟨q', hq'⟩

/-- **The order of the reflection group of a simple polygon, by interior angles.** If the interior
angle at every vertex `j` of a simple polygon is `q_j π`, with `q_j` rational, then the reflection
group of the table bounded by the polygon has order `2N`, where `N` is the least common multiple of
the denominators of the `q_j`. -/
theorem natCard_reflectionGroup_ofSimplePolygon_of_interiorAngle (p : SimplePolygon ℝ ℂ)
    (q : Fin p.numVertices → ℚ)
    (hq : ∀ j, (ofSimplePolygon p).interiorAngle (p.toPolygon j) = q j * π) :
    Nat.card (ofSimplePolygon p).reflectionGroup = 2 * Finset.univ.lcm fun j ↦ (q j).den := by
  have h (j : Fin p.numVertices) : ∃ r : ℚ,
      arg (p.toPolygon (finRotate _ (finRotate _ j)) - p.toPolygon (finRotate _ j)) -
        arg (p.toPolygon (finRotate _ j) - p.toPolygon j) = r * π ∧
          r.den = (q (finRotate _ j)).den :=
    let ⟨_, hk⟩ := exists_arg_sub_arg_eq_interiorAngle_ofSimplePolygon p j
    exists_rat_eq_and_den_eq hk (hq _)
  choose r hr hrq using h
  rw [natCard_reflectionGroup_ofSimplePolygon p r hr]
  congr 1
  simp only [hrq]
  -- Rotating the index does not change the least common multiple.
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun j _ ↦ Finset.dvd_lcm (f := fun j ↦ (q j).den)
    (Finset.mem_univ _)) (Finset.lcm_dvd fun j _ ↦ ?_)
  have h := Finset.dvd_lcm (f := fun j ↦ (q (finRotate _ j)).den)
    (Finset.mem_univ ((finRotate p.numVertices).symm j))
  simpa only [Equiv.apply_symm_apply] using h

/-- **The reflection group of a rational simple polygon is dihedral.** If the interior angle at
every vertex `j` of a simple polygon is `q_j π`, with `q_j` rational, then the reflection group of
the table bounded by the polygon is the dihedral group of order `2N`, where `N` is the least common
multiple of the denominators of the `q_j`. -/
theorem nonempty_mulEquiv_dihedralGroup_of_interiorAngle (p : SimplePolygon ℝ ℂ)
    (q : Fin p.numVertices → ℚ)
    (hq : ∀ j, (ofSimplePolygon p).interiorAngle (p.toPolygon j) = q j * π) :
    Nonempty ((ofSimplePolygon p).reflectionGroup ≃*
      DihedralGroup (Finset.univ.lcm fun j ↦ (q j).den)) := by
  have hcard := natCard_reflectionGroup_ofSimplePolygon_of_interiorAngle p q hq
  have : Finite (ofSimplePolygon p).reflectionGroup :=
    (finite_reflectionGroup_ofSimplePolygon_iff_interiorAngle p).2 fun j ↦ ⟨q j, hq j⟩
  have hmem : TauCeti.Complex.conjReflection
      ((ofSimplePolygonSideEquiv p 0).direction ^ 2) ∈ (ofSimplePolygon p).reflectionGroup := by
    rw [← Billiard.sideReflection_eq_conjReflection_sq]
    exact sideReflection_mem_reflectionGroup _
  obtain ⟨e⟩ := TauCeti.Complex.nonempty_mulEquiv_dihedralGroup hmem
  have hN := Nat.card_congr e.toEquiv
  rw [hcard, DihedralGroup.nat_card] at hN
  rw [Nat.eq_of_mul_eq_mul_left two_pos hN]
  exact ⟨e⟩

/-- **The order of the reflection group from the unoriented angles.** If the angle between the two
sides at vertex `j + 1` of a simple polygon is `q_j π`, with `q_j` rational, then the reflection
group of the table bounded by the polygon has order `2N`, where `N` is the least common multiple of
the denominators of the `q_j`. The interior angle is `q_j π` or `(2 - q_j) π`, and it does not
matter which. -/
theorem natCard_reflectionGroup_ofSimplePolygon_of_angle (p : SimplePolygon ℝ ℂ)
    (q : Fin p.numVertices → ℚ)
    (hq : ∀ j, ∠ (p.toPolygon j) (p.toPolygon (finRotate _ j))
      (p.toPolygon (finRotate _ (finRotate _ j))) = q j * π) :
    Nat.card (ofSimplePolygon p).reflectionGroup = 2 * Finset.univ.lcm fun j ↦ (q j).den := by
  have h (j : Fin p.numVertices) : ∃ r : ℚ,
      arg (p.toPolygon (finRotate _ (finRotate _ j)) - p.toPolygon (finRotate _ j)) -
        arg (p.toPolygon (finRotate _ j) - p.toPolygon j) = r * π ∧ r.den = (q j).den := by
    have hne := p.isSimple.hasNondegenerateEdges
    obtain ⟨k, hk⟩ := exists_arg_sub_arg_neg_eq (sub_ne_zero.2 (hne (finRotate _ j)).symm)
      (sub_ne_zero.2 (hne j))
    rw [neg_sub] at hk
    refine exists_rat_eq_and_den_eq hk ?_
    rw [InnerProductGeometry.angle_comm]
    exact hq j
  choose r hr hrq using h
  rw [natCard_reflectionGroup_ofSimplePolygon p r hr]
  simp only [hrq]

/-! ### Triangles -/

/-- The reflection group of a triangle is finite exactly when its three angles are rational
multiples of `π`. -/
theorem finite_reflectionGroup_ofSimplePolygon_toSimplePolygon_iff (t : Affine.Triangle ℝ ℂ) :
    Finite (ofSimplePolygon t.toSimplePolygon).reflectionGroup ↔ ∀ i : Fin 3, ∃ q : ℚ,
      ∠ (t.points (i + 1)) (t.points i) (t.points (i + 2)) = q * π :=
  (finite_reflectionGroup_ofSimplePolygon_iff_interiorAngle t.toSimplePolygon).trans <|
    forall_congr' fun i ↦ exists_congr fun _ ↦
      (interiorAngle_ofSimplePolygon_toSimplePolygon t i).congr_left

/-- The reflection group of a triangle with angles `q_i π`, `q_i` rational, has order `2N`, with `N`
the least common multiple of the denominators of the `q_i`. -/
theorem natCard_reflectionGroup_ofSimplePolygon_toSimplePolygon (t : Affine.Triangle ℝ ℂ)
    (q : Fin 3 → ℚ)
    (hq : ∀ i, ∠ (t.points (i + 1)) (t.points i) (t.points (i + 2)) = q i * π) :
    Nat.card (ofSimplePolygon t.toSimplePolygon).reflectionGroup =
      2 * Finset.univ.lcm fun i ↦ (q i).den :=
  natCard_reflectionGroup_ofSimplePolygon_of_interiorAngle t.toSimplePolygon q fun i ↦
    (interiorAngle_ofSimplePolygon_toSimplePolygon t i).trans (hq i)

end TauCeti.PolygonalTable
