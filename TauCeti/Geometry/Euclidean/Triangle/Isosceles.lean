/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Topology.MetricSpace.Similarity
public import TauCeti.LinearAlgebra.AffineSpace.Triangle.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Isosceles triangles

An apex is a vertex from which the other two vertices are equidistant. Keeping its
index explicit lets us talk about the apex angle even when the triangle is equilateral,
as in the classification by apex angle of Chen, Gui and Yao, *Uniqueness of critical
points of the second Neumann eigenfunctions on triangles*, §1.1.

* `Affine.Triangle.isoscelesAt_iff_dist_eq` tests any choice of base ordering.
* `Affine.Triangle.equilateral_iff_isoscelesAt_and_isoscelesAt` detects nonunique apexes.
* `Affine.Triangle.isoscelesAt_iff_median_le_perpBisector` identifies the axis of symmetry.
  In higher dimensions the median is a line in the reflecting hyperplane.
-/

public section

open AffineSubspace EuclideanGeometry

namespace Affine.Triangle

variable {i j k : Fin 3}

section Metric

variable {R V P : Type*} [Ring R] [SeminormedAddCommGroup V] [PseudoMetricSpace P]
  [Module R V] [NormedAddTorsor V P]

/-- The two legs from vertex `i` have equal length. -/
def IsoscelesAt (t : Triangle R P) (i : Fin 3) : Prop :=
  ∀ ⦃j k⦄, i ≠ j → i ≠ k → dist (t.points i) (t.points j) = dist (t.points i) (t.points k)

/-- An isosceles triangle has at least one apex. This includes equilateral triangles. -/
def Isosceles (t : Triangle R P) : Prop :=
  ∃ i, t.IsoscelesAt i

variable {t : Triangle R P}

lemma isosceles_iff_exists_isoscelesAt : t.Isosceles ↔ ∃ i, t.IsoscelesAt i := (Iff.rfl)

lemma IsoscelesAt.dist_eq (h : t.IsoscelesAt i) (hij : i ≠ j) (hik : i ≠ k) :
    dist (t.points i) (t.points j) = dist (t.points i) (t.points k) :=
  h hij hik

/-- It suffices to compare the legs in either order. -/
lemma isoscelesAt_iff_dist_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.IsoscelesAt i ↔ dist (t.points i) (t.points j) = dist (t.points i) (t.points k) := by
  refine ⟨fun h ↦ h.dist_eq hij hik, fun h a b ha hb ↦ ?_⟩
  have cases : ∀ x : Fin 3, i ≠ x → x = j ∨ x = k := by omega
  rcases cases a ha with rfl | rfl <;> rcases cases b hb with rfl | rfl <;>
    first | rfl | exact h | exact h.symm

/-- The existence of an apex is precisely the failure of Mathlib's scalene condition. -/
lemma isosceles_iff_not_scalene : t.Isosceles ↔ ¬t.Scalene := by
  rw [isosceles_iff_exists_isoscelesAt, Fin.exists_fin_succ, Fin.exists_fin_two,
    scalene_iff_dist_ne_and_dist_ne_and_dist_ne]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [show (0 : Fin 2).succ = 1 by decide, show (1 : Fin 2).succ = 2 by decide]
  rw [isoscelesAt_iff_dist_eq h01 h02 h12, isoscelesAt_iff_dist_eq h01.symm h12 h02,
    isoscelesAt_iff_dist_eq h02.symm h12.symm h01]
  simp only [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2)]
  tauto

/-- Every vertex of an equilateral triangle is an apex. -/
lemma _root_.Affine.Simplex.Equilateral.isoscelesAt (h : t.Equilateral) (i : Fin 3) :
    t.IsoscelesAt i :=
  fun _ _ hij hik ↦ h.dist_eq hij hik

/-- Two specified distinct vertices are both apexes exactly in the equilateral case. -/
lemma equilateral_iff_isoscelesAt_and_isoscelesAt (hij : i ≠ j) :
    t.Equilateral ↔ t.IsoscelesAt i ∧ t.IsoscelesAt j := by
  refine ⟨fun h ↦ ⟨h.isoscelesAt i, h.isoscelesAt j⟩, fun ⟨hi, hj⟩ ↦ ?_⟩
  obtain ⟨k, hik, hjk⟩ :=
    (by decide : ∀ a b : Fin 3, ∃ c, a ≠ c ∧ b ≠ c) i j
  rw [equilateral_iff_dist_eq_and_dist_eq hij hik hjk]
  exact ⟨hi.dist_eq hij hik, (dist_comm _ _).trans (hj.dist_eq hij.symm hjk)⟩

/-- A non-equilateral isosceles triangle has a unique apex. -/
lemma Isosceles.existsUnique_isoscelesAt (h : t.Isosceles) (hne : ¬t.Equilateral) :
    ∃! i, t.IsoscelesAt i := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi, fun j hj ↦ by
    by_contra hji
    exact hne ((equilateral_iff_isoscelesAt_and_isoscelesAt hji).mpr ⟨hj, hi⟩)⟩

/-- Relabelling transports the apex along the same permutation. -/
@[simp] lemma isoscelesAt_reindex_iff (e : Equiv.Perm (Fin 3)) :
    IsoscelesAt (t.reindex e) i ↔ t.IsoscelesAt (e.symm i) := by
  constructor
  · intro h j k hj hk
    have hj' : i ≠ e j := fun he ↦ hj (e.symm_apply_eq.mpr he)
    have hk' : i ≠ e k := fun he ↦ hk (e.symm_apply_eq.mpr he)
    simpa using h.dist_eq hj' hk'
  · intro h j k hj hk
    simpa using h.dist_eq (e.symm.injective.ne hj) (e.symm.injective.ne hk)

@[simp] lemma isosceles_reindex_iff (e : Equiv.Perm (Fin 3)) :
    Isosceles (t.reindex e) ↔ t.Isosceles := by
  simp only [isosceles_iff_exists_isoscelesAt, isoscelesAt_reindex_iff, e.symm.exists_congr_right]

variable {S W Q : Type*} [Ring S] [SeminormedAddCommGroup W] [PseudoMetricSpace Q]
  [Module S W] [NormedAddTorsor W Q] {u : Triangle S Q}

/-- Similar vertex families have the same apex indices. -/
lemma isoscelesAt_iff_of_similar (h : Similar t.points u.points) :
    t.IsoscelesAt i ↔ u.IsoscelesAt i := by
  obtain ⟨r, hr, hd⟩ := h.exists_pos_dist_eq
  simp only [IsoscelesAt, hd, mul_right_inj' hr.ne']

lemma isosceles_iff_of_similar (h : Similar t.points u.points) :
    t.Isosceles ↔ u.Isosceles :=
  exists_congr fun _ ↦ isoscelesAt_iff_of_similar h

end Metric

section Euclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] {t : Triangle ℝ P}

/-- The two base angles are equal. -/
lemma IsoscelesAt.angle_eq (h : t.IsoscelesAt i) (hij : i ≠ j) (hik : i ≠ k) :
    ∠ (t.points i) (t.points j) (t.points k) = ∠ (t.points i) (t.points k) (t.points j) :=
  angle_eq_angle_of_dist_eq (h.dist_eq hij hik)

/-- The median from the apex lies in the perpendicular bisector of the base, and
this property characterizes an apex. -/
lemma isoscelesAt_iff_median_le_perpBisector (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.IsoscelesAt i ↔ t.median i ≤ perpBisector (t.points j) (t.points k) := by
  rw [isoscelesAt_iff_dist_eq hij hik hjk, ← mem_perpBisector_iff_dist_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h (t.point_mem_median i)⟩
  apply affineSpan_pair_le_of_mem_of_mem h
  rw [faceOppositeCentroid_eq_midpoint hij hik hjk]
  exact midpoint_mem_perpBisector _ _

/-- Reflection in the base bisector acts on the vertices by exchanging the base
indices, fixing the apex. -/
lemma IsoscelesAt.reflection_points (h : t.IsoscelesAt i)
    (hij : i ≠ j) (hik : i ≠ k) (a : Fin 3) :
    reflection (perpBisector (t.points j) (t.points k)) (t.points a) =
      t.points (Equiv.swap j k a) := by
  by_cases hjk : j = k
  · subst k
    simp [reflection_eq_self_iff]
  rcases (by omega : a = i ∨ a = j ∨ a = k) with rfl | rfl | rfl
  · rw [Equiv.swap_apply_of_ne_of_ne hij hik, reflection_eq_self_iff,
      mem_perpBisector_iff_dist_eq]
    exact h.dist_eq hij hik
  · simp
  · simp

end Euclidean

open Complex

-- Both examples have a horizontal base on the real axis.
private lemma example_vertices_independent :
    AffineIndependent ℝ ![(0 : ℂ), 2, 1 + 3 * I] ∧
    AffineIndependent ℝ ![(0 : ℂ), 3, 4 * I] := by
  have aux (x z : ℂ) (hx : x ≠ 0) (hr : x.im = 0) (hz : z.im ≠ 0) :
      AffineIndependent ℝ ![0, x, z] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro h
    have hm : z ∈ line[ℝ, (0 : ℂ), x] :=
      h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hx.symm
    obtain ⟨r, he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
    apply hz
    rw [← he]
    simp [AffineMap.lineMap_apply, hr]
  constructor <;> apply aux <;> norm_num

-- The triangle with base [0, 2] and apex 1 + 3i. Its median is the vertical line x = 1.
example : ∃ t : Triangle ℝ ℂ, t.points = ![0, 2, 1 + 3 * I] ∧ t.IsoscelesAt 2 ∧
    dist (t.points 2) (t.points 0) = Real.sqrt 10 ∧
    dist (t.points 2) (t.points 1) = Real.sqrt 10 ∧
    midpoint ℝ (t.points 0) (t.points 1) = 1 ∧
    (∀ z : ℂ, z ∈ t.median 2 ↔ z.re = 1) ∧
    ∀ a, 2 - star (t.points a) = t.points (Equiv.swap 0 1 a) := by
  let t : Triangle ℝ ℂ := ⟨_, example_vertices_independent.1⟩
  have hp : t.points = ![0, 2, 1 + 3 * I] := rfl
  have hd : dist (t.points 2) (t.points 0) = Real.sqrt 10 ∧
      dist (t.points 2) (t.points 1) = Real.sqrt 10 := by
    norm_num [hp, dist_eq_norm, Complex.norm_def, normSq_apply]
  have hm : midpoint ℝ (t.points 0) (t.points 1) = 1 := by
    norm_num [hp, midpoint_eq_smul_add, invOf_eq_inv, Complex.real_smul]
  refine ⟨t, hp, (isoscelesAt_iff_dist_eq (by decide : (2 : Fin 3) ≠ 0)
    (by decide : (2 : Fin 3) ≠ 1) (by decide)).mpr (hd.1.trans hd.2.symm),
    hd.1, hd.2, hm, ?_, ?_⟩
  · intro z
    unfold Simplex.median
    rw [faceOppositeCentroid_eq_midpoint (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide), hm, hp,
      mem_affineSpan_pair_iff_exists_lineMap_rev_eq]
    constructor
    · rintro ⟨r, rfl⟩
      simp [AffineMap.lineMap_apply]
    · intro hz
      refine ⟨z.im / 3, ?_⟩
      apply Complex.ext <;> simp [AffineMap.lineMap_apply, hz]
  · intro a
    fin_cases a <;> norm_num [hp, Equiv.swap_apply_def, Complex.ext_iff]

-- The 3-4-5 triangle has no apex.
example : ∃ t : Triangle ℝ ℂ, t.points = ![0, 3, 4 * I] ∧ ¬t.Isosceles := by
  let t : Triangle ℝ ℂ := ⟨_, example_vertices_independent.2⟩
  have hp : t.points = ![0, 3, 4 * I] := rfl
  refine ⟨t, hp, ?_⟩
  rw [isosceles_iff_not_scalene, not_not, scalene_iff_dist_ne_and_dist_ne_and_dist_ne]
  have h25 : Real.sqrt 25 = 5 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  norm_num [hp, dist_eq_norm, Complex.norm_def, normSq_apply, h25]

end Affine.Triangle
