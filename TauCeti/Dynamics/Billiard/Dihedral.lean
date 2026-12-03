/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DihedralIsometry
public import TauCeti.Dynamics.Billiard.ReflectionGroup
public import TauCeti.Dynamics.Billiard.Wedge
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# The dihedral group of the wedge of angle `π/n`

The wedge `TauCeti.Billiard.wedge (π / n)` has its sides on the lines through `1` and `e^{iπ/n}`.
The side reflections in these lines are the reflections `sr 0` and `sr (-1)` of
`DihedralGroup n` acting on the plane through `TauCeti.Complex.dihedralIsometry n`, and the
reflection group of the two side directions is the image of this action, isomorphic to
`DihedralGroup n`. The reflections of the group are the side reflections in the `n` directions
at angles `-πk/n`, `π/n` apart. The wedge is a strict fundamental domain of the action: every
point of the plane is equivalent to exactly one point of the wedge.

This is the local model of a vertex of angle `π/n` of a polygonal billiard table, whose two sides
generate a dihedral subgroup of order `2n` of the reflection group of the table.

## Main results

* `TauCeti.Billiard.dihedralIsometry_sr_intCast`: `sr k` acts as the side reflection in the
  direction at angle `-πk/n`.
* `TauCeti.Billiard.range_dihedralIsometry`: the image of `DihedralGroup n` is the reflection
  group of the directions `1` and `e^{iπ/n}`, and
  `TauCeti.Billiard.dihedralGroupMulEquivReflectionGroup` is the resulting isomorphism.
* `TauCeti.Billiard.exists_dihedralGroup_smul_mem_wedge` and
  `TauCeti.Billiard.eq_of_dihedralGroup_smul_eq_of_mem_wedge`: the wedge of angle `π/n` is a
  strict fundamental domain for `DihedralGroup n` acting on the plane.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/

public section

noncomputable section

open Complex DihedralGroup Set TauCeti.Complex

namespace TauCeti.Billiard

variable {n : ℕ} [NeZero n]

/-- The reflection `sr k` of `DihedralGroup n` acts on the plane as the side reflection in the
direction at angle `-πk/n`. -/
theorem dihedralIsometry_sr_intCast (k : ℤ) :
    dihedralIsometry n (sr (k : ZMod n)) = sideReflection (Circle.exp (-(k * Real.pi / n))) := by
  rw [dihedralIsometry_sr, sideReflection_eq_conjReflection_sq, ← Int.cast_neg, toCircle_intCast,
    ← Circle.exp_natCast_mul]
  congr 1
  push_cast
  ring_nf

/-- The reflection `sr 0` acts as the side reflection in the side of the wedge through `1`. -/
theorem dihedralIsometry_sr_zero : dihedralIsometry n (sr 0) = sideReflection 1 := by
  rw [dihedralIsometry_sr, sideReflection_eq_conjReflection_sq, neg_zero,
    AddChar.map_zero_eq_one, one_pow]

/-- The reflection `sr (-1)` acts as the side reflection in the side of the wedge through
`e^{iπ/n}`. -/
theorem dihedralIsometry_sr_neg_one :
    dihedralIsometry n (sr (-1)) = sideReflection (Circle.exp (Real.pi / n)) := by
  rw [dihedralIsometry_sr, sideReflection_eq_conjReflection_sq, neg_neg, ← Int.cast_one,
    toCircle_intCast, ← Circle.exp_natCast_mul]
  congr 1
  push_cast
  ring_nf

/-- **The reflection group of the wedge of angle `π/n`.** The image of `DihedralGroup n` in the
linear isometries of the plane is the reflection group of the directions `1` and `e^{iπ/n}` of the
sides of the wedge. -/
theorem range_dihedralIsometry :
    (dihedralIsometry n).range = reflectionGroup {1, Circle.exp (Real.pi / n)} := by
  have h1 : sideReflection 1 ∈ reflectionGroup {1, Circle.exp (Real.pi / n)} :=
    sideReflection_mem_reflectionGroup (mem_insert _ _)
  have he : sideReflection (Circle.exp (Real.pi / n)) ∈
      reflectionGroup {1, Circle.exp (Real.pi / n)} :=
    sideReflection_mem_reflectionGroup (mem_insert_of_mem _ rfl)
  refine le_antisymm ?_ (reflectionGroup_le_iff.2 ?_)
  · rw [MonoidHom.range_eq_map, ← closure_dihedralSr_zero_one, MonoidHom.map_closure,
      Subgroup.closure_le, image_pair, insert_subset_iff, singleton_subset_iff, SetLike.mem_coe,
      SetLike.mem_coe, dihedralIsometry_sr_zero,
      show (sr 1 : DihedralGroup n) = sr 0 * sr (-1) * sr 0 by simp [sr_mul_sr, r_mul_sr],
      map_mul, map_mul, dihedralIsometry_sr_zero, dihedralIsometry_sr_neg_one]
    exact ⟨h1, mul_mem (mul_mem h1 he) h1⟩
  · rintro d (rfl | rfl)
    · exact ⟨sr 0, dihedralIsometry_sr_zero⟩
    · exact ⟨sr (-1), dihedralIsometry_sr_neg_one⟩

variable (n) in
/-- **The reflection group of the wedge of angle `π/n` is dihedral.** The isomorphism from
`DihedralGroup n` given by its action on the plane. -/
def dihedralGroupMulEquivReflectionGroup :
    DihedralGroup n ≃* reflectionGroup {1, Circle.exp (Real.pi / n)} :=
  (MonoidHom.ofInjective dihedralIsometry_injective).trans
    (MulEquiv.subgroupCongr range_dihedralIsometry)

@[simp]
theorem coe_dihedralGroupMulEquivReflectionGroup_apply (g : DihedralGroup n) :
    (dihedralGroupMulEquivReflectionGroup n g : ℂ ≃ₗᵢ[ℝ] ℂ) = dihedralIsometry n g :=
  (rfl)

/-! ### The wedge is a fundamental domain -/

/-- **The wedge of angle `π/n` meets every orbit.** Every point of the plane is equivalent under
`DihedralGroup n` to a point of the wedge of angle `π/n`. -/
theorem exists_dihedralGroup_smul_mem_wedge (z : ℂ) :
    ∃ g : DihedralGroup n, g • z ∈ wedge (Real.pi / n) := by
  obtain ⟨g, t, ht, hg⟩ := exists_dihedralGroup_smul_eq_exp (n := n) (Circle.exp (arg z))
  refine ⟨g, mem_wedge_iff.2 ⟨‖z‖, norm_nonneg z, t, ht, ?_⟩⟩
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z, ← Circle.coe_exp]
  rw [dihedralGroup_smul_ofReal_mul, ← coe_dihedralGroup_smul_circle, hg, Circle.coe_exp]

/-- **The wedge of angle `π/n` meets every orbit once.** Two points of the wedge of angle `π/n`
that are equivalent under `DihedralGroup n` are equal. -/
theorem eq_of_dihedralGroup_smul_eq_of_mem_wedge {z w : ℂ} (hz : z ∈ wedge (Real.pi / n))
    (hw : w ∈ wedge (Real.pi / n)) {g : DihedralGroup n} (h : g • z = w) : z = w := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_wedge_iff.1 hz
  obtain ⟨r', hr', t, ht, rfl⟩ := mem_wedge_iff.1 hw
  obtain rfl : r = r' := by
    have := congrArg norm h
    rwa [norm_dihedralGroup_smul, norm_mul, norm_mul, norm_exp_ofReal_mul_I,
      norm_exp_ofReal_mul_I, mul_one, mul_one, norm_real, norm_real, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg hr'] at this
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  rw [← Circle.coe_exp, ← Circle.coe_exp, dihedralGroup_smul_ofReal_mul,
    mul_right_inj' (ofReal_ne_zero.2 hr0.ne'), ← coe_dihedralGroup_smul_circle,
    Circle.coe_inj] at h
  rw [eq_of_dihedralGroup_smul_exp_eq_exp hs ht h]

end TauCeti.Billiard
