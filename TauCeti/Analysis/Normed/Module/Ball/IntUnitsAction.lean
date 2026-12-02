/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Analysis.Normed.Module.Ball.Action

/-!
# The integer-unit action on real spheres

The two units of the integers act on every sphere in a real seminormed space by the identity and
the antipodal map.  This file restricts Mathlib's scalar action on spheres to that action, proves
its basic coercion rules and continuity, and shows that the action on every nonzero-radius sphere
is free. The quotient of such a sphere by this action is a two-sheeted quotient covering map, in
every real seminormed space, finite-dimensional or not.

The scalar action on spheres and `ne_neg_of_mem_sphere` are from Mathlib's
`Analysis.Normed.Module.Ball.Action`, due to Yury Kudryashov and Heather Macbeth.

## Main declarations

* `TauCeti.Sphere.instMulActionIntUnitsSphere`: the action of `ℤˣ` on a real sphere.
* `TauCeti.Sphere.mem_orbit_intUnits_iff`: the orbits are the antipodal pairs `{x, -x}`.
* `TauCeti.Sphere.instContinuousConstSMulIntUnitsSphere`: continuity of the action.
* `TauCeti.Sphere.instIsCancelSMulIntUnitsSphere`: freeness on every nonzero-radius sphere.
* `TauCeti.Sphere.isQuotientCoveringMap_quotientMk`: the antipodal quotient of a nonzero-radius
  sphere is a quotient covering map.
-/

public section

namespace TauCeti

open Metric Topology

noncomputable section

universe u

namespace Sphere

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homomorphism that regards an integer unit as a real scalar of norm one. -/
def intUnitsToUnitSphere : ℤˣ →* sphere (0 : ℝ) 1 where
  toFun u := ⟨(u : ℤ), by
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp)

/-- An integer unit, regarded as a unit-norm real scalar, has the expected underlying value. -/
@[simp]
theorem coe_intUnitsToUnitSphere (u : ℤˣ) :
    ((intUnitsToUnitSphere u : sphere (0 : ℝ) 1) : ℝ) = ((u : ℤ) : ℝ) :=
  by
    obtain rfl | rfl := Int.units_eq_one_or u <;> simp [intUnitsToUnitSphere]

/-- The two integer units act on every sphere centred at zero by the identity and the antipodal
map. -/
instance instMulActionIntUnitsSphere {r : ℝ} : MulAction ℤˣ (sphere (0 : E) r) where
  __ := MulAction.compHom _ intUnitsToUnitSphere

/-- The underlying vector of the integer-unit action is multiplication by the corresponding
integer. -/
@[simp]
theorem coe_intUnits_smul {r : ℝ} (u : ℤˣ) (x : sphere (0 : E) r) :
    ((u • x : sphere (0 : E) r) : E) = ((u : ℤ) : ℝ) • (x : E) :=
  by
    rw [MulAction.compHom_smul_def, coe_sphere_smul, coe_intUnitsToUnitSphere]

/-- The restricted integer-unit action agrees with Mathlib's sphere-scalar action. -/
private theorem intUnits_smul_eq_sphere_smul {r : ℝ} (u : ℤˣ) (x : sphere (0 : E) r) :
    u • x = intUnitsToUnitSphere u • x := by
  apply Subtype.ext
  rw [coe_intUnits_smul, coe_sphere_smul]
  rfl

/-- The nontrivial integer unit acts on a sphere as the antipodal map. -/
@[simp]
theorem neg_one_smul (x : sphere (0 : E) r) : (-1 : ℤˣ) • x = -x := by
  apply Subtype.ext
  simp

/-- The orbit of a point of a sphere under the integer units is the point and its antipode. -/
theorem mem_orbit_intUnits_iff {r : ℝ} {x y : sphere (0 : E) r} :
    x ∈ MulAction.orbit ℤˣ y ↔ x = y ∨ x = -y := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain rfl | rfl := Int.units_eq_one_or u
    · exact Or.inl (one_smul ℤˣ y)
    · exact Or.inr (neg_one_smul y)
  · rintro (rfl | rfl)
    · exact MulAction.mem_orbit_self x
    · exact ⟨-1, neg_one_smul y⟩

/-- The integer-unit action on a sphere is continuous in the sphere variable. -/
instance instContinuousConstSMulIntUnitsSphere {r : ℝ} :
    ContinuousConstSMul ℤˣ (sphere (0 : E) r) where
  continuous_const_smul u := by
    simpa only [intUnits_smul_eq_sphere_smul] using
      (continuous_const_smul (intUnitsToUnitSphere u) :
        Continuous fun x : sphere (0 : E) r => intUnitsToUnitSphere u • x)

/-- The antipodal integer-unit action on every nonzero-radius sphere is free. -/
instance instIsCancelSMulIntUnitsSphere {r : ℝ} [NeZero r] :
    IsCancelSMul ℤˣ (sphere (0 : E) r) where
  right_cancel' u v x h := by
    obtain rfl | rfl := Int.units_eq_one_or u <;>
      obtain rfl | rfl := Int.units_eq_one_or v
    · rfl
    · exfalso
      exact (ne_neg_of_mem_sphere ℝ (NeZero.ne r) x) (by simpa using h)
    · exfalso
      exact (ne_neg_of_mem_sphere ℝ (NeZero.ne r) x) (by simpa using h.symm)
    · rfl

/-- **The antipodal quotient of a sphere is a quotient covering map**, for a sphere of nonzero
radius `r` in any real seminormed space. Unlike Mathlib's
`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul`, this needs no local compactness, so
it applies to the spheres of infinite-dimensional spaces. -/
theorem isQuotientCoveringMap_quotientMk {r : ℝ} [NeZero r] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ (sphere (0 : E) r))) ℤˣ where
  __ := isQuotientMap_quotient_mk'
  __ := instContinuousConstSMulIntUnitsSphere
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint x := by
    have hr : 0 < r := by
      rw [← norm_eq_of_mem_sphere x]
      exact (norm_nonneg _).lt_of_ne fun h ↦ NeZero.ne r (h ▸ (norm_eq_of_mem_sphere x).symm)
    -- If `y` and `-y` were both within `r` of `x`, then `2 r = ‖y - (-y)‖ < 2 r`.
    refine ⟨ball x r, ball_mem_nhds x hr, fun g ⟨_, ⟨y, hy, rfl⟩, hgy⟩ ↦ ?_⟩
    obtain rfl | rfl := Int.units_eq_one_or g
    · rfl
    simp only [mem_ball, neg_one_smul, Subtype.dist_eq, coe_neg_sphere] at hgy
    rw [mem_ball, Subtype.dist_eq] at hy
    have h2 : ‖(y : E) - -(y : E)‖ = 2 * r := by
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_two, norm_eq_of_mem_sphere]
    have := (dist_triangle (y : E) x (-(y : E))).trans_lt
      (add_lt_add hy (by rwa [dist_comm] at hgy))
    rw [dist_eq_norm, h2] at this
    linarith

end Sphere

end

end TauCeti
