/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Surjectivity
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Center

/-!
# The center of an odd-dimensional Spin group

An element of the Spin group acting trivially on the quadratic space commutes with every generating
vector of the Clifford algebra, hence with the whole Clifford algebra, so the kernel of the
Spin action `Spin(Q) → SO(Q)` is central (`QuadraticForm.ker_spinToSpecialOrthogonal_le_center`,
in `TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel`). This holds over every commutative ring in
which `2` is invertible.

For a nondegenerate form on an odd-dimensional space over a separably closed field in which `2` is
invertible, the converse holds as well: the Spin action is then a surjective double cover and
`SO(Q)` has trivial center (`QuadraticMap.center_specialOrthogonalGroup_eq_bot_of_odd_finrank`),
so a central element of `Spin(Q)` maps to `1`. Hence the center of `Spin(Q)` is the kernel
(`QuadraticForm.center_spinGroup_eq_ker_spinToSpecialOrthogonal`), whose elements are `1` and the
scalar `-1` (`QuadraticForm.mem_center_spinGroup_iff`). In even dimension the kernel need not be
the whole center: `Spin₂(ℂ) ≅ ℂˣ` is commutative.

Over `ℂ` in dimension seven, this is the statement that the center of `Spin₇(ℂ)` is
`μ₂ = {±1}`, the kernel of the projection to `SO₇(ℂ)`.

## Main results

* `QuadraticForm.center_spinGroup_eq_ker_spinToSpecialOrthogonal`: in odd dimension over a
  separably closed field the center is exactly the kernel of the Spin action.
* `QuadraticForm.mem_center_spinGroup_iff`: in odd dimension over a separably closed field the
  central elements are `1` and `-1`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2.
-/

public section

open Module CliffordAlgebra TauCeti

namespace QuadraticForm

universe u v

variable {K : Type u} {M : Type v} [Field K] [IsSepClosed K] [Invertible (2 : K)]
  [AddCommGroup M] [Module K M]

/-- The center of the Spin group of a nondegenerate quadratic form on an odd-dimensional space over
a separably closed field in which `2` is invertible is the kernel of its double cover of the
special orthogonal group. -/
theorem center_spinGroup_eq_ker_spinToSpecialOrthogonal (Q : QuadraticForm K M)
    (hQ : Q.Nondegenerate) (hodd : Odd (finrank K M)) :
    Subgroup.center (spinGroup Q) = MonoidHom.ker (spinToSpecialOrthogonal Q) := by
  have : FiniteDimensional K M := Module.finite_of_finrank_pos hodd.pos
  refine le_antisymm (fun z hz => ?_) Q.ker_spinToSpecialOrthogonal_le_center
  have hcenter := Subgroup.map_center_le_center (spinToSpecialOrthogonal_surjective Q hQ)
    (Subgroup.mem_map_of_mem _ hz)
  rw [QuadraticMap.center_specialOrthogonalGroup_eq_bot_of_odd_finrank Q hQ hodd,
    Subgroup.mem_bot] at hcenter
  exact MonoidHom.mem_ker.mpr hcenter

/-- The central elements of the Spin group of a nondegenerate quadratic form on an odd-dimensional
space over a separably closed field in which `2` is invertible are the scalars `1` and `-1`. -/
theorem mem_center_spinGroup_iff (Q : QuadraticForm K M) (hQ : Q.Nondegenerate)
    (hodd : Odd (finrank K M)) (z : spinGroup Q) :
    z ∈ Subgroup.center (spinGroup Q) ↔
      (z : CliffordAlgebra Q) = 1 ∨ (z : CliffordAlgebra Q) = -1 := by
  have : FiniteDimensional K M := Module.finite_of_finrank_pos hodd.pos
  have : Nontrivial M := Module.nontrivial_of_finrank_pos hodd.pos
  rw [Q.center_spinGroup_eq_ker_spinToSpecialOrthogonal hQ hodd,
    mem_ker_spinToSpecialOrthogonal_iff Q hQ z, ← spinGroup.coe_negOne Q hQ.ne_zero]
  simp only [Subtype.ext_iff, OneMemClass.coe_one]

end QuadraticForm
