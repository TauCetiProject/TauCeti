/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# A fundamental domain for the stabilizer

Suppose the diagonal of `G` and the orbit map at `y` are measurable.
Then the representatives of an orbit lift form a fundamental domain for the
right action of the stabilizer of `y` on `G`.
-/

public section

open MeasureTheory

namespace MulAction

/-- If the diagonal of `G` and the orbit map at `y` are measurable, the transversal is a
fundamental domain for the right action of the stabilizer of `y` for every measure on `G`. -/
theorem OrbitLift.isFundamentalDomain_transversal {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableEq G] [MeasurableSpace X] [MulAction G X]
    {y : X} {μ : Measure X} (a : OrbitLift G y μ) (hy : Measurable (fun g : G ↦ g • y))
    (m : Measure G) :
    IsFundamentalDomain (stabilizer G y).op a.transversal m := by
  apply IsFundamentalDomain.mk' (a.measurableSet_transversal hy).nullMeasurableSet
  intro g
  have hk : g⁻¹ * a.repr (g • y) ∈ stabilizer G y := by
    rw [mem_stabilizer_iff, mul_smul, a.repr_smul _ ⟨g, rfl⟩, inv_smul_smul]
  have h (k : (stabilizer G y).op) :
      k • g ∈ a.transversal ↔ k.val.unop = g⁻¹ * a.repr (g • y) := by
    have he : k.val.unop • y = y :=
      mem_stabilizer_iff.mp (Subgroup.mem_op.mp k.property)
    rw [Subgroup.smul_def, MulOpposite.smul_eq_mul_unop, a.mem_transversal, mul_smul, he,
      eq_inv_mul_iff_mul_eq, eq_comm]
  exact ⟨⟨MulOpposite.op _, Subgroup.mem_op.mpr hk⟩, (h _).mpr rfl,
    fun k hkg ↦ Subtype.ext (MulOpposite.unop_injective ((h k).mp hkg))⟩

end MulAction
