/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Adele.DivisorLattice

import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# A function field is a cocompact lattice in its adele ring

Let `F / k` be an algebraic function field with adele ring `𝔸_F`. The principal adeles, the
diagonal copy of `F` in `𝔸_F`, form a discrete and closed subgroup, for any field `k`: the divisor
lattice `A(D)` of a divisor `D < 0` is a neighbourhood of `0` that meets `F` in `L(D) = 0`. When
`k` is finite the quotient `𝔸_F / F` is compact: some divisor lattice, which is a compact set,
contains a representative of every class
(`TauCeti.AdeleRing.exists_le_divisorLattice_sup_principalAdeles_eq_top`).

This is the function-field counterpart of the corresponding facts for a number field in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete` and
`TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient`. Here no place is
distinguished, so no archimedean box enters, and discreteness and compactness both come from
divisor lattices.

## Main results

* `TauCeti.AdeleRing.discreteTopology_principalAdeles` and
  `TauCeti.AdeleRing.isClosed_principalAdeles`: `F` is discrete and closed in `𝔸_F`.
* `TauCeti.AdeleRing.finite_setOf_diagonal_mem_of_isCompact`: a compact set of adeles contains
  finitely many principal adeles.
* `TauCeti.AdeleRing.compactSpace_quotient_principalAdeles`: `𝔸_F / F` is compact when `k` is
  finite.

## References

* A. Weil, *Basic Number Theory*, Chapter IV, §2, Theorem 2.
* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
-/

public section

namespace TauCeti.AdeleRing

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

/-- **A function field is discrete in its adele ring.** -/
instance discreteTopology_principalAdeles : DiscreteTopology (principalAdeles hF) := by
  obtain ⟨P⟩ := Place.nonempty hF
  set D : Divisor k F := (-1 : ℤ) • WeilDivisor.ofPoint P
  have hdisj : Disjoint (divisorLattice D) (principalAdeles hF) := disjoint_iff.mpr <| by
    rw [divisorLattice_inf_principalAdeles, riemannRochSpace_eq_bot_of_lt_zero hF
      (WeilDivisor.zsmul_ofPoint_lt_zero P (by simp)), Submodule.map_bot]
  have hzero : ({0} : Set (principalAdeles hF)) =
      Subtype.val ⁻¹' (divisorLattice D : Set (AdeleRing k F)) := by
    ext a
    refine ⟨?_, fun ha ↦ Subtype.ext (Submodule.disjoint_def.mp hdisj a ha a.property)⟩
    rintro rfl
    simp
  rw [discreteTopology_iff_isOpen_singleton_zero, hzero]
  exact (isOpen_divisorLattice D).preimage continuous_subtypeVal

/-- A function field is closed in its adele ring. -/
theorem isClosed_principalAdeles : IsClosed (principalAdeles hF : Set (AdeleRing k F)) :=
  (principalAdeles hF).coe_toAddSubgroup ▸ AddSubgroup.isClosed_of_discreteTopology

/-- The quotient `𝔸_F / F` is Hausdorff, and indeed regular. -/
instance t3Space_quotient_principalAdeles : T3Space (AdeleRing k F ⧸ principalAdeles hF) :=
  have := isClosed_principalAdeles hF
  inferInstance

/-- A compact set of adeles contains finitely many principal adeles. -/
theorem finite_setOf_diagonal_mem_of_isCompact {K : Set (AdeleRing k F)} (hK : IsCompact K) :
    {f : F | diagonal hF f ∈ K}.Finite :=
  ((principalAdeles hF).toAddSubgroup.finite_preimage_coe_of_isCompact hK).preimage
    (f := fun f ↦ (⟨diagonal hF f, (principalAdeles hF).mem_toAddSubgroup.mpr
      (diagonal_mem_principalAdeles hF f)⟩ : (principalAdeles hF).toAddSubgroup))
    fun _ _ _ _ h ↦ diagonal_injective hF (congrArg Subtype.val h)

/-- **The quotient `𝔸_F / F` is compact** for a function field over a finite field. -/
instance compactSpace_quotient_principalAdeles [Finite k] :
    CompactSpace (AdeleRing k F ⧸ principalAdeles hF) := by
  have (P : Place k F) := P.finite_residueField hF
  obtain ⟨E, -, hE⟩ := exists_le_divisorLattice_sup_principalAdeles_eq_top hF 0
  -- The quotient by a submodule is by definition the quotient by its additive subgroup.
  exact QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ
    (Γ := (principalAdeles hF).toAddSubgroup) (isCompact_divisorLattice E) <| by
      rw [Submodule.coe_toAddSubgroup, ← Submodule.coe_sup, hE, Submodule.top_coe]

end TauCeti.AdeleRing
