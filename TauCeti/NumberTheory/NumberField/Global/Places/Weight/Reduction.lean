/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Basic
public import TauCeti.Data.Finsupp.Weight
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Exact.Basic
import TauCeti.GroupTheory.OrderOfElement.Finsupp
import TauCeti.LinearAlgebra.Finsupp.MapRange

/-!
# Integral weights and reduction modulo integers

The degree-zero integral families embed into the global weights. Their image is the
kernel of reduction modulo integers at every place. This gives the left part of
the weight sequence, before identifying local invariants with Brauer classes.

For a global weight over a field, `addOrderOf_weightResidue` computes the order of its
residue family as the least common multiple of the denominators of the nonzero slopes.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), (7.6), p. 32 and §10.6, pp. 47–48.
* Mathlib's `AddCircle.addOrderOf_coe_rat` gives the order at a single place.
-/

public section

open Finsupp

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K]

variable (K)

/-- Include the integral families of degree zero among the global weights. -/
noncomputable def integralWeight :
    (degree : (Place K →₀ ℤ) →+ ℤ).ker →+ globalWeight K :=
  ((mapRange.addMonoidHom (Int.castAddHom ℚ)).comp
    (degree : (Place K →₀ ℤ) →+ ℤ).ker.subtype).codRestrict (globalWeight K) fun x ↦ by
      refine (mem_globalWeight K _).mpr ⟨?_, fun w ↦ ?_⟩
      · rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, mapRange.addMonoidHom_apply]
        rw [degree_mapRange, AddMonoidHom.mem_ker.mp x.property, map_zero]
      · refine ⟨x.val (.inr w) + x.val (.inr w), ?_, fun _ ↦ ⟨_, rfl⟩⟩
        simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
          mapRange.addMonoidHom_apply, mapRange_apply, Int.coe_castAddHom, Int.cast_add,
          add_self_div_two]

/-- The slope of an integral weight is the given integer viewed in the rationals. -/
@[simp] theorem integralWeight_apply (x : (degree : (Place K →₀ ℤ) →+ ℤ).ker) (v : Place K) :
    (integralWeight K x).val v = (x.val v : ℚ) := by
  simp [integralWeight, AddMonoidHom.codRestrict_apply]

/-- Reduction of a global weight modulo integers at each place. -/
noncomputable def weightResidue : globalWeight K →+ (Place K →₀ AddCircle (1 : ℚ)) :=
  (mapRange.addMonoidHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))).comp
    (globalWeight K).subtype

/-- The residue at a place is the class of its slope modulo integers. -/
@[simp] theorem weightResidue_apply (x : globalWeight K) (v : Place K) :
    weightResidue K x v = (x.val v : AddCircle (1 : ℚ)) := by
  simp only [weightResidue, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
    mapRange.addMonoidHom_apply, mapRange_apply, QuotientAddGroup.mk'_apply]

/-- The sum of the residues is zero, as required by the global invariant sequence. -/
@[simp] theorem degree_weightResidue (x : globalWeight K) : (weightResidue K x).degree = 0 := by
  rw [weightResidue, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
    mapRange.addMonoidHom_apply]
  rw [degree_mapRange, ((mem_globalWeight K _).mp x.property).1, map_zero]

/-- Inclusion of the integral families loses no information. -/
theorem integralWeight_injective : Function.Injective (integralWeight K) := by
  intro x y h
  have hv := congrArg Subtype.val h
  simp only [integralWeight, AddMonoidHom.codRestrict_apply, AddMonoidHom.comp_apply,
    AddSubgroup.subtype_apply, mapRange.addMonoidHom_apply] at hv
  exact Subtype.ext (mapRange_injective (Int.castAddHom ℚ) (map_zero _) Int.cast_injective hv)

/-- The weights with zero residues are exactly the integral families of degree zero. -/
theorem exact_integralWeight_weightResidue :
    Function.Exact (integralWeight K) (weightResidue K) := by
  intro x
  have hx : weightResidue K x = 0 ↔
      x.val ∈ Set.range (mapRange (Int.castAddHom ℚ) (map_zero _)) := by
    have h : Function.Exact (Int.castAddHom ℚ)
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) := by
      rw [AddMonoidHom.exact_iff, QuotientAddGroup.ker_mk', Int.range_castAddHom]
    rw [weightResidue, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
      mapRange.addMonoidHom_apply]
    exact Finsupp.exact_mapRange (map_zero _) (map_zero _) h x.val
  rw [hx]
  constructor
  · rintro ⟨y, hy⟩
    have hz : y.degree = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_zero]
      rw [← Int.coe_castAddHom, ← degree_mapRange, hy]
      exact ((mem_globalWeight K _).mp x.property).1
    refine ⟨⟨y, AddMonoidHom.mem_ker.mpr hz⟩, Subtype.ext ?_⟩
    ext v
    rw [integralWeight_apply, ← hy, mapRange_apply, Int.coe_castAddHom]
  · rintro ⟨y, rfl⟩
    refine ⟨y.val, ?_⟩
    ext v
    rw [integralWeight_apply, mapRange_apply, Int.coe_castAddHom]

/-- A global weight comes from an integral family of degree zero exactly when all its slopes are
integers. -/
theorem mem_range_integralWeight_iff (x : globalWeight K) :
    x ∈ (integralWeight K).range ↔ ∀ v, ∃ n : ℤ, x.val v = n := by
  rw [AddMonoidHom.mem_range, ← Set.mem_range, ← exact_integralWeight_weightResidue K x,
    Finsupp.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [weightResidue_apply, zero_apply, AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

/-- The order of the residue family is the least common multiple of the slope denominators
on the support of the weight. -/
-- This expands an order into a finite computation, so it is not a simp lemma.
theorem addOrderOf_weightResidue (x : globalWeight K) :
    addOrderOf (weightResidue K x) = x.val.support.lcm fun v ↦ (x.val v).den := by
  have hs : (weightResidue K x).support ⊆ x.val.support := by
    rw [weightResidue, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
      mapRange.addMonoidHom_apply]
    exact support_mapRange
  rw [addOrderOf_eq_lcm_of_support_subset _ _ hs]
  refine Finset.lcm_congr rfl fun v _ ↦ ?_
  simpa [weightResidue_apply] using
    (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := x.val v))

end TauCeti.GlobalNumberFields
