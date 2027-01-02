/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.FieldTheory.SolvableClosure
public import TauCeti.NumberTheory.LocalField.Solvable
public import TauCeti.Topology.Algebra.Group.DerivedSeries.Prosolvable
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField

/-!
# Prosolvability of local absolute Galois groups

Every finite continuous quotient of the absolute Galois group of a nonarchimedean local field
is solvable, by solvability of the Galois groups of finite extensions of local fields. Thus
the maximal solvable quotients of the absolute Galois group separate its elements. In terms of
fields, the solvable closure of a nonarchimedean local field `K` in any Galois extension `E / K` is
all of `E` (`TauCeti.solvableClosure_eq_top_of_isNonarchimedeanLocalField`).
-/

public section

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A quotient of the absolute Galois group of a nonarchimedean local field by an open normal
subgroup is solvable. -/
theorem isSolvable_absoluteGaloisGroup_quotient
    (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) :
    Group.IsSolvable (Field.absoluteGaloisGroup K ⧸ U.toSubgroup) := by
  obtain ⟨L, hfinite, hnormal, hle⟩ :=
    Field.absoluteGaloisGroup.exists_finiteDimensional_normal_fixingSubgroup_le
      U.toSubgroup U.toOpenSubgroup.isOpen
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  -- Restate the fixing subgroup on the named carrier to reuse normality and inclusion in `U`.
  let N : Subgroup (Field.absoluteGaloisGroup K) := L.fixingSubgroup
  have : N.Normal := L.fixingSubgroup_normal
  have : Group.IsSolvable (Field.absoluteGaloisGroup K ⧸ N) :=
    (absoluteGaloisGroupQuotientEquivOfEq (M := L) (H := N) rfl).toMulEquiv.isSolvable_congr.mpr
      inferInstance
  have hNU : N ≤ U.toSubgroup := hle
  exact Group.isSolvable_of_surjective (QuotientGroup.mapOfLE_surjective hNU)

/-- The closed derived series of the absolute Galois group of a nonarchimedean local field has
trivial intersection. -/
theorem iInf_closedDerivedSeries_absoluteGaloisGroup_eq_bot :
    (⨅ n, closedDerivedSeries (Field.absoluteGaloisGroup K) n) = ⊥ :=
  iInf_closedDerivedSeries_eq_bot (isSolvable_absoluteGaloisGroup_quotient K)

/-- A Galois extension of a nonarchimedean local field, finite or not, is the compositum of its
finite Galois subextensions with solvable group. -/
theorem solvableClosure_eq_top_of_isNonarchimedeanLocalField (E : Type*) [Field E]
    [Algebra K E] [IsGalois K E] :
    solvableClosure K E = ⊤ := by
  refine top_unique fun x _ ↦ mem_solvableClosure_iff.mpr ?_
  let L := FiniteGaloisIntermediateField.adjoin K ({x} : Set E)
  let := finiteIntermediateFieldValuativeRel K E L.toIntermediateField
  let := finiteIntermediateFieldTopology K E L.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K E L.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K E L.toIntermediateField
  exact ⟨L, LocalFieldsRamification.isSolvable_algEquiv K L.toIntermediateField,
    FiniteGaloisIntermediateField.subset_adjoin K _ rfl⟩

end TauCeti
