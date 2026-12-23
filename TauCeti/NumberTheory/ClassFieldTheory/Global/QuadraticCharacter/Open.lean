/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
/-! # An open subgroup of ideles for a quadratic extension of number fields

The pullback of the quadratic character along the class map kills the open subgroup
defined by trivial signs at ramified finite and all infinite places and integral units
at every unramified finite place. -/
public section
open IsDedekindDomain NumberField
namespace TauCeti.ClassFieldTheory
open GlobalNumberFields Algebra.IsQuadraticExtension
variable (K : Type) (L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]
/-- An idele belongs to the subgroup exactly when its signs are trivial at the ramified
finite places and all infinite places and it is a unit at every unramified finite place. -/
theorem mem_ideleNormUnitsSubgroup_iff_finiteNormCharacter_unitFiltration_infiniteNormCharacter
    (x : IdeleGroup (𝓞 K) K) :
    haveI := NumberField.of_module_finite K L
    x ∈ ideleNormUnitsSubgroup K L ↔
      (∀ v ∈ Chebotarev.ramifiedPrimes K L, finiteNormCharacter K L v (v.ideleFiniteCoord x) = 1) ∧
      (∀ v ∉ Chebotarev.ramifiedPrimes K L,
        v.ideleFiniteCoord x ∈ unitFiltration (v.adicCompletion K) 0) ∧
      ∀ w : InfinitePlace K, infiniteNormCharacter K L w (w.ideleInfiniteCoord x) = 1 := by
  have := NumberField.of_module_finite K L
  simp only [mem_ideleNormUnitsSubgroup_iff, mem_range_ideleNormMap_iff, ← normGroup_def,
    ← Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn,
    ← finiteNormCharacter_eq_one_iff_mem_normGroup_baseChange,
    ← infiniteNormCharacter_eq_one_iff_mem_normGroup_baseChange]
  refine ⟨fun ⟨⟨hf, hi⟩, hu⟩ ↦ ⟨fun v _ ↦ hf v, hu, hi⟩, fun ⟨hf, hu, hi⟩ ↦ ⟨⟨?_, hi⟩, hu⟩⟩
  intro v
  by_cases hv : v ∈ Chebotarev.ramifiedPrimes K L
  · exact hf v hv
  · exact finiteNormCharacter_eq_one_of_notMem_ramifiedPrimes_of_mem_unitFiltration_zero
      K L v hv (hu v hv)
/-- The quadratic character kills the open subgroup given by local norm and unit conditions. -/
theorem quadraticIdeleClassCharacter_eq_one_of_mem_ideleNormUnitsSubgroup
    {x : IdeleGroup (𝓞 K) K} (hx : haveI := NumberField.of_module_finite K L
      x ∈ ideleNormUnitsSubgroup K L) :
    quadraticIdeleClassCharacter K L x = 1 := by
  have := NumberField.of_module_finite K L
  exact quadraticIdeleClassCharacter_eq_one_of_mem_range_ideleNormMap K L
    ((mem_ideleNormUnitsSubgroup_iff K L x).mp hx).1
end TauCeti.ClassFieldTheory
