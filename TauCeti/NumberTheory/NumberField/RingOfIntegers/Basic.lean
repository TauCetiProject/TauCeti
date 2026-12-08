/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.Submodule

/-!
# Basic facts about algebraic integers

Basic facts about tuples `y : ι → 𝓞 K` of algebraic integers and their images in `K`, about
the integers inside the ring of integers of a number field: an algebraic integer that is rational
is an integer, and about descent of integral elements along field extensions.

## Main results

* `NumberField.RingOfIntegers.coe_tuple_eq_zero_iff`: a tuple of algebraic integers is zero
  exactly when its image in `K` is zero.
* `NumberField.RingOfIntegers.exists_intCast_eq_of_coe_mem_range`: an algebraic integer that is
  rational is an integer.
* `NumberField.RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range`: an integer of a field
  extension descends to a base integer precisely when its field value descends.
* `NumberField.RingOfIntegers.algebraMap_surjective_of_eq_top`: if a subfield `F` of `K` is all
  of `K`, the map `𝓞 F → 𝓞 K` is surjective.
* `IntermediateField.toSubalgebra_le_of_forall_isIntegral_mem`: an embedded number field lies
  in a rational subalgebra if all its algebraic integers lie there.
* `Submodule.exists_zsmul_mem_of_mem_span`: a vector in the `K`-span of an `𝓞 K`-module has a
  nonzero integer multiple in it.
-/

public section

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] {ι : Type*}

/-- A tuple of algebraic integers is zero exactly when its image in `K` is zero. -/
@[simp]
theorem coe_tuple_eq_zero_iff {y : ι → 𝓞 K} : (fun i ↦ (y i : K)) = 0 ↔ y = 0 := by
  simp [funext_iff]

/-- An algebraic integer that is rational is an integer. -/
theorem exists_intCast_eq_of_coe_mem_range [CharZero K] {y : 𝓞 K}
    (hy : (y : K) ∈ Set.range (algebraMap ℚ K)) : ∃ m : ℤ, (m : 𝓞 K) = y := by
  obtain ⟨m, hm⟩ := (IsIntegralClosure.mem_range_algebraMap ℤ (B := ℚ) (isIntegral_coe y)).mp hy
  exact ⟨m, ext (by simpa using hm)⟩

/-- An integer of a field extension is the image of a base integer if and only if its
value in the extension field is the image of a base field element. -/
theorem mem_range_algebraMap_iff_coe_mem_range {L : Type*} [Field L] [Algebra K L] (z : 𝓞 L) :
    z ∈ Set.range (algebraMap (𝓞 K) (𝓞 L)) ↔ (z : L) ∈ Set.range (algebraMap K L) := by
  rw [IsIntegralClosure.mem_range_algebraMap (𝓞 K) (B := K) z.isIntegral_coe]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L t⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, ext ((IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L t).symm.trans ht)⟩

/-- If a subfield `F` of `K` is all of `K`, the map `𝓞 F → 𝓞 K` is surjective. -/
theorem algebraMap_surjective_of_eq_top {F : Subfield K} (hF : F = ⊤) :
    Function.Surjective (algebraMap (𝓞 F) (𝓞 K)) := fun z ↦
  (mem_range_algebraMap_iff_coe_mem_range z).2 ⟨⟨z, hF ▸ Subfield.mem_top _⟩, rfl⟩

end NumberField.RingOfIntegers

namespace IntermediateField

/-- An embedded number field is contained in a rational subalgebra if all of its
algebraic integers belong to the subalgebra. -/
theorem toSubalgebra_le_of_forall_isIntegral_mem {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : IntermediateField ℚ Ω) [NumberField K] (T : Subalgebra ℚ Ω)
    (hT : ∀ a : K, IsIntegral ℤ a → K.val a ∈ T) : K.toSubalgebra ≤ T := by
  have hle : (⊤ : Submodule ℚ K) ≤ (T.comap K.val).toSubmodule := by
    rw [← (NumberField.integralBasis K).span_eq, Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [NumberField.integralBasis_apply]
    exact hT _ (NumberField.RingOfIntegers.basis K i).property
  exact fun a ha ↦ hle (Submodule.mem_top (x := (⟨a, ha⟩ : K)))

end IntermediateField

namespace Submodule

open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- Every vector `x` in the `K`-span of an `𝓞 K`-submodule `M` of a `K`-vector space has a nonzero
integer multiple in `M`, as `K` is the localization of `𝓞 K` at the nonzero integers. -/
theorem exists_zsmul_mem_of_mem_span {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] {M : Submodule (𝓞 K) V} {x : V} (hx : x ∈ span K (M : Set V)) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ M := by
  obtain ⟨y, hy, z, rfl⟩ :=
    (IsLocalization.mem_span_iff (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰)).mp hx
  obtain ⟨m, hm, hmz⟩ := Submonoid.mem_map.mp z.property
  refine ⟨m, nonZeroDivisors.ne_zero hm, ?_⟩
  have h : (m : K) = algebraMap (𝓞 K) K z := by simp [← hmz]
  rw [span_eq] at hy
  simpa [← Int.cast_smul_eq_zsmul K, smul_smul, h, IsLocalization.mk'_spec'] using hy

end Submodule
