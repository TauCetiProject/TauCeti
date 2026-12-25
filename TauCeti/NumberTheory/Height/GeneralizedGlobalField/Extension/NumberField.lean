/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.GeneralizedGlobalField
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.ClassNumber
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace

/-!
# Extending the family of a number field

For a finite extension `L / K` of number fields, extending the family of absolute values of `K`
(`Height.GeneralizedGlobalField.ofNumberField`) to `L` gives the family of `L`: its infinite places
with their multiplicities and its finite places normalized by the absolute norm of their prime.

The two families have the same archimedean members, and each nonarchimedean member of either family
is equivalent to a member of the other. That equivalent nonarchimedean members are equal follows by
comparing the two product formulas at a generator of a power of a prime of `L`, which has absolute
value `1` at every other finite place.

## Main results

* `Height.GeneralizedGlobalField.extend_numberField`: the extended family of a number field `K` to a
  finite extension `L` is the family of the number field `L`.
-/

public section

namespace Height.GeneralizedGlobalField

open AdmissibleAbsValues AbsoluteValue NumberField

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Every nonarchimedean member of the extended family is equivalent to a finite place of `L`. -/
private theorem exists_finitePlace_isEquiv {u : AbsoluteValue L ℝ}
    (hu : u ∈ (extend K L).nonarchAbsVal) : ∃ w : FinitePlace L, u.IsEquiv w.val := by
  obtain ⟨_, hv, P, rfl⟩ := mem_nonarchAbsVal_extend.mp hu
  obtain ⟨v, rfl⟩ := (isFinitePlace_iff _).mp hv
  have hv' : (FinitePlace.mk v.maximalIdeal).val = v.val :=
    congrArg Subtype.val v.mk_maximalIdeal
  have : (extension v.add_le P).LiesOver (FinitePlace.mk v.maximalIdeal).val := by
    rw [hv']
    exact liesOver_extension _ P
  exact ⟨_, (isEquiv_normalizedExtension v.add_le P).symm.trans
    (isEquiv_primeOfLiesOver (𝔭 := v.maximalIdeal)).symm⟩

/-- Every finite place of `L` is equivalent to a member of the extended family. -/
private theorem exists_mem_nonarchAbsVal_isEquiv (w : FinitePlace L) :
    ∃ u ∈ (extend K L).nonarchAbsVal, u.IsEquiv w.val := by
  let v : FinitePlace K := w.under K
  obtain ⟨P, hP⟩ := exists_extension_eq v.add_le (w.relativeAbsValue K)
  refine ⟨_, mem_nonarchAbsVal_extend.mpr ⟨v.val, v.isFinitePlace, P, rfl⟩, ?_⟩
  exact (isEquiv_normalizedExtension v.add_le P).symm.trans
    (hP ▸ (w.isEquiv_relativeAbsValue (K := K)).symm)

/-- **The extended family of a number field.** For a finite extension `L / K` of number fields,
extending the family of absolute values of `K` to `L` gives the number-field family of `L`. -/
@[simp]
theorem extend_numberField : extend K L = ofNumberField L := by
  classical
  have harch (u : AbsoluteValue L ℝ) :
      u ∈ (extend K L).archAbsVal ↔ u ∈ (ofNumberField L).archAbsVal := by
    refine mem_archAbsVal_extend.trans (mem_multisetInfinitePlace.trans ?_)
    exact (isInfinitePlace_iff_of_liesOver (u.under K) u).symm.trans mem_multisetInfinitePlace.symm
  -- A member of the extended family equivalent to the finite place `w` is equal to `w`.
  have key {u : AbsoluteValue L ℝ} (hu : u ∈ (extend K L).nonarchAbsVal) (w : FinitePlace L)
      (huw : u.IsEquiv w.val) : u = w.val := by
    obtain ⟨y, hy0, hyw, hy⟩ := w.exists_apply_lt_one_and_forall_ne_apply_eq_one
    refine huw.eq_of_apply_eq hy0 (huw.eq_one_iff.not.mpr hyw.ne) ?_
    -- At `y`, the nonarchimedean factors of the two product formulas are `u y` and `w y`.
    have hE : ∏ᶠ u' : (extend K L).nonarchAbsVal, u'.val y = u y := by
      refine finprod_eq_single (fun u' : (extend K L).nonarchAbsVal ↦ u'.val y) ⟨u, hu⟩
        fun u' hne ↦ ?_
      obtain ⟨w', hw'⟩ := exists_finitePlace_isEquiv K L u'.property
      refine hw'.eq_one_iff.mpr (hy w' ?_)
      rintro rfl
      exact hne (Subtype.ext ((extend K L).eq_of_mem_nonarchAbsVal_of_isEquiv u'.property hu
        (hw'.trans huw.symm)))
    have hF : ∏ᶠ w' : (ofNumberField L).nonarchAbsVal, w'.val y = w y :=
      (prod_nonarchAbsVal_eq (· y)).trans (finprod_eq_single _ w hy)
    have h1 := (extend K L).product_formula hy0
    have h2 := (ofNumberField L).product_formula hy0
    rw [hE, archAbsVal_eq_of_forall_mem_iff harch] at h1
    rw [hF] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)
  refine ext harch (Set.ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩)
  · obtain ⟨w, hw⟩ := exists_finitePlace_isEquiv K L hu
    rw [key hu w hw]
    exact w.isFinitePlace
  · obtain ⟨w, rfl⟩ := (isFinitePlace_iff u).mp hu
    obtain ⟨u, hu, huw⟩ := exists_mem_nonarchAbsVal_isEquiv K L w
    exact key hu w huw ▸ hu

end Height.GeneralizedGlobalField
