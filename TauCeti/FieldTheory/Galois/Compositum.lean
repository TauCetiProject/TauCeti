/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Restriction from a compositum

For two towers over a common base, restriction from one side to a normal subextension
on the other side detects the intersection of the two fields. These forms of Mathlib's
`IntermediateField.restrictRestrictAlgEquivMapHom_injective` and
`IntermediateField.restrictRestrictAlgEquivMapHom_surjective` use the given algebra
maps, so they apply directly to Artin symbols over the original fields.
-/

public section

namespace IntermediateField

variable {F K H L : Type*} [Field F] [Field K] [Field H] [Field L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [Normal F H]

/-- Restriction is injective when the images of the two fields generate the top field. -/
theorem restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top
    (hs : (IsScalarTower.toAlgHom F K L).fieldRange ⊔
      (IsScalarTower.toAlgHom F H L).fieldRange = ⊤) :
    Function.Injective (restrictRestrictAlgEquivMapHom F H K L) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_
  rw [restrictRestrictAlgEquivMapHom_eq_restrictNormal] at hσ
  refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top
    ((AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top _).mpr hs) ?_
  rintro _ ⟨x, rfl⟩
  have h := (σ.restrictScalars F).restrictNormal_commutes H x
  rw [hσ, AlgEquiv.one_apply, AlgEquiv.restrictScalars_apply] at h
  exact h.symm

/-- The subfield of `H` fixed by the restrictions of `Gal(L/K)` consists of exactly those
elements whose images in `L` come from `K`. -/
theorem fixedField_range_restrictRestrictAlgEquivMapHom [IsGalois K L] :
    fixedField (restrictRestrictAlgEquivMapHom F H K L).range =
      (IsScalarTower.toAlgHom F K L).fieldRange.comap (IsScalarTower.toAlgHom F H L) := by
  ext x
  rw [mem_fixedField_iff, mem_comap, AlgHom.mem_fieldRange']
  -- The underlying functions of the two tower homomorphisms are the algebra maps.
  refine Iff.trans ?_
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (algebraMap H L x)).symm
  simp only [MonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    restrictRestrictAlgEquivMapHom_eq_restrictNormal]
  exact forall_congr' fun σ ↦ by
    rw [← (algebraMap H L).injective.eq_iff, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply]

end IntermediateField
