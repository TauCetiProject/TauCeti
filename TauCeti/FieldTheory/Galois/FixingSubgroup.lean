/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.FiberProduct

/-!
# Restriction on a fixing subgroup

In a Galois extension `E/F`, restriction to a normal subfield `K/F` on the subgroup fixing
`M` is bijective exactly when `E` is the compositum of `K` and `M` and they meet only in `F`.
The criterion uses the Galois correspondence, with no finiteness restriction on `E/F`.
-/

public section

open IntermediateField

namespace AlgHom

variable {F E K : Type*} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  (f : K →ₐ[F] E) [Normal F K] (M : IntermediateField F E)

/-- Restriction on the subgroup fixing `M` has trivial kernel precisely when `M` and the
embedded subfield generate the ambient Galois extension. -/
theorem restrictNormalHom_fixingSubgroup_injective_iff [IsGalois F E] :
    Function.Injective (f.restrictNormalHom.domRestrict M.fixingSubgroup) ↔
      f.fieldRange ⊔ M = ⊤ := by
  rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict,
    Subgroup.subgroupOf_eq_bot, disjoint_iff, f.ker_restrictNormalHom, ← fixingSubgroup_sup,
    ← fixingSubgroup_top]
  exact (Function.LeftInverse.injective (g := fixedField) (f := fixingSubgroup)
    fun L : IntermediateField F E ↦ InfiniteGalois.fixedField_fixingSubgroup L).eq_iff

/-- Restriction on the subgroup fixing `M` is onto precisely when the embedded subfield meets
`M` only in the base field. -/
theorem restrictNormalHom_fixingSubgroup_surjective_iff [IsGalois F E] :
    Function.Surjective (f.restrictNormalHom.domRestrict M.fixingSubgroup) ↔
      f.fieldRange ⊓ M = ⊥ := by
  rw [← MonoidHom.range_eq_top, MonoidHom.domRestrict_range,
    ← (Subgroup.comap_injective f.restrictNormalHom_surjective).eq_iff,
    Subgroup.comap_map_eq, Subgroup.comap_top, f.ker_restrictNormalHom,
    ← fixingSubgroup_inf_of_normal_right, inf_comm M, ← fixingSubgroup_bot]
  exact (Function.LeftInverse.injective (g := fixedField) (f := fixingSubgroup)
    fun L : IntermediateField F E ↦ InfiniteGalois.fixedField_fixingSubgroup L).eq_iff

end AlgHom
