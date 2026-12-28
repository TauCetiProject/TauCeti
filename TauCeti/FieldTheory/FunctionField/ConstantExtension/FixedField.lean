/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Automorphism
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Fixed fields after extending constants

Let `k` be the exact constant field of `F`, let `K / k` be an algebraic extension and let
`E = F · K`. A finite group `H` of `k`-automorphisms of `F` acts on `E` by extending each
automorphism `K`-linearly (`AlgEquiv.constantExtensionHom`). Forming the fixed field commutes with
the extension of constants: the fixed field of `H` in `E` is `F ^ H · K`
(`TauCeti.fixedField_map_constantExtensionHom`). For a function field this says that quotients by
finite groups of automorphisms are compatible with extension of constants. If `K / k` is separable,
it follows that `E ^ H` over `K` has the genus of `F ^ H` over `k`
(`TauCeti.genus_fixedField_map_constantExtensionHom`).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6.
-/

public section

open IntermediateField

namespace TauCeti

variable {k F K E : Type*} [Field k] [Field F] [Field K] [Field E]
  [Algebra k F] [Algebra k K] [Algebra k E] [Algebra F E] [Algebra K E]
  [IsScalarTower k F E] [IsScalarTower k K E]
  (hex : IsIntegrallyClosedIn k F) (h : constantCompositum F K E = ⊤)
  (H : Subgroup (F ≃ₐ[k] F))

/-- The compositum `F ^ H · K` as an algebra over `F ^ H`. -/
private noncomputable abbrev algebraAdjoinRange : Algebra (fixedField H)
    (IntermediateField.adjoin K (Set.range (algebraMap (fixedField H) E))) :=
  ((algebraMap (fixedField H) E).codRestrict
    (IntermediateField.adjoin K (Set.range (algebraMap (fixedField H) E))).toSubring
    fun x ↦ IntermediateField.subset_adjoin K _ ⟨x, rfl⟩).toAlgebra

/-- **Fixed fields commute with extension of constants**: the field fixed by the extensions to
`E = F · K` of a finite group `H` of automorphisms of `F` is the compositum `F ^ H · K`. -/
theorem fixedField_map_constantExtensionHom [Algebra.IsAlgebraic k K] [Finite H] :
    fixedField (H.map (AlgEquiv.constantExtensionHom hex h)) =
      IntermediateField.adjoin K (Set.range (algebraMap (fixedField H) E)) := by
  set H' := H.map (AlgEquiv.constantExtensionHom hex h)
  set C' := IntermediateField.adjoin K (Set.range (algebraMap (fixedField H) E))
  have hle : C' ≤ fixedField H' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, mem_fixedField_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [AlgEquiv.constantExtensionHom_apply, IsScalarTower.algebraMap_apply (fixedField H) F E,
      AlgEquiv.constantExtension_algebraMap, IntermediateField.algebraMap_apply,
      (mem_fixedField_iff H _).1 x.property σ hσ]
  -- The index of `F ^ H · K` in `E = F · K` is at most that of `F ^ H` in `F`, which is `|H|`.
  let : Algebra (fixedField H) C' := algebraAdjoinRange H
  have : IsScalarTower (fixedField H) C' E := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional (fixedField H) F :=
    .of_finrank_pos (Subgroup.finrank_fixedField_eq_card H ▸ Nat.card_pos)
  let M := (IsScalarTower.toAlgHom (fixedField H) F E).fieldRange
  have hM : IntermediateField.adjoin C' (M : Set E) = ⊤ := by
    rw [constantCompositum_eq_top_iff_adjoin_range_eq_top] at h
    refine IntermediateField.restrictScalars_injective K (top_le_iff.1 (h ▸ ?_))
    exact IntermediateField.adjoin_le_iff.2 fun x hx ↦ IntermediateField.subset_adjoin C' _ hx
  let eM : F ≃ₐ[fixedField H] M := AlgEquiv.ofInjectiveField _
  have : FiniteDimensional (fixedField H) M := .of_surjective eM.toLinearMap eM.surjective
  have hrank : Module.rank C' E ≤ Module.rank (fixedField H) M := by
    have := adjoin_rank_le_of_isAlgebraic_right C' M
    rwa [hM, IntermediateField.rank_top'] at this
  have hlt := Module.rank_lt_aleph0 (fixedField H) M
  have : FiniteDimensional C' E := Module.rank_lt_aleph0_iff.1 (hrank.trans_lt hlt)
  refine (eq_of_le_of_finrank_le' hle ?_).symm
  rw [Subgroup.finrank_fixedField_eq_card H', Subgroup.card_map_of_injective
    (AlgEquiv.constantExtensionHom_injective hex h), ← Subgroup.finrank_fixedField_eq_card H,
    eM.toLinearEquiv.finrank_eq]
  exact Cardinal.toNat_le_toNat hrank hlt

/-- **The genus of a quotient is unchanged by a separable extension of constants**: if a finite
group `H` acts on a function field `F` with exact constant field `k`, the fixed field of `H` in
`E = F · K`, over `K`, has the genus of the fixed field of `H` in `F`, over `k`. -/
theorem genus_fixedField_map_constantExtensionHom [Algebra.IsSeparable k K] [Finite H]
    (hF : IsFunctionField k F) :
    genus K (fixedField (H.map (AlgEquiv.constantExtensionHom hex h))) =
      genus k (fixedField H) := by
  rw [fixedField_map_constantExtensionHom hex h H]
  set C' := IntermediateField.adjoin K (Set.range (algebraMap (fixedField H) E))
  let : Algebra (fixedField H) C' := algebraAdjoinRange H
  have : IsScalarTower (fixedField H) C' E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k (fixedField H) C' := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    rw [← IntermediateField.algebraMap_apply C', ← IntermediateField.algebraMap_apply C',
      ← IsScalarTower.algebraMap_apply (fixedField H) C' E, IsScalarTower.algebraMap_apply k K C',
      ← IsScalarTower.algebraMap_apply K C' E, ← IsScalarTower.algebraMap_apply k K E,
      ← IsScalarTower.algebraMap_apply k (fixedField H) E]
  refine genus_eq_genus_of_constantCompositum_eq_top (hF.fixedField H)
    ((fixedField H).val.isIntegrallyClosedIn (fixedField H).val.injective hex) ?_
  -- `C'` is generated over `K` by the image of `F ^ H`, by definition.
  rw [constantCompositum_eq_top_iff_adjoin_range_eq_top]
  apply IntermediateField.map_injective C'.val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

end TauCeti
