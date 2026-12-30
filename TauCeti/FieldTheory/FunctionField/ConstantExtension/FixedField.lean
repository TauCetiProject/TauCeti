/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Automorphism
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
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

/-- **Fixed fields commute with extension of constants**: the field fixed by the extensions to
`E = F · K` of a finite group `H` of automorphisms of `F` is the compositum `F ^ H · K`. -/
theorem fixedField_map_constantExtensionHom [Algebra.IsAlgebraic k K] [Finite H] :
    fixedField (H.map (AlgEquiv.constantExtensionHom hex h)) =
      constantCompositum K (fixedField H) E := by
  set H' := H.map (AlgEquiv.constantExtensionHom hex h)
  set C' := constantCompositum K (fixedField H) E
  have hle : C' ≤ fixedField H' := by
    refine (constantCompositum_le_iff ..).2 fun x ↦ (mem_fixedField_iff H' _).2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [AlgEquiv.constantExtensionHom_apply, IsScalarTower.algebraMap_apply (fixedField H) F E,
      AlgEquiv.constantExtension_algebraMap, IntermediateField.algebraMap_apply,
      (mem_fixedField_iff H _).1 x.property σ hσ]
  -- `E` is the compositum of `F ^ H · K` and `F`, so `[E : F ^ H · K] ≤ [F : F ^ H]`.
  let : Algebra (fixedField H) C' := constantCompositumAlgebra K (fixedField H) E
  have : IsScalarTower (fixedField H) C' E := isScalarTower_constantCompositum K (fixedField H) E
  have hC' : constantCompositum C' F E = ⊤ := constantCompositum_eq_top_of_eq_top K F E C' <| by
    rwa [constantCompositum_def, ← constantCompositum_eq_top_iff_adjoin_range_eq_top]
  have := finiteDimensional_of_constantCompositum_eq_top (k := fixedField H) hC'
  have hrank := finrank_le_finrank_of_constantCompositum_eq_top (k := fixedField H) hC'
  refine (eq_of_le_of_finrank_le' hle ?_).symm
  rwa [Subgroup.finrank_fixedField_eq_card H', Subgroup.card_map_of_injective
    (AlgEquiv.constantExtensionHom_injective hex h), ← Subgroup.finrank_fixedField_eq_card H]

/-- **The genus of a quotient is unchanged by a separable extension of constants**: if a finite
group `H` acts on a function field `F` with exact constant field `k`, the fixed field of `H` in
`E = F · K`, over `K`, has the genus of the fixed field of `H` in `F`, over `k`. -/
theorem genus_fixedField_map_constantExtensionHom [Algebra.IsSeparable k K] [Finite H]
    (hF : IsFunctionField k F) :
    genus K (fixedField (H.map (AlgEquiv.constantExtensionHom hex h))) =
      genus k (fixedField H) := by
  rw [fixedField_map_constantExtensionHom hex h H]
  let C' := constantCompositum K (fixedField H) E
  let : Algebra (fixedField H) C' := constantCompositumAlgebra K (fixedField H) E
  have : IsScalarTower (fixedField H) C' E := isScalarTower_constantCompositum K (fixedField H) E
  have : IsScalarTower k C' E := .to₁₃₄ k K C' E
  have : IsScalarTower k (fixedField H) C' := .to₁₂₃ k (fixedField H) C' E
  refine genus_eq_genus_of_constantCompositum_eq_top (hF.fixedField H)
    ((fixedField H).val.isIntegrallyClosedIn (fixedField H).val.injective hex) ?_
  rw [constantCompositum_eq_top_iff_adjoin_range_eq_top, ← constantCompositum_def]
  exact (constantCompositum_eq_top_iff K (fixedField H) E C').2 rfl

end TauCeti
