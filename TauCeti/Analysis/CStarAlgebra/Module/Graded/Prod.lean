/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod.Map
public import TauCeti.Analysis.CStarAlgebra.Module.Graded

/-!
# The direct sum of two graded Hilbert C⋆-modules

Gradings `S` of `E` and `S'` of `F` over the same graded coefficient algebra `(A, γ)` give the
grading `S ⊕ S'` of the direct sum `C⋆ᵐᵒᵈ(A, E × F)`, `(x, y) ↦ (S x, S' y)`. A block-diagonal
operator is graded blockwise, so it is even, or odd, exactly when both blocks are. For a grading
`S` of `E`, the exchange of the two copies of `E` in `(E, S) ⊕ (E, -S)` is odd.

## Main declarations

* `TauCeti.CStarModuleGrading.prod S S'`: the direct sum of two gradings, with `neg_prod` and its
  transport along the unitaries of the direct sum (`map_prodCongr`, `map_prodComm`,
  `map_prodAssoc`, `map_prodSubsingleton`).
* `TauCeti.CStarModuleGrading.operatorGrading_prod_prodMap`: the grading of block-diagonal
  operators, with the parity criteria `prodMap_mem_even_iff` and `prodMap_mem_odd_iff`.
* `TauCeti.CStarModuleGrading.toAdjointableMap_prodComm_mem_odd`: the exchange of the two copies of
  `E` is odd for `S ⊕ (-S)`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1 (graded C⋆-algebras).
-/

public section

open WithCStarModule
open scoped WithCStarModule

namespace TauCeti.CStarModuleGrading

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} {E E' F F' G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul A E'] [CStarModule A E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-- The direct sum `(x, y) ↦ (S x, S' y)` of two gradings over the same graded coefficient
algebra. -/
noncomputable def prod (S : CStarModuleGrading γ E) (S' : CStarModuleGrading γ F) :
    CStarModuleGrading γ C⋆ᵐᵒᵈ(A, E × F) where
  toLinearMap := (WithCStarModule.linearEquiv ℂ A (E × F)).symm.toLinearMap ∘ₗ
    S.toLinearMap.prodMap S'.toLinearMap ∘ₗ (WithCStarModule.linearEquiv ℂ A (E × F)).toLinearMap
  apply_apply' z := (equiv A (E × F)).injective <| Prod.ext (by simp) (by simp)
  map_smul_coeff' a z := (equiv A (E × F)).injective <| Prod.ext (by simp) (by simp)
  inner_map_map' z w := by simp [prod_inner]

variable (S : CStarModuleGrading γ E) (S' : CStarModuleGrading γ F)

@[simp]
theorem prod_apply (z : C⋆ᵐᵒᵈ(A, E × F)) :
    S.prod S' z = (equiv A (E × F)).symm (S z.1, S' z.2) :=
  (rfl)

/-- The opposite of a direct sum of gradings is the direct sum of the opposites. -/
theorem neg_prod : -(S.prod S') = (-S).prod (-S') :=
  ext fun _ ↦ (equiv A (E × F)).injective <| Prod.ext (by simp) (by simp)

/-! ### Transport along the unitaries of the direct sum -/

@[simp]
theorem map_prodCongr (U : CStarModuleUnitary A E E') (V : CStarModuleUnitary A F F') :
    (S.prod S').map (.prodCongr U V) = (S.map U).prod (S'.map V) :=
  ext fun _ ↦ by simp

@[simp]
theorem map_prodComm : (S.prod S').map (.prodComm A E F) = S'.prod S :=
  ext fun _ ↦ by simp

@[simp]
theorem map_prodAssoc (S'' : CStarModuleGrading γ G) :
    ((S.prod S').prod S'').map (.prodAssoc A E F G) = S.prod (S'.prod S'') :=
  ext fun _ ↦ by simp

@[simp]
theorem map_prodSubsingleton [Subsingleton F] :
    (S.prod S').map (.prodSubsingleton A E F) = S :=
  ext fun _ ↦ by simp

/-! ### Block-diagonal operators -/

/-- The grading of a block-diagonal operator is taken blockwise. -/
@[simp]
theorem operatorGrading_prod_prodMap (T : AdjointableMap A E E) (U : AdjointableMap A F F) :
    (S.prod S').operatorGrading (.prodMap T U) =
      .prodMap (S.operatorGrading T) (S'.operatorGrading U) :=
  AdjointableMap.ext fun _ ↦ by simp

variable {S S'} {T : AdjointableMap A E E} {U : AdjointableMap A F F}

/-- A block-diagonal operator is even if and only if both blocks are. -/
theorem prodMap_mem_even_iff : T.prodMap U ∈ (S.prod S').operatorGrading.even ↔
    T ∈ S.operatorGrading.even ∧ U ∈ S'.operatorGrading.even := by
  simp only [StarGrading.mem_even, operatorGrading_prod_prodMap, AdjointableMap.prodMap_inj]

/-- A block-diagonal operator is odd if and only if both blocks are. -/
theorem prodMap_mem_odd_iff : T.prodMap U ∈ (S.prod S').operatorGrading.odd ↔
    T ∈ S.operatorGrading.odd ∧ U ∈ S'.operatorGrading.odd := by
  simp only [StarGrading.mem_odd, operatorGrading_prod_prodMap, AdjointableMap.neg_prodMap,
    AdjointableMap.prodMap_inj]

variable (S) in
/-- The exchange `(x, y) ↦ (y, x)` of the two copies of `E` in `(E, S) ⊕ (E, -S)` is odd. -/
theorem toAdjointableMap_prodComm_mem_odd :
    (CStarModuleUnitary.prodComm A E E).toAdjointableMap ∈ (S.prod (-S)).operatorGrading.odd :=
  mem_odd_operatorGrading_iff.2 fun _ ↦
    (equiv A (E × E)).injective <| Prod.ext (by simp) (by simp)

end TauCeti.CStarModuleGrading
