/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compactness of the additive adelic matrix quotient

The quotient of the adelic matrices by `TauCeti.GlobalNumberFields.principalMatrixSubgroup`
is compact for any row and column index types.
So is the quotient of the adelic matrices given by their archimedean and finite components by
`TauCeti.GlobalNumberFields.principalMatrixProdSubgroup`, the image of the compact set of
`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`.
-/

public section

open NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The additive quotient of adelic matrices by the rational matrices is compact. -/
instance compactSpace_quotient_principalMatrixSubgroup (m n : Type*) :
    CompactSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n) := by
  refine QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ
    (isCompact_closure_matrix_adeleFundamentalDomain K) (Set.eq_univ_of_forall fun M ↦ ?_)
  obtain ⟨T, hT⟩ := (existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K M).exists
  exact Set.mem_add.mpr ⟨M - T.map (algebraMap K 𝔸[K]), subset_closure hT,
    T.map (algebraMap K 𝔸[K]), by simp, sub_add_cancel _ _⟩

/-- **The quotient of the adelic matrices by the matrices over `K` is compact**: it is the image of
the compact set of `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`. -/
instance compactSpace_quotient_principalMatrixProdSubgroup (ι κ : Type*) :
    CompactSpace ((Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K ι κ) := by
  obtain ⟨C, hC, hcover⟩ := exists_isCompact_forall_exists_add_map_mem K ι κ
  refine ⟨Set.eq_univ_of_forall (fun x ↦ ?_) ▸ hC.image continuous_quot_mk⟩
  obtain ⟨M, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨q, hq⟩ := hcover M
  exact ⟨_, hq, QuotientAddGroup.mk_add_of_mem M (b := (q.map _, q.map _))
    ((mem_principalMatrixProdSubgroup K).2 ⟨q, rfl⟩)⟩

end TauCeti.GlobalNumberFields
