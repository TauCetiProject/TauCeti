/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices

/-!
# Compactness of the additive adelic matrix quotient

The quotient of the adelic matrices by `TauCeti.GlobalNumberFields.principalMatrixSubgroup`
is compact, in particular the quotient on which the trace characters of square matrices are
defined.
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The additive quotient of adelic matrices by the rational matrices is compact. -/
instance compactSpace_quotient_principalMatrixSubgroup (m n : Type*) :
    CompactSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n) := by
  let q := QuotientAddGroup.mk' (principalMatrixSubgroup K m n)
  have hsurj : q '' closure {M : Matrix m n 𝔸[K] | ∀ i j, M i j ∈ adeleFundamentalDomain K} =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨M, rfl⟩ := QuotientAddGroup.mk'_surjective (principalMatrixSubgroup K m n) x
    obtain ⟨T, hT⟩ := (existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K M).exists
    have hqT : q (T.map (algebraMap K 𝔸[K])) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ((mem_principalMatrixSubgroup K).mpr ⟨T, rfl⟩)
    refine ⟨M - T.map (algebraMap K 𝔸[K]), subset_closure hT, ?_⟩
    rw [map_sub, hqT, sub_zero]
  exact ⟨hsurj ▸ (isCompact_closure_matrix_adeleFundamentalDomain K).image continuous_quot_mk⟩

end TauCeti.GlobalNumberFields
