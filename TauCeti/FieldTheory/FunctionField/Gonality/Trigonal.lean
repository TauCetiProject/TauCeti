/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo
import TauCeti.FieldTheory.Galois.PrimeDegree

/-!
# Uniqueness of a degree-three rational subfield

Castelnuovo’s inequality (Stichtenoth, Algebraic Function Fields and Codes, Theorem 3.11.3)
implies that two distinct trigonal pencils can occur only in genus at most four.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- In genus at least five, any two rational subfields of index three coincide. -/
theorem adjoin_eq_adjoin_of_finrank_adjoin_eq_three [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 5 ≤ genus k F) {x z : F}
    (hx : Module.finrank k⟮x⟯ F = 3) (hz : Module.finrank k⟮z⟯ F = 3) :
    k⟮z⟯ = k⟮x⟯ := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by rw [hx]; norm_num)
  have : FiniteDimensional k⟮z⟯ F := Module.finite_of_finrank_pos (by rw [hz]; norm_num)
  by_contra hne
  have hp : Nat.Prime (Module.finrank k⟮x⟯ F) := by rw [hx]; exact Nat.prime_three
  have hs := IntermediateField.isSimpleOrder_of_finrank_prime k⟮x⟯ F hp
  have htop : IntermediateField.adjoin k⟮x⟯ (Set.range (algebraMap k⟮z⟯ F)) = ⊤ := by
    rcases hs.eq_bot_or_eq_top
      (IntermediateField.adjoin k⟮x⟯ (Set.range (algebraMap k⟮z⟯ F))) with hbot | htop
    · have hle : k⟮z⟯ ≤ k⟮x⟯ := by
        intro y hy
        have hy' : y ∈ IntermediateField.adjoin k⟮x⟯ (Set.range (algebraMap k⟮z⟯ F)) :=
          IntermediateField.subset_adjoin _ _ ⟨⟨y, hy⟩, rfl⟩
        rw [hbot, IntermediateField.mem_bot] at hy'
        rcases hy' with ⟨a, rfl⟩
        exact a.property
      exact (hne (IntermediateField.eq_of_le_of_finrank_eq' hle (hz.trans hx.symm))).elim
    · exact htop
  have h := genus_le_finrank_mul_genus_add_finrank_mul_genus_add_of_perfectField hF hex htop
  rw [hx, hz, genus_adjoin_simple_eq_zero, genus_adjoin_simple_eq_zero] at h
  omega

end TauCeti
