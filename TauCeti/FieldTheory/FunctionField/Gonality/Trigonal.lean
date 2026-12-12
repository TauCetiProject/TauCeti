/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.Castelnuovo
import TauCeti.FieldTheory.IntermediateField.Adjoin.PrimeDegree

/-!
# Uniqueness of a degree-three rational subfield

Castelnuovo's inequality (Stichtenoth, Algebraic Function Fields and Codes, Theorem 3.11.3)
bounds the genus in terms of the degrees of two rational pencils when the first has prime
degree and the second does not factor through it. In particular, two distinct trigonal
pencils can occur only in genus at most four.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- For a prime-degree rational pencil and another finite-degree rational pencil that does not
factor through it, the genus is at most `(p - 1) * (q - 1)`, where `p` and `q` are their
respective degrees. -/
theorem genus_le_of_finrank_prime_of_not_le [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x z : F} (hp : (Module.finrank k⟮x⟯ F).Prime)
    (h : ¬ k⟮z⟯ ≤ k⟮x⟯) :
    genus k F ≤ (Module.finrank k⟮x⟯ F - 1) * (Module.finrank k⟮z⟯ F - 1) := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos hp.pos
  have hz : Transcendental k z := by
    intro hz
    obtain ⟨c, rfl⟩ := hex.isIntegral_iff.mp hz.isIntegral
    exact h (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.algebraMap_mem _ c))
  have : FiniteDimensional k⟮z⟯ F := hF.finiteDimensional_adjoin hz
  simpa only [genus_adjoin_simple_eq_zero, mul_zero, zero_add] using
    genus_le_finrank_mul_genus_add_finrank_mul_genus_add_of_perfectField hF hex
      (IntermediateField.adjoin_range_algebraMap_eq_top_of_finrank_prime hp h)

/-- In genus at least five, any two rational subfields of index three coincide. -/
theorem adjoin_eq_adjoin_of_finrank_adjoin_eq_three [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 5 ≤ genus k F) {x z : F}
    (hx : Module.finrank k⟮x⟯ F = 3) (hz : Module.finrank k⟮z⟯ F = 3) :
    k⟮z⟯ = k⟮x⟯ := by
  have : FiniteDimensional k⟮z⟯ F := Module.finite_of_finrank_pos (by norm_num [hz])
  by_contra hne
  have hp : (Module.finrank k⟮x⟯ F).Prime := hx ▸ Nat.prime_three
  have h := genus_le_of_finrank_prime_of_not_le hF hex hp
    (fun hle ↦ hne (IntermediateField.eq_of_le_of_finrank_eq' hle (hz.trans hx.symm)))
  rw [hx, hz] at h
  omega

end TauCeti
