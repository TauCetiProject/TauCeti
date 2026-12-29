/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Extension.Ext.Basic

/-!
# Invertible classes in the Ext monoid have completely positive lifts

Let `τ : A → 𝓜(ℂ, J) ⧸ J` be the Busby invariant of an extension whose class in the Ext monoid
`CStarExt A J` is invertible. Then some sum `τ ⊞ σ` along a complete pair of isometries `s 0`, `s 1`
lifts to a star homomorphism `Φ : A → 𝓜(ℂ, J)`, and the corner `a ↦ (s 0)⋆ * Φ a * s 0` is a
completely positive contraction which lifts `τ`. So an extension without a completely positive
contractive lift of its Busby invariant has no inverse.

## Main statements

* `TauCeti.BusbySplit.exists_completelyPositiveMap_of_busbySum`: a summand of a split Busby
  invariant has a completely positive contractive lift.
* `TauCeti.CStarExt.exists_completelyPositiveMap_of_isAddUnit`: a Busby invariant with invertible
  class has a completely positive contractive lift.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 15.7.
* W. Arveson, *Notes on extensions of C*-algebras*, Duke Math. J. 44 (1977), 329–355.
-/

public section

open DoubleCentralizer TwoSidedIdeal.Quotient
open scoped CStarAlgebra MultiplierAlgebra

namespace TauCeti

variable {A J : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra J] [PartialOrder 𝓜(ℂ, J)] [StarOrderedRing 𝓜(ℂ, J)]

/-- **Summands of split Busby invariants lift to completely positive contractions**, namely to the
corners `a ↦ (s i)⋆ * Φ a * s i` of a star homomorphism `Φ` that lifts the sum. -/
theorem BusbySplit.exists_completelyPositiveMap_of_busbySum {ι : Type*} [Fintype ι]
    {s : ι → 𝓜(ℂ, J)} {hs : IsOrthogonalIsometryFamily s} {τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J}
    (h : BusbySplit (hs.busbySum τ)) (i : ι) :
    ∃ ψ : A →CP 𝓜(ℂ, J), (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧
      ∀ a, TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J) (ψ a) = τ i a := by
  obtain ⟨Φ, hΦ⟩ := busbySplit_iff.1 h
  refine ⟨(CompletelyPositiveMap.conj (s i)).comp (.ofClass Φ), fun a ↦ ?_, fun a ↦ ?_⟩
  · have hs1 : ‖s i‖ ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
      rw [← CStarRing.norm_star_mul_self, hs.star_mul_self]
      exact CStarRing.norm_le_one_of_mem_unitary (one_mem _)) |> (le_abs_self _).trans
    calc ‖_‖ = ‖star (s i) * Φ a * s i‖ := by simp
      _ ≤ ‖star (s i)‖ * ‖Φ a‖ * ‖s i‖ := norm_mul₃_le
      _ ≤ 1 * ‖a‖ * 1 := by
        rw [norm_star]
        gcongr
        exact NonUnitalStarAlgHom.norm_apply_le Φ a
      _ = ‖a‖ := by ring
  · rw [← hs.star_mk_mul_busbySum_apply_mul_mk τ a i, ← hΦ]
    simp

/-- **Invertible extensions have completely positive lifts.** If the class of the Busby invariant
`τ` is invertible in the Ext monoid, then `τ` lifts to a completely positive contraction
`A → 𝓜(ℂ, J)`. -/
theorem CStarExt.exists_completelyPositiveMap_of_isAddUnit [HasCompletePair 𝓜(ℂ, J)]
    {τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J} (h : IsAddUnit (mk τ)) :
    ∃ ψ : A →CP 𝓜(ℂ, J), (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧
      ∀ a, TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J) (ψ a) = τ a := by
  obtain ⟨s, hs⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
  obtain ⟨σ, hσ⟩ := (isAddUnit_mk_iff hs.toIsOrthogonalIsometryFamily).1 h
  exact hσ.exists_completelyPositiveMap_of_busbySum 0

end TauCeti
