/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Presheaf.PadicLift
public import TauCeti.Algebra.Category.Ring.WittVector
import Mathlib.RingTheory.WittVector.Complete
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Truncated.Truncation

/-!
# Witt vectors of perfect rings are `p`-adic lifts

The reductions `W(A) → A` and, for `m ≠ 0`, `W_m(A) → A` of the presheaves of Witt vectors and
truncated Witt vectors on perfect affine schemes are `p`-adic lifts (`TauCeti.IsPadicLift`).

## Main statements

* `TauCeti.PerfectFpRingCat.isPadicLift_wittReduction`
* `TauCeti.PerfectFpRingCat.isPadicLift_truncatedWittReduction`

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, file
  `AlgebraicGeometry/Descent/Perfection/VStack/WittVector/PadicLift.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PerfectFpRingCat

variable (p : ℕ) [Fact p.Prime]

/-- The reduction `W(A) → A` of Witt vectors of perfect rings of characteristic `p` is a `p`-adic
lift. -/
theorem isPadicLift_wittReduction : IsPadicLift (wittReduction.{u} p) p where
  surjective Y := by rw [wittReduction_app_hom]; exact WittVector.constantCoeff_surjective p
  dvd Y a h := by
    rw [wittReduction_app_hom] at h
    -- Identify the presheaf value with its coefficient ring for divisibility.
    change WittVector p Y.unop.obj at a
    change (p : WittVector p Y.unop.obj) ∣ a
    apply Ideal.mem_span_singleton.mp
    rw [← WittVector.ker_constantCoeff_of_natCast_eq_zero Y.unop.natCast_eq_zero]
    exact h
  natCast_eq_zero Y := Y.unop.natCast_eq_zero
  isAdicComplete Y := by
    -- Unfold the presheaf value to use the ring completeness criterion.
    change IsAdicComplete (Ideal.span {(p : WittVector p Y.unop.obj)}) (WittVector p Y.unop.obj)
    rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out Y.unop.natCast_eq_zero with _ | _ <;>
      infer_instance
  pow_eq_zero_or_dvd k := by
    refine .inr fun Y a h ↦ ?_
    -- State divisibility in the Witt ring to use regularity of p.
    change (p : WittVector p Y.unop.obj) ∣ a
    rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out Y.unop.natCast_eq_zero with _ | _
    · exact ⟨0, Subsingleton.elim _ _⟩
    have ha : a = 0 := (WittVector.isRegular_natCast (p := p) (R := Y.unop.obj)).left.pow k
      (h.trans (mul_zero _).symm)
    exact ha ▸ dvd_zero _

/-- The reduction `W_m(A) → A` of truncated Witt vectors of length `m ≠ 0` of perfect rings of
characteristic `p` is a `p`-adic lift. -/
theorem isPadicLift_truncatedWittReduction (m : ℕ) [NeZero m] :
    IsPadicLift (truncatedWittReduction.{u} p m) p where
  surjective Y := by
    rw [truncatedWittReduction_app_hom]
    exact TruncatedWittVector.constantCoeff_surjective
  dvd Y a h := by
    rw [truncatedWittReduction_app_hom] at h
    -- Identify the presheaf value with its coefficient ring for divisibility.
    change TruncatedWittVector p m Y.unop.obj at a
    change (p : TruncatedWittVector p m Y.unop.obj) ∣ a
    rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out Y.unop.natCast_eq_zero with _ | _
    · exact ⟨0, Subsingleton.elim _ _⟩
    rw [← Ideal.mem_span_singleton, ← TruncatedWittVector.ker_constantCoeff]
    exact h
  natCast_eq_zero Y := Y.unop.natCast_eq_zero
  isAdicComplete Y := by
    -- Unfold the presheaf value to use the ring completeness criterion.
    change IsAdicComplete (Ideal.span {(p : TruncatedWittVector p m Y.unop.obj)})
      (TruncatedWittVector p m Y.unop.obj)
    apply isAdicComplete_of_pow_smul_eq_bot (k := m)
    rw [Ideal.span_singleton_pow, TruncatedWittVector.natCast_pow_eq_zero Y.unop.natCast_eq_zero]
    simp
  pow_eq_zero_or_dvd k := by
    rcases lt_or_ge k m with hk | hk
    · exact .inr fun Y _ h ↦
        TruncatedWittVector.natCast_dvd_of_pow_mul_eq_zero Y.unop.natCast_eq_zero hk h
    · exact .inl fun Y ↦ pow_eq_zero_of_le hk
        (TruncatedWittVector.natCast_pow_eq_zero Y.unop.natCast_eq_zero m)

end TauCeti.PerfectFpRingCat
