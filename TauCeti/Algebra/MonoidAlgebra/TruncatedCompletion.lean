/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.TruncatedSplit
public import TauCeti.RingTheory.AdicCompletion.SplitQuotient

/-!
# Completion commutes with monomial truncation

The linear splitting of the truncation survives completion, so one can kill
the truncating monomial before or after completion. No finiteness hypothesis
on the monoid or the coefficient ring is needed.
-/

public noncomputable section

namespace AddMonoidAlgebra.Truncated

open Ideal AdicCompletion

variable (A : Type*) [CommRing A] {M : Type*} [AddCommMonoid M] (x : M) (p : ℕ)

local notation "B" => AddMonoidAlgebra A M
local notation "T" => Truncated A x
local notation "I" => span {(p : B)}
local notation "P" => span {(p : T)}

/-- The p-adic completion of a monomial quotient is the quotient by the image of
that monomial in the completed algebra, compatibly with polynomial representatives. -/
theorem exists_completionEquiv :
    ∃ E : (AdicCompletion I B ⧸ span {AdicCompletion.of I B (of' A M x)}) ≃ₐ[A] AdicCompletion P T,
      ∀ b, E (Ideal.Quotient.mk _ (AdicCompletion.of I B b)) =
        AdicCompletion.of P T (Ideal.Quotient.mk _ b) := by
  obtain ⟨s, t, hs, ht⟩ := exists_split A x
  have h := exists_quotientEquiv_of_split (span {(p : A)})
    (Ideal.Quotient.mkₐ A (span {of' A M x})) (of' A M x)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)) s t hs ht
  have hm (U : Type _) [CommRing U] [Algebra A U] :
      Ideal.map (algebraMap A U) (span {(p : A)}) = span {(p : U)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [hm B, hm T] at h
  exact h

end AddMonoidAlgebra.Truncated
