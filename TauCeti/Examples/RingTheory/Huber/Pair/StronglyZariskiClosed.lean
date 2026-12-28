/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.StronglyZariskiClosed.BaseChange

/-!
# Checks for strongly Zariski closed morphisms

The base change of a quotient by an ideal is computed with its kernel, and the coprojection is
evaluated on a sum of two terms. A strict enlargement of the plus ring on the same ring is not
strongly Zariski closed, although its ring map is bijective.
-/

public section

open TensorProduct

namespace TauCeti.Huber.StronglyZariskiClosedChecks

section BaseChange

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
  [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T2Space C] [IsAdicHom (algebraMap A C)]
  (J : Ideal A) [T0Space (A ⧸ J)] [BaireSpace (A ⧸ J)] [IsAdicHom (algebraMap A (A ⧸ J))]

/-- The quotient pair `(A, A⁺) → (A ⧸ J, (A ⧸ J)⁺)` stays strongly Zariski closed after completed
base change to `(C, C⁺)`. -/
example (S : Pair A) (U : Pair C) (hplus : S.plus ≤ U.plus.comap (algebraMap A C)) :
    (Pair.completedTensor.inr A (S.quotient J) U).IsStronglyZariskiClosed :=
  Pair.completedTensor.isStronglyZariskiClosed_inr U hplus
    (Pair.Hom.isStronglyZariskiClosed_quotientHom S J) (by simp [Ideal.Quotient.algebraMap_eq])

/-- The kernel of `C → (A ⧸ J) ⊗̂_A C` is the closure of `J C`. -/
example : RingHom.ker (CompletedTensor.inr A (A ⧸ J) C) = (J.map (algebraMap A C)).closure := by
  have h : IsOpenQuotientMap (algebraMap A (A ⧸ J)) := by
    simpa [Ideal.Quotient.algebraMap_eq] using QuotientRing.isOpenQuotientMap_mk J
  rw [CompletedTensor.ker_inr C h, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]

/-- The coprojection sends `c + d` to the completion of `1 ⊗ c + 1 ⊗ d`. -/
example (c d : C) : CompletedTensor.inr A (A ⧸ J) C (c + d) =
    CompletedTensor.toCompletion A (A ⧸ J) C (1 ⊗ₜ c + 1 ⊗ₜ d) := by
  simp

end BaseChange

/-- A morphism of Huber pairs over the identity of the ring is strongly Zariski closed only if the
two plus rings agree. So a strict enlargement of the plus ring is not strongly Zariski closed. -/
example {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {S T : Pair A} (f : Pair.Hom S T) (hf : f.toRingHom = RingHom.id A) (hlt : S.plus < T.plus) :
    ¬ f.IsStronglyZariskiClosed := by
  intro h
  refine hlt.not_ge fun b hb ↦ ?_
  have hint := h.mem_plus_iff.mp hb
  rw [hf, Subring.map_id] at hint
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  exact a.property

end TauCeti.Huber.StronglyZariskiClosedChecks
