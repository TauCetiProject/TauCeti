/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ArithmeticExactSequence

/-!
# The arithmetic fundamental group sequence of a point

For `X = Spec k`, the geometric fundamental group in the arithmetic fundamental group sequence is
trivial, and the homomorphism to the fundamental group of `Spec k` is an isomorphism.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry PreGaloisCategory TauCeti.FiniteEtaleScheme

namespace TauCeti.ArithmeticExactSequenceExamples

variable {Ω k K : Type u} [Field Ω] [IsSepClosed Ω] [Field k] [Field K] [IsSepClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K]

/-- For `X = Spec k`, the scheme `X_K` is a point. -/
instance instConnectedSpacePullbackId :
    ConnectedSpace ↥(Limits.pullback (𝟙 (Spec (.of k))) (Spec.algebraMap k K)) :=
  (Limits.pullback.snd (𝟙 (Spec (.of k))) (Spec.algebraMap k K)).homeomorph.symm.surjective
    |>.connectedSpace (Homeomorph.continuous _)

/-- For `X = Spec k`, the homomorphism `π₁(X, x) → π₁(Spec k, x)` is bijective. -/
example (y : Spec (.of Ω) ⟶ Spec (.of k)) :
    Function.Bijective (mapAutFiber (𝟙 (Spec (.of k))) (Category.comp_id y)) := by
  have h : ⇑(mapAutFiber (𝟙 (Spec (.of k))) (Category.comp_id y)) = id :=
    funext fun σ ↦ by simp [mapAutFiber_id]
  exact h ▸ Function.bijective_id

/-- For `X = Spec k`, exactness shows that the geometric fundamental group is trivial. -/
example (x : Spec (.of Ω) ⟶ Limits.pullback (𝟙 (Spec (.of k))) (Spec.algebraMap k K)) :
    Subsingleton (Aut (fiber x)) := by
  have h := arithmeticExactSequence (𝟙 (Spec (.of k))) (x := x) rfl (Category.comp_id _)
  refine subsingleton_of_forall_eq 1 fun σ ↦ h.isClosedEmbedding.injective ?_
  have hσ := (h.mulExact _).2 ⟨σ, rfl⟩
  exact (by simpa [mapAutFiber_id] using hσ : _ = _).trans (map_one _).symm

end TauCeti.ArithmeticExactSequenceExamples
