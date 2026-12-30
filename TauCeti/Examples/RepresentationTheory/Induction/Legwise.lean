/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Legwise

/-!
# Fusing two legs along a subgroup of index two

Let `P` be a subgroup of index two of `L`, for instance the Weil group of a quadratic extension
`E' / E` inside the Weil group of `E`, and let `V` be the trivial representation of rank one of two
legs over a nontrivial commutative ring. Fusing the two legs into one gives an example in which
legwise induction (`Rep.legwiseInd`) does not commute with fusion:

* the legwise induction of `V` has rank `4`;
* the legwise induction of the fused representation has rank `2`;
* over a field, the remaining summand, in which the two legs have different lifts, has rank `2`.
-/

public section

open Rep TauCeti

namespace TauCeti.Examples.RepresentationTheory.LegwiseInduction

universe u v v'

/-- The map that fuses two legs into one. -/
abbrev fuse : Fin 2 → Fin 1 := fun _ ↦ 0

/-- The trivial two-leg representation on the coefficient ring. -/
noncomputable abbrev V (k : Type u) (Q : Type v') [Ring k] [Monoid Q] :
    Rep.{u} k (Fin 2 → Q) := Rep.trivial k (Fin 2 → Q) k

variable {k : Type u} {L : Type v} {Q : Type v'} [Group L] [Group Q]
  {P : Subgroup L} (p : P →* Q)

/-- Before fusion the rank is `2 ^ 2 = 4`. -/
theorem finrank_legwiseInd_V [CommRing k] [Nontrivial k] (h : P.index = 2) :
    Module.finrank k ((legwiseInd k p (Fin 2)).obj (V k Q)) = 4 := by
  simp [h]

/-- After fusion the rank is `2`. -/
theorem finrank_legwiseInd_fuse_V [CommRing k] [Nontrivial k] (h : P.index = 2) :
    Module.finrank k ((legwiseInd k p (Fin 1)).obj
      ((resFunctor (funLeftMonoidHom Q fuse)).obj (V k Q))) = 2 := by
  simp [h]

/-- The other lifts account for the remaining rank `4 - 2 = 2`. -/
theorem finrank_ker_legwiseFusionRetraction_V [Field k] (h : P.index = 2) :
    Module.finrank k (LinearMap.ker
      ((legwiseFusionRetraction k p
        (Function.surjective_to_subsingleton fuse)).app (V k Q)).hom.toLinearMap) = 2 := by
  have : P.FiniteIndex := ⟨by simp [h]⟩
  rw [finrank_ker_legwiseFusionRetraction, h]
  simp

/-- The fusion map is not an isomorphism. -/
theorem not_isIso_legwiseFusion_app_V [CommRing k] [Nontrivial k] (h : P.index = 2) :
    ¬CategoryTheory.IsIso ((legwiseFusion k p fuse).app (V k Q)) := by
  rw [isIso_legwiseFusion_app_iff p (Function.surjective_to_subsingleton fuse)]
  rintro (rfl | hinj)
  · simp at h
  · exact absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide)

end TauCeti.Examples.RepresentationTheory.LegwiseInduction
