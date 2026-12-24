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
legs. Fusing the two legs into one gives an example in which legwise induction
(`Rep.legwiseInd`) does not commute with fusion:

* the legwise induction of `V` has rank `4`;
* the legwise induction of the fused representation has rank `2`;
* the remaining summand, in which the two legs have different lifts, has rank `2`.
-/

public section

open Rep TauCeti

namespace TauCeti.Examples.RepresentationTheory.LegwiseInduction

universe u v

variable {k : Type u} [Field k] {L Q : Type v} [Group L] [Group Q] {P : Subgroup L} (p : P →* Q)

/-- The map that fuses two legs into one. -/
abbrev fuse : Fin 2 → Fin 1 := fun _ ↦ 0

/-- The map that fuses two legs into one is surjective. -/
theorem fuse_surjective : Function.Surjective fuse := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

variable (k Q) in
/-- The trivial representation of rank one of two legs. -/
noncomputable abbrev V : Rep.{u} k (Fin 2 → Q) := Rep.trivial k (Fin 2 → Q) k

/-- A subgroup of index two has finite index. -/
theorem finiteIndex_of_index_eq_two (h : P.index = 2) : P.FiniteIndex := ⟨by simp [h]⟩

/-- Before fusion the rank is `2 ^ 2 = 4`. -/
theorem finrank_legwiseInd_V (h : P.index = 2) :
    Module.finrank k ((legwiseInd k p (Fin 2)).obj (V k Q)) = 4 := by
  have := finiteIndex_of_index_eq_two h
  rw [finrank_legwiseInd, h]
  simp

/-- After fusion the rank is `2`. -/
theorem finrank_legwiseInd_fuse_V (h : P.index = 2) :
    Module.finrank k ((legwiseInd k p (Fin 1)).obj
      ((resFunctor (funLeftMonoidHom Q fuse)).obj (V k Q))) = 2 := by
  have := finiteIndex_of_index_eq_two h
  rw [finrank_legwiseInd, h]
  simp

/-- The other lifts account for the remaining rank `4 - 2 = 2`. -/
theorem finrank_ker_legwiseFusionRetraction_V (h : P.index = 2) :
    Module.finrank k (LinearMap.ker
      (legwiseFusionRetraction p fuse_surjective (V k Q)).hom.toLinearMap) = 2 := by
  have := finiteIndex_of_index_eq_two h
  rw [finrank_ker_legwiseFusionRetraction, h]
  simp

/-- The fusion map is not an isomorphism. -/
theorem not_isIso_legwiseFusion_app_V (h : P.index = 2) :
    ¬CategoryTheory.IsIso ((legwiseFusion k p fuse).app (V k Q)) := by
  rw [isIso_legwiseFusion_app_iff p fuse_surjective]
  rintro (rfl | hinj)
  · simp at h
  · exact absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide)

end TauCeti.Examples.RepresentationTheory.LegwiseInduction
