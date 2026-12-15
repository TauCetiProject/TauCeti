/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Affine independence of small and coned families

## Main results

* `TauCeti.affineIndependent_iff_linearIndependent_vsub_vsub`: three points of an affine space
  are affinely independent iff the two vectors from the middle point to the outer points are
  linearly independent.
* `TauCeti.affineIndependent_fin_cons`: adding a point in front of a family keeps it affinely
  independent exactly when the point lies outside the affine span of the family. This is the
  affine form of Mathlib's `linearIndependent_fin_cons`; it shows that the cone on a simplex
  with an apex outside its affine span is again a simplex.
-/

public section

namespace TauCeti

variable {k V P : Type*} [AddCommGroup V] [AddTorsor V P]

section Ring

variable [Ring k] [Module k V]

/-- Three points are affinely independent exactly when the two vectors from the middle point to
the outer points are linearly independent. -/
theorem affineIndependent_iff_linearIndependent_vsub_vsub {x y z : P} :
    AffineIndependent k ![x, y, z] ↔ LinearIndependent k ![x -ᵥ y, z -ᵥ y] := by
  rw [affineIndependent_iff_linearIndependent_vsub k _ (1 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (1 : Fin 3))]
  convert Iff.rfl using 2
  funext j
  fin_cases j <;> rfl

end Ring

section DivisionRing

variable [DivisionRing k] [Module k V]

/-- A family with a point added in front is affinely independent exactly when the family is
affinely independent and the new point lies outside its affine span. -/
theorem affineIndependent_fin_cons {n : ℕ} {q : P} {p : Fin n → P} :
    AffineIndependent k (Fin.cons q p : Fin (n + 1) → P) ↔
      AffineIndependent k p ∧ q ∉ affineSpan k (Set.range p) := by
  have himg : (Fin.cons q p : Fin (n + 1) → P) '' {j | j ≠ 0} = Set.range p := by
    ext y
    simp [Fin.exists_fin_succ]
  have hsub : AffineIndependent k (fun j : {j : Fin (n + 1) // j ≠ 0} =>
      (Fin.cons q p : Fin (n + 1) → P) j) ↔ AffineIndependent k p := by
    rw [← affineIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))]
    exact Iff.of_eq (congrArg _ (funext fun i => by simp [finSuccAboveEquiv_apply]))
  refine ⟨fun h => ⟨hsub.1 (h.comp_embedding (Function.Embedding.subtype _)), ?_⟩,
    fun ⟨hp, hq⟩ => (hsub.2 hp).affineIndependent_of_notMem_span (by rwa [himg])⟩
  have h0 := h.notMem_affineSpan_sdiff 0 Set.univ
  rwa [← Set.compl_eq_univ_sdiff, Set.compl_singleton_eq, himg, Fin.cons_zero] at h0

end DivisionRing

end TauCeti
