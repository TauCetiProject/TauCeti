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
# Affine independence

## Main results

* `TauCeti.affineIndependent_iff_linearIndependent_vsub_vsub`: three points of an affine space
  are affinely independent iff the two vectors from the middle point to the outer points are
  linearly independent.
* `AffineIndependent.eq_of_linearCombination_eq`: for an affinely independent family,
  `Finsupp.linearCombination` is injective on finitely supported weight families with the same
  total weight.
-/

public section

section LinearCombination

variable {k V ι : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- For an affinely independent family `p`, `Finsupp.linearCombination k p` is injective on
finitely supported weight families with the same total weight. -/
theorem AffineIndependent.eq_of_linearCombination_eq {p : ι → V} (hp : AffineIndependent k p)
    {w₁ w₂ : ι →₀ k} (hw : w₁.sum (fun _ c ↦ c) = w₂.sum (fun _ c ↦ c))
    (hpw : Finsupp.linearCombination k p w₁ = Finsupp.linearCombination k p w₂) : w₁ = w₂ := by
  refine sub_eq_zero.1 (Finsupp.ext fun i ↦ by_contra fun hi ↦ hi ?_)
  have h0 : ∑ j ∈ (w₁ - w₂).support, (w₁ - w₂) j = 0 := by
    have : Finsupp.linearCombination k (1 : ι → k) (w₁ - w₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      simpa [Finsupp.linearCombination_apply] using hw
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  have h1 : ∑ j ∈ (w₁ - w₂).support, (w₁ - w₂) j • p j = 0 := by
    have : Finsupp.linearCombination k p (w₁ - w₂) = 0 := by rw [map_sub, hpw, sub_self]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  exact hp.eq_zero_of_sum_eq_zero h0 h1 i (Finsupp.mem_support_iff.2 hi)

end LinearCombination

namespace TauCeti

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- Three points are affinely independent exactly when the two vectors from the middle point to
the outer points are linearly independent. -/
theorem affineIndependent_iff_linearIndependent_vsub_vsub {x y z : P} :
    AffineIndependent k ![x, y, z] ↔ LinearIndependent k ![x -ᵥ y, z -ᵥ y] := by
  rw [affineIndependent_iff_linearIndependent_vsub k _ (1 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (1 : Fin 3))]
  convert Iff.rfl using 2
  funext j
  fin_cases j <;> rfl

end TauCeti
