/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.RingTheory.Idempotents.Refinement

/-!
# Sector idempotents of commuting matrix families

For a finite pairwise commuting family `P : ι → Matrix n n R` of idempotent matrices, the sector
elements `TauCeti.projSector P hcomm S` from `TauCeti.RingTheory.Idempotents.Refinement` project
onto the vectors annihilated by `P i` for `i ∈ S` and fixed by `P i` for `i ∉ S`.

## Main results

* `TauCeti.projSector_mulVec_eq_self_iff`: characterization of the vectors fixed by
  `projSector P hcomm S`.
-/

public section

open Matrix

namespace TauCeti

/-- Characterization of the fixed vectors of a commuting-family matrix sector idempotent. -/
theorem projSector_mulVec_eq_self_iff {ι n R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Ring R] {P : ι → Matrix n n R}
    (hcomm : ∀ i j, Commute (P i) (P j)) (hidem : ∀ i, IsIdempotentElem (P i))
    (S : Finset ι) (ψ : n → R) :
    projSector P hcomm S *ᵥ ψ = ψ ↔
      ∀ i : ι, P i *ᵥ ψ = if i ∈ S then 0 else ψ := by
  constructor
  · intro h i
    rw [← h, Matrix.mulVec_mulVec, mul_projSector hcomm S (hidem i)]
    by_cases hi : i ∈ S <;> simp [hi, h]
  · intro h
    rw [projSector_def]
    refine Finset.noncommProd_induction _ _ _ (fun x => x *ᵥ ψ = ψ)
      (fun x y hx hy => by rw [← Matrix.mulVec_mulVec, hy, hx]) (Matrix.one_mulVec ψ)
      fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, Matrix.sub_mulVec, Matrix.one_mulVec, h i]
    · simp [hi, h i]

end TauCeti
