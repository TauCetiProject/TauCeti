/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Bounded

/-!
# Checks: bounded spectral sequences

* At `(p, q) = (1, 0)` of a first-quadrant `E₂` cohomological spectral sequence, the leaving
  differential of the page `r ≥ 2` lands at `q = 1 - r < 0` and the entering one starts at
  `p = 1 - r < 0`, so the position stabilises from the page `2`: `E_2^{1,0} = E_∞^{1,0}`, as
  `r > max 1 (0 + 1)` predicts.
* A spectral sequence whose first page is zero is bounded, with any bounds, so it is regular and
  coregular at every position.
-/

public section

open CategoryTheory Limits TauCeti

namespace TauCeti.Examples.BoundedSpectralSequence

variable {C : Type*} [Category* C] [Abelian C]

/-- In a first-quadrant `E₂` cohomological spectral sequence, the position `(1, 0)` stabilises from
the page `2`. -/
example (E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2)
    (hE : ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 → IsZero ((E.page 2).X pq)) :
    E.StabilisesAt (1, 0) 2 le_rfl :=
  E.stabilisesAt_of_firstQuadrant hE (1, 0) 2 le_rfl (by simp)

/-- A spectral sequence whose first page vanishes is regular and coregular at every position, for
any bidegree assignment. -/
example {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ} (E : SpectralSequence C c r₀)
    (A : BidegreeAssignment c r₀) (hE : ∀ pq, IsZero ((E.page r₀).X pq)) (pq : κ) :
    E.IsRegularAt pq ∧ E.IsCoregularAt pq :=
  ⟨E.isRegularAt_of_boundedBelow A (fun _ ↦ 0) (fun pq _ ↦ hE pq) pq,
    E.isCoregularAt_of_boundedAbove A (fun _ ↦ 0) (fun pq _ ↦ hE pq) pq⟩

end TauCeti.Examples.BoundedSpectralSequence
