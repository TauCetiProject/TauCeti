/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Actions of the Chevalley generators up to signs

Let `V` be a module graded by an abelian group `Q`, with operators `Eᵢ` and `Fᵢ` of degrees `αᵢ` and
`-αᵢ`, and let `pᵢ : Q → ℤ` be additive. For signs `σᵢ` consider the relations `Eᵢ Fⱼ = Fⱼ Eᵢ`,
`i ≠ j`, and `Eᵢ Fᵢ - Fᵢ Eᵢ = σᵢ^(pᵢ(μ) - 1) pᵢ(μ)` on the piece of degree `μ`. The integer on the
right side is the value of the quantum integer `[pᵢ(μ)]` at `v = σᵢ`. Such operators arise from
quantized enveloping algebras at parameters `vᵢ = ±1`.

## Main definitions

* `TauCeti.IsSignedChevalleyAction`: the relations. The Serre relations between the `Eᵢ`, and
  between the `Fᵢ`, are not part of the definition.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33, for the quasi-classical case, in which every `vᵢ` is `±1`.
-/

public section

namespace TauCeti

variable {ι R Q V : Type*} [Semiring R] [AddCommGroup Q] [DecidableEq Q] [AddCommGroup V]
  [Module R V]

/-- Operators `Eᵢ`, `Fᵢ` of degrees `αᵢ`, `-αᵢ` on a graded module that satisfy the relations
between the `Eᵢ` and the `Fⱼ` in a Kac-Moody algebra up to the signs `σᵢ`: `Eᵢ` and `Fⱼ` commute for
`i ≠ j`, and `Eᵢ Fᵢ - Fᵢ Eᵢ` is `σᵢ^(pᵢ(μ) - 1) pᵢ(μ)` on the piece of degree `μ`. -/
structure IsSignedChevalleyAction (α : ι → Q) (p : ι → Q →+ ℤ) (σ : ι → ℤˣ)
    (G : InternalGrading R V Q) (E F : ι → Module.End R V) : Prop where
  /-- `Eᵢ` has degree `αᵢ`. -/
  isHomogeneous_e (i : ι) : LinearMap.IsHomogeneous (E i) G.piece G.piece (α i)
  /-- `Fᵢ` has degree `-αᵢ`. -/
  isHomogeneous_f (i : ι) : LinearMap.IsHomogeneous (F i) G.piece G.piece (-α i)
  /-- `Eᵢ` and `Fⱼ` commute for `i ≠ j`. -/
  e_f_of_ne {i j : ι} (hij : i ≠ j) (x : V) : E i (F j x) = F j (E i x)
  /-- The commutator of `Eᵢ` and `Fᵢ` on the piece of degree `μ`. -/
  e_f_self {μ : Q} {x : V} (hx : x ∈ G.piece μ) (i : ι) :
    E i (F i x) - F i (E i x) = σ i ^ (p i μ - 1) • p i μ • x

end TauCeti
