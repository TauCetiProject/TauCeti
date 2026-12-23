/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.StarAlgebra.GNS.Normed

/-!
# The GNS representation of a positive functional on a Banach star algebra

Let `A` be a unital complex Banach star algebra with continuous involution, and let
`φ : StarPositiveFunctional A` be positive on every square `star a * a`; no continuity of `φ` is
assumed. Applying the real-part bound `TauCeti.StarPositiveFunctional.re_apply_le_of_isSelfAdjoint`
to the positive functional `x ↦ φ (star b * x * b)` at `star a * a` gives

`φ (star b * star a * a * b) ≤ ‖star a * a‖ * φ (star b * b)`

(`TauCeti.StarPositiveFunctional.apply_star_mul_star_mul_mul_le`). Hence left multiplication by
every element acts boundedly on the GNS space (`TauCeti.StarPositiveFunctional.continuous_leftMul`),
so the GNS construction yields a unital `⋆`-representation
`φ.boundedRepresentation φ.continuous_leftMul` of `A` on the Hilbert space `φ.HilbertGNS`, with
cyclic vector `φ.hilbertCyclicVector` realizing `φ`. The operator norm of the image of `a` is at
most `√‖star a * a‖`, and at most `‖a‖` when the involution is isometric.

`TauCeti.StarPositiveFunctional.exists_gns` packages this as the existence of a contractive cyclic
`⋆`-representation on a Hilbert space whose vector functional at the cyclic vector is `φ`. Such a
realization is unique up to a unique unitary, by
`TauCeti.StarPositiveFunctional.existsUnique_hilbertGNSEquiv`. The zero functional is allowed; its
GNS space is zero.

Every statement here is the corresponding statement for continuous positive functionals on
seminormed star algebras in `TauCeti.Analysis.StarAlgebra.GNS.Normed`, applied to `φ`, which is
continuous by `TauCeti.StarPositiveFunctional.continuous`. Completeness of `A` cannot be dropped
without assuming that continuity: on a normed star algebra a positive functional need not be
bounded, and then its GNS operators need not be bounded either.

## References

* M. A. Rieffel, *C⋆-algebras*, Math 208 lectures, UC Berkeley, Spring 2008, notes by
  T. Johnson-Freyd, pp. 10–14.
-/

public section

open scoped ComplexOrder InnerProductSpace

universe u

namespace TauCeti.StarPositiveFunctional

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [CompleteSpace A]
  [StarModule ℂ A] (φ : StarPositiveFunctional A)

section ContinuousStar

variable [ContinuousStar A]

/-- On a unital complex Banach star algebra with continuous involution, left multiplication by
any element is continuous on the GNS space of a positive functional. -/
theorem continuous_leftMul (a : A) : Continuous (φ.leftMul a) :=
  φ.continuous_leftMul_of_continuous φ.continuous a

/-- The GNS representation of a positive functional on a unital complex Banach star algebra with
continuous involution sends `a` to an operator of norm at most `√‖star a * a‖`. -/
theorem norm_boundedRepresentation_le_sqrt (a : A) :
    ‖φ.boundedRepresentation φ.continuous_leftMul a‖ ≤ √‖star a * a‖ :=
  φ.norm_boundedRepresentation_le_sqrt_of_continuous φ.continuous a

end ContinuousStar

section NormedStarGroup

variable [NormedStarGroup A]

/-- The GNS representation of a positive functional on a unital complex Banach star algebra with
isometric involution is contractive. -/
theorem norm_boundedRepresentation_le (a : A) :
    ‖φ.boundedRepresentation φ.continuous_leftMul a‖ ≤ ‖a‖ :=
  φ.norm_boundedRepresentation_le_of_continuous φ.continuous a

/-- **GNS construction for Banach star algebras.** Every positive functional `φ` on a unital
complex Banach star algebra with isometric involution is the vector functional of a contractive
unital `⋆`-representation on a Hilbert space with a cyclic vector. No continuity of `φ` is
assumed. -/
theorem exists_gns :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
      (∀ a, ‖π a‖ ≤ ‖a‖) ∧ DenseRange (fun a => π a ξ) ∧ ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a :=
  φ.exists_gns_of_continuous φ.continuous

end NormedStarGroup

end TauCeti.StarPositiveFunctional
