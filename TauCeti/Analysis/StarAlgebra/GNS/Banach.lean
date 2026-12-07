/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.StarAlgebra.GNS.AutomaticContinuity
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded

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

Completeness of `A` cannot be dropped: on a normed star algebra a positive functional need not be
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

omit [StarModule ℂ A] in
/-- On a unital complex Banach star algebra with continuous involution, a positive functional
satisfies `φ (star b * star a * a * b) ≤ ‖star a * a‖ * φ (star b * b)`. -/
theorem apply_star_mul_star_mul_mul_le (a b : A) :
    φ (star b * star a * a * b) ≤ (‖star a * a‖ : ℂ) * φ (star b * b) := by
  -- The compression `x ↦ φ (star b * x * b)` is again a positive functional.
  let ψ : StarPositiveFunctional A :=
    { toLinearMap := φ.toLinearMap ∘ₗ (LinearMap.mulRight ℂ b ∘ₗ LinearMap.mulLeft ℂ (star b))
      square_nonneg x := by
        simpa [mul_assoc] using φ.square_nonneg (x * b) }
  have hψ (x : A) : ψ x = φ (star b * x * b) := by simp [ψ]
  have hre := ψ.re_apply_le_of_isSelfAdjoint (IsSelfAdjoint.star_mul_self a)
  rw [hψ, hψ, mul_one] at hre
  have him₁ : (φ (star b * star a * a * b)).im = 0 := by
    simpa [mul_assoc] using (φ.square_nonneg (a * b)).2.symm
  have him₂ : (φ (star b * b)).im = 0 := (φ.square_nonneg b).2.symm
  rw [Complex.le_def, Complex.re_ofReal_mul, Complex.im_ofReal_mul, him₁, him₂, mul_zero]
  exact ⟨by simpa [mul_assoc] using hre, rfl⟩

/-- On a unital complex Banach star algebra with continuous involution, left multiplication by
any element is continuous on the GNS space of a positive functional. -/
theorem continuous_leftMul (a : A) : Continuous (φ.leftMul a) := by
  refine (φ.continuous_leftMul_iff a).mpr ⟨√‖star a * a‖, Real.sqrt_nonneg _, fun b => ?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  exact φ.apply_star_mul_star_mul_mul_le a b

/-- The GNS representation of a positive functional on a unital complex Banach star algebra with
continuous involution sends `a` to an operator of norm at most `√‖star a * a‖`. -/
theorem norm_boundedRepresentation_le_sqrt (a : A) :
    ‖φ.boundedRepresentation φ.continuous_leftMul a‖ ≤ √‖star a * a‖ := by
  rw [boundedRepresentation_apply, φ.norm_hilbertLeftMul_le_iff _ (Real.sqrt_nonneg _)]
  intro b
  rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  exact φ.apply_star_mul_star_mul_mul_le a b

end ContinuousStar

section NormedStarGroup

variable [NormedStarGroup A]

/-- The GNS representation of a positive functional on a unital complex Banach star algebra with
isometric involution is contractive. -/
theorem norm_boundedRepresentation_le (a : A) :
    ‖φ.boundedRepresentation φ.continuous_leftMul a‖ ≤ ‖a‖ := by
  refine (φ.norm_boundedRepresentation_le_sqrt a).trans (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩)
  simpa only [norm_star, pow_two] using norm_mul_le (star a) a

/-- **GNS construction for Banach star algebras.** Every positive functional `φ` on a unital
complex Banach star algebra with isometric involution is the vector functional of a contractive
unital `⋆`-representation on a Hilbert space with a cyclic vector. No continuity of `φ` is
assumed. -/
theorem exists_gns :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H),
      (∀ a, ‖π a‖ ≤ ‖a‖) ∧ DenseRange (fun a => π a ξ) ∧ ∀ a, ⟪ξ, π a ξ⟫_ℂ = φ a :=
  ⟨φ.HilbertGNS, inferInstance, inferInstance, inferInstance,
    φ.boundedRepresentation φ.continuous_leftMul, φ.hilbertCyclicVector,
    φ.norm_boundedRepresentation_le, φ.denseRange_boundedRepresentation_hilbertCyclicVector _,
    fun a => by simp⟩

end NormedStarGroup

end TauCeti.StarPositiveFunctional
