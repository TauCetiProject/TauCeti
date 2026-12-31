/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Hopf

import TauCeti.Algebra.Group.AddChar.Finsupp
import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Coarsen

/-!
# Homomorphisms from Lusztig's half to a braided bialgebra

Let `A` be an algebra graded by a commutative monoid `G`, with an algebra homomorphism `Δ` to its
braided tensor square for a bicharacter `χ'` on `G`. Let `f` be an algebra homomorphism to `A` from
Lusztig's half for a symmetric matrix `χ`, and suppose that `f` sends the generator `b` to a
primitive element of degree `β b`, with `χ a b = χ' (β a) (β b)`. This file shows that `f` respects
the coproducts: `Δ (f x) = (f ⊗ f) (Δ x)`. The homomorphism `Δ` need not preserve degrees, and it
need not be coassociative or have a counit. The half is assumed to be projective over the scalars,
for instance over a field, because its coproduct is defined in this case.

The coproduct of the half is defined with a bicharacter `ψ` on multidegrees that has the values `χ`
on simple degrees. This `ψ` is the pullback of `χ'` along `μ ↦ ∑ μ_b β_b`. So the braided tensor
square of the half for `ψ` is its braided tensor square for `χ'`, with the half graded by `G`.

## Main results

* `AlgHom.toTensorProduct_apply_eq_map_halfComul`: `f` respects the coproducts.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §1.2.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), 1550040 (arXiv:1406.0865), Theorem 5.4, for finite
  type over `ℂ`. Its proof shows that the positive part of Lusztig's small quantum group is
  isomorphic to a Nichols algebra, and the isomorphism from the Nichols algebra is such a map. At
  some small orders of the root of unity, the root system of this Nichols algebra is not that of the
  given Lie algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti

open BraidedTensorProduct

variable {R I G A : Type*} [CommRing R] [DecidableEq I] [AddCommMonoid G] [Semiring A] [Algebra R A]
  {𝒜 : G → Submodule R A} {χ : I → I → R} {hχ : ∀ a b, χ a b = χ b a} {β : I → G}

/-- **An algebra homomorphism from Lusztig's half that sends the generators to primitive elements
respects the coproducts.** Let `A` be graded by `G`, with an algebra homomorphism `Δ` to its braided
tensor square for the bicharacter `χ'`. Let `f` send the generators of the half for the symmetric
matrix `χ` to primitive elements of degrees `β b`, with `χ a b = χ' (β a) (β b)`, and let the
half be projective over the scalars, for instance over a field. Let `ψ` be a bicharacter on
multidegrees with the values `χ` on simple degrees, which defines the coproduct of the half. Then
`Δ (f x) = (f ⊗ f) (Δ x)` in `A ⊗ A`. -/
theorem _root_.AlgHom.toTensorProduct_apply_eq_map_halfComul [DecidableEq G] [GradedAlgebra 𝒜]
    [Module.Projective R (Half χ hχ)] {χ' : AddChar G (AddChar G R)}
    (Δ : A →ₐ[R] BraidedTensorProduct R 𝒜 𝒜 χ') (f : Half χ hχ →ₐ[R] A)
    (hf : ∀ b, f (halfGenerator χ hχ b) ∈ 𝒜 (β b))
    (hΔ : ∀ b, Δ (f (halfGenerator χ hχ b)) =
      tmul 𝒜 𝒜 χ' (f (halfGenerator χ hχ b)) 1 + tmul 𝒜 𝒜 χ' 1 (f (halfGenerator χ hχ b)))
    (hβ : ∀ a b, χ a b = χ' (β a) (β b)) (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
    (hψ : ∀ a b, ψ (Finsupp.single a 1) (Finsupp.single b 1) = χ a b) (x : Half χ hχ) :
    (Δ (f x)).toTensorProduct = TensorProduct.map f.toLinearMap f.toLinearMap
      (halfComul χ hχ ψ hψ x).toTensorProduct := by
  have hψφ (μ ν : I →₀ ℕ) : ψ μ ν = χ' ((Finsupp.linearCombination ℕ β).toAddMonoidHom μ)
      ((Finsupp.linearCombination ℕ β).toAddMonoidHom ν) := by
    simpa only [LinearMap.toAddMonoidHom_coe] using
      AddChar.apply_eq_apply_linearCombination_of_single (fun a b ↦ (hψ a b).trans (hβ a b)) μ ν
  exact toTensorProduct_apply_eq_map_of_primitive (C := (halfComul χ hχ ψ hψ).toAlgHom) hψφ
    (adjoin_range_halfGenerator χ hχ) (halfGenerator_mem_halfGradedPiece χ hχ)
    (halfComul_generator χ hχ ψ hψ) (fun b ↦ by simpa using hf b) hΔ x

end TauCeti
