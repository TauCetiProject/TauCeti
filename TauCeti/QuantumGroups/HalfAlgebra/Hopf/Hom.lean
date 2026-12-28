/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf

import TauCeti.Algebra.Group.AddChar.Finsupp
import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Coarsen

/-!
# Homomorphisms from Lusztig's half to a braided bialgebra

Let `A` be an algebra graded by a commutative monoid `G`, with an algebra homomorphism `Δ` to its
braided tensor square for a bicharacter `χ'` on `G`. Let `f` be an algebra homomorphism to `A` from
Lusztig's half for a symmetric matrix `χ`, and suppose that `f` sends the generator `b` to a
primitive element of degree `β b`, with `χ a b = χ' (β a) (β b)`. This file shows that `f` sends the
elements of multidegree `μ` to elements of degree `∑ μ_b β_b`, and that it respects the coproducts:
`Δ (f x) = (f ⊗ f) (Δ x)`. The homomorphism `Δ` need not preserve degrees, and it need not be
coassociative or have a counit.

The coproduct of the half is defined with a bicharacter `ψ` on multidegrees that has the values `χ`
on simple degrees. This `ψ` is the pullback of `χ'` along `μ ↦ ∑ μ_b β_b`. So the braided tensor
square of the half for `ψ` is its braided tensor square for `χ'`, with the half graded by `G`.

## Main results

* `TauCeti.map_mem_of_mem_halfGradedPiece`: the degrees of the values of `f`.
* `TauCeti.toTensorProduct_map_eq_map_halfComul`: `f` respects the coproducts.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §1.2.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), 1550040 (arXiv:1406.0865), Theorem 5.4, where such a map
  identifies a Nichols algebra with the small quantum group.
-/

public section

open scoped TensorProduct

namespace TauCeti

open BraidedTensorProduct

variable {R I G A : Type*} [CommRing R] [DecidableEq I] [AddCommMonoid G] [Semiring A] [Algebra R A]
  {𝒜 : G → Submodule R A} {χ : I → I → R} {hχ : ∀ a b, χ a b = χ b a} {β : I → G}

/-- If an algebra homomorphism `f` from Lusztig's half for the symmetric matrix `χ` to an algebra
with a multiplicative family of submodules `𝒜` sends each generator `b` into `𝒜 (β b)`, then it
sends the elements of multidegree `μ` into `𝒜 (∑ μ_b β_b)`. -/
theorem map_mem_of_mem_halfGradedPiece [SetLike.GradedMonoid 𝒜] (f : Half χ hχ →ₐ[R] A)
    (hf : ∀ b, f (halfGenerator χ hχ b) ∈ 𝒜 (β b)) {μ : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ μ) : f x ∈ 𝒜 (Finsupp.linearCombination ℕ β μ) := by
  rw [halfGradedPiece_eq_wordSpan] at hx
  simpa only [LinearMap.toAddMonoidHom_coe] using GradedAlgebra.map_mem_of_mem_wordSpan (ℬ := 𝒜) f
    (Finsupp.linearCombination ℕ β).toAddMonoidHom (fun b ↦ by simpa using hf b) hx

/-- **An algebra homomorphism from Lusztig's half that sends the generators to primitive elements
respects the coproducts.** Let `A` be graded by `G`, with an algebra homomorphism `Δ` to its braided
tensor square for the bicharacter `χ'`. Let `f` send the generators of the half for the symmetric
matrix `χ` to primitive elements of degrees `β b`, with `χ a b = χ' (β a) (β b)`, and let the
half be projective over the scalars, for instance over a field. Let `ψ` be a bicharacter on
multidegrees with the values `χ` on simple degrees, which defines the coproduct of the half. Then
`Δ (f x) = (f ⊗ f) (Δ x)` in `A ⊗ A`. -/
theorem toTensorProduct_map_eq_map_halfComul [DecidableEq G] [GradedAlgebra 𝒜]
    [Module.Projective R (Half χ hχ)] {χ' : AddChar G (AddChar G R)}
    (Δ : A →ₐ[R] BraidedTensorProduct R 𝒜 𝒜 χ') (f : Half χ hχ →ₐ[R] A)
    (hf : ∀ b, f (halfGenerator χ hχ b) ∈ 𝒜 (β b))
    (hΔ : ∀ b, Δ (f (halfGenerator χ hχ b)) =
      tmul 𝒜 𝒜 χ' (f (halfGenerator χ hχ b)) 1 + tmul 𝒜 𝒜 χ' 1 (f (halfGenerator χ hχ b)))
    (hβ : ∀ a b, χ a b = χ' (β a) (β b)) (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
    (hψ : ∀ a b, ψ (Finsupp.single a 1) (Finsupp.single b 1) = χ a b) (x : Half χ hχ) :
    (Δ (f x)).toTensorProduct = TensorProduct.map f.toLinearMap f.toLinearMap
      (halfComul χ hχ ψ hψ x).toTensorProduct := by
  let φ : (I →₀ ℕ) →+ G := (Finsupp.linearCombination ℕ β).toAddMonoidHom
  have hφ (b : I) : φ (Finsupp.single b 1) = β b := by simp [φ]
  have hψφ (μ ν : I →₀ ℕ) : ψ μ ν = χ' (φ μ) (φ ν) := by
    simpa only [φ, LinearMap.toAddMonoidHom_coe] using
      AddChar.apply_eq_apply_linearCombination_of_single (fun a b ↦ (hψ a b).trans (hβ a b)) μ ν
  -- `f` as a graded homomorphism, for the half graded by `G`.
  let F : coarsenGrading (halfGradedPiece χ hχ) φ →ₐᵍ[R] 𝒜 :=
    GradedAlgHom.ofAdjoinRangeEqTop f (adjoin_range_halfGenerator χ hχ) (deg := β)
      (fun b ↦ hφ b ▸ mem_coarsenGrading_of_mem φ (halfGenerator_mem_halfGradedPiece χ hχ b)) hf
  have hF (y : Half χ hχ) : F y = f y :=
    congrFun (GradedAlgHom.coe_ofAdjoinRangeEqTop f _ _ hf) y
  have hF' : F.toAlgHom.toLinearMap = f.toLinearMap := LinearMap.ext fun y ↦ by
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, hF]
  have h : Δ.comp f = ((map χ' F F).comp
      (coarsenAlgEquiv (halfGradedPiece χ hχ) (halfGradedPiece χ hχ) hψφ).toAlgHom).comp
        (halfComul χ hχ ψ hψ).toAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_halfGenerator χ hχ) ?_
    rintro _ ⟨b, rfl⟩
    simp [hΔ, hF, GradedAlgHom.coe_toAlgHom]
  have hx : Δ (f x) = map χ' F F (coarsenAlgEquiv _ _ hψφ (halfComul χ hχ ψ hψ x)) := by
    simpa [GradedAlgHom.coe_toAlgHom] using DFunLike.congr_fun h x
  rw [hx, toTensorProduct_map, toTensorProduct_coarsenAlgEquiv, hF']

end TauCeti
