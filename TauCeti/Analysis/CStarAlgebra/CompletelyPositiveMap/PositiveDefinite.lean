/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.Stinespring.Basic

/-!
# Positive-definite functions from completely positive maps

A completely positive map `φ` gives a positive kernel by pairing `φ(aᵢ⋆ aⱼ)` with two GNS
vectors. The kernel is the Gram matrix of the corresponding Stinespring tensors. For a
unitary representation in a tracial algebra, taking the vectors represented by the adjoints
of the unitaries gives the kernel of the function `g ↦ τ(u_g⋆ φ(u_g))`. This converts
approximation of group unitaries into approximation by positive-definite functions.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Proposition 16.2.2.
-/

public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace CompletelyPositiveMap

/-- Pairing the kernel `φ(aᵢ⋆ aⱼ)` against elements `bᵢ, bⱼ` and a positive functional gives
a positive semidefinite scalar matrix, with no finiteness restriction on the index set. -/
theorem posSemidef_star_mul_map_mul {A B ι : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →CP B) (τ : B →ₚ[ℂ] ℂ) (a : ι → A) (b : ι → B) :
    (Matrix.of fun i j ↦ τ (star (b i) * φ (star (a i) * a j) * b j)).PosSemidef := by
  let ψ := (CompletelyPositiveMap.ofClass τ.gnsNonUnitalStarAlgHom).comp φ
  convert Matrix.posSemidef_gram ℂ (fun i ↦ ψ.toStinespring (a i) (τ.toGNS (b i))) using 1
  ext i j
  rw [Matrix.of_apply, Matrix.gram_apply, inner_toStinespring]
  simp only [ψ, comp_apply, CompletelyPositiveMapClass.coe_toCompletelyPositiveLinearMap,
    τ.gnsNonUnitalStarAlgHom_apply_toGNS, mul_assoc]
  simp [PositiveLinearMap.preGNS_inner_def]

/-- For a unitary representation `u` in a tracial algebra, the diagonal coefficients
`τ(u_g⋆ φ(u_g))` form a positive-definite function. Neither `φ` nor `τ` needs normalization. -/
theorem posSemidef_inv_mul_of_tracial {A G : Type*} [Group G]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →CP A) (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (u : G →* A) (hu : ∀ g, star (u g) = u g⁻¹) :
    (Matrix.of fun g h ↦ τ (star (u (g⁻¹ * h)) * φ (u (g⁻¹ * h)))).PosSemidef := by
  convert φ.posSemidef_star_mul_map_mul τ u (fun g ↦ star (u g)) using 1
  ext g h
  simp only [Matrix.of_apply, map_mul, star_mul, star_star, ← hu]
  rw [hτ (_ * _) (star (u h)), mul_assoc]

end CompletelyPositiveMap
