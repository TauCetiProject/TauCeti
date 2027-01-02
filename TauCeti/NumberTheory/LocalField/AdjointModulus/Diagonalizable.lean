/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Determinant
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic

/-!
# The adjoint modulus on a diagonalizable subgroup

Let `π : H →ₐc[k] k[X]` present a homomorphism `D(X) → G = Spec H` over a field `k`, for instance
the inclusion of a split torus `S`, and let `E` be a nonarchimedean local field over `k`. The
adjoint modulus `|det Ad|_E` of `G` has the value `∏ χ, |χ(s)| ^ dim 𝔤_χ` at `s ∈ S(E)`, the product
over the nontrivial weights `χ` of `S` on the Lie algebra of `G`.

For a smooth group `G` the adjoint modulus is the modular character of `G(E)`
(`TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`). So for a parabolic subgroup `P` of
a reductive group over a number field `k`, this computes the modular character of `P` at each
nonarchimedean place on a split torus defined over `k`.

## Main results

* `TauCeti.LocalIntegration.adjointModulus_mapDomain_eq_finprod`: the product formula.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open scoped NNReal

namespace TauCeti.LocalIntegration

variable {k H X E : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [CommGroup X] [Field E] [Algebra k E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- **The adjoint modulus on a diagonalizable subgroup**: at the image in `G` of an `E`-valued point
`s` of `D(X)` it is `∏ χ, |χ(s)| ^ dim 𝔤_χ`, the product over the nontrivial adjoint weights `χ`. -/
theorem adjointModulus_mapDomain_eq_finprod (π : H →ₐc[k] MonoidAlgebra k X)
    (s : WithConv (MonoidAlgebra k X →ₐ[k] E)) :
    adjointModulus k H E (π.mapDomain s) =
      ∏ᶠ χ ∈ Derivation.nontrivialAdjointWeights π,
        (normalizedAbsoluteValue E (DiagonalizableGroup.charOfPoint s.ofConv χ : Eˣ) : ℝ≥0) ^
          Module.finrank k (Derivation.adjointWeightSpace π χ) := by
  let φ : X →* ℝ≥0 := (((NNRat.castHom ℝ≥0 : ℚ≥0 →* ℝ≥0).comp
    (normalizedAbsoluteValue E : E →* ℚ≥0)).comp (Units.coeHom E)).comp
      (DiagonalizableGroup.charOfPoint s.ofConv)
  have hφ (χ : X) : φ χ =
      (normalizedAbsoluteValue E (DiagonalizableGroup.charOfPoint s.ofConv χ : Eˣ) : ℝ≥0) := by
    simp [φ]
  have h := φ.map_finprod_mem (fun χ ↦ χ ^ Module.finrank k (Derivation.adjointWeightSpace π χ))
    (Derivation.finite_nontrivialAdjointWeights π)
  simp only [map_pow] at h
  simp only [hφ] at h
  rw [adjointModulus_eq_normalizedAbsoluteValue_adjointDeterminant, BialgHom.mapDomain_apply,
    WithConv.ofConv_toConv, AlgHom.comp_apply, ← h]
  simp [BialgHom.map_adjointDeterminant]

end TauCeti.LocalIntegration
