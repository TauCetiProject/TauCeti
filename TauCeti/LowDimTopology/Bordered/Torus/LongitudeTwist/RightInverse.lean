/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.LongitudeTwist.Basic
public import TauCeti.LowDimTopology.Bordered.Torus.TypeDA
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Data.Matrix.Basis

/-!
# The inverse Dehn twist along the longitude is a right inverse, up to homotopy

Let `τ_ℓ` be the Dehn twist of the torus along the longitude. This file computes the box tensor
product over the idempotents `τ_ℓ ⊠ τ_ℓ⁻¹` of the type `DA` bimodules of
`TauCeti.LowDimTopology.Bordered.Torus.LongitudeTwist.Basic`
(`TauCeti.StrandsAlgebra.torusLongitudeTwistInverseTwistTypeDA`) and shows that it is homotopy
equivalent to the identity bimodule
(`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusLongitudeTwistInverseTwistTypeDA`). The other
order is in `TauCeti.LowDimTopology.Bordered.Torus.LongitudeTwist.LeftInverse`.

The composite has the four generators `p ⊗ p`, `q ⊗ q`, `p ⊗ s`, `s ⊗ q`. Apart from the action of
the idempotents, its operations are

* `δ¹₁(s ⊗ q) = ρ₁ ⊗ (q ⊗ q) + ι₀ ⊗ (p ⊗ s)`;
* `δ¹₂(p ⊗ p, ρ₁) = ι₀ ⊗ (p ⊗ s)`, `δ¹₂(p ⊗ p, ρ₁₂) = ρ₁₂ ⊗ (p ⊗ p)`,
  `δ¹₂(p ⊗ p, ρ₃) = ρ₃ ⊗ (q ⊗ q)`, `δ¹₂(p ⊗ p, ρ₁₂₃) = ρ₁₂₃ ⊗ (q ⊗ q)`,
  `δ¹₂(p ⊗ s, ρ₂) = ρ₁₂ ⊗ (p ⊗ p)`, `δ¹₂(p ⊗ s, ρ₂₃) = ρ₁₂₃ ⊗ (q ⊗ q)`,
  `δ¹₂(q ⊗ q, ρ₂) = ρ₂ ⊗ (p ⊗ p)`, `δ¹₂(q ⊗ q, ρ₂₃) = ρ₂₃ ⊗ (q ⊗ q)`;
* `δ¹₃(p ⊗ p, ρ₁₂, ρ₁) = ρ₁₂ ⊗ (s ⊗ q)`, `δ¹₃(p ⊗ s, ρ₂, ρ₁) = ρ₁₂ ⊗ (s ⊗ q)`,
  `δ¹₃(q ⊗ q, ρ₂, ρ₁) = ρ₂ ⊗ (s ⊗ q)`.

The component `ι₀` of `δ¹₁` from `s ⊗ q` to `p ⊗ s` is invertible, and cancelling these two
generators leaves the identity bimodule. Write `x₀` and `x₁` for its generators at `ι₀` and `ι₁`.
The cancellation gives the homomorphism `f` to the identity bimodule with

`f¹₁(p ⊗ p) = ι₀ ⊗ x₀`, `f¹₁(q ⊗ q) = ι₁ ⊗ x₁`, `f¹₁(p ⊗ s) = ρ₁ ⊗ x₁`,

the homomorphism `g` back with `g¹₁(x₀) = ι₀ ⊗ (p ⊗ p)`, `g¹₁(x₁) = ι₁ ⊗ (q ⊗ q)` and
`g¹₂(x₀, ρ₁) = ι₀ ⊗ (s ⊗ q)`, and the homotopy `h` with `h¹₁(p ⊗ s) = ι₀ ⊗ (s ⊗ q)`. Here `f ∘ g`
is the identity and `∂h = g ∘ f + id`.

## Main definitions

* `TauCeti.StrandsAlgebra.torusLongitudeTwistInverseTwistTypeDA`: the composite `τ_ℓ ⊠ τ_ℓ⁻¹`.

## Main results

* `TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusLongitudeTwistInverseTwistTypeDA`: it is
  homotopy equivalent to the identity bimodule.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §10.2
  (the bimodules of the Dehn twists of the torus) and §2.3 (box tensor products).
-/

public section

noncomputable section

namespace TauCeti

namespace StrandsAlgebra

open PointedMatchedCircle Matrix LongitudeTwistGen

variable (R : Type*) [CommRing R] [CharP R 2]

/-- The box tensor product over the idempotents of the bimodules of `τ_ℓ` and `τ_ℓ⁻¹`. -/
def torusLongitudeTwistInverseTwistTypeDA :
    TypeDAStructure (matchedSummandDifferential R genusOne.pair 1)
      (matchedSummandDifferential R genusOne.pair 1) (oneStrandIdem R genusOne.pair)
      {y : LongitudeTwistGen × LongitudeTwistGen //
        rightIdem y.1 = (torusLongitudeInverseTwistTypeDA R).idem y.2} :=
  (torusLongitudeTwistTypeDA R).boxTensorTypeDA (torusLongitudeInverseTwistTypeDA R)
    (isRightIdemCompatible_torusLongitudeTwistTypeDA R)
    (fun s t hst ↦ by rw [oneStrandIdem_mul_oneStrandIdem, ite_eq_right hst])
    (isUngradedDGAlgebra_matchedSummandDifferential 1)
    (.inr (exists_forall_ge_torusLongitudeTwistTypeDA_coeff_eq_zero R))

@[simp]
theorem torusLongitudeTwistInverseTwistTypeDA_idem
    (y : {y : LongitudeTwistGen × LongitudeTwistGen //
      rightIdem y.1 = (torusLongitudeInverseTwistTypeDA R).idem y.2}) :
    (torusLongitudeTwistInverseTwistTypeDA R).idem y = leftIdem y.val.1 := by
  simp [torusLongitudeTwistInverseTwistTypeDA]

/-! ### The operations of the composite -/

/-- The generators of the composite. -/
private abbrev Gen : Type :=
  {y : LongitudeTwistGen × LongitudeTwistGen //
    rightIdem y.1 = (torusLongitudeInverseTwistTypeDA R).idem y.2}

/-- The generator `p ⊗ p`. -/
private abbrev pp : Gen R := ⟨(p, p), by simp⟩

/-- The generator `q ⊗ q`. -/
private abbrev qq : Gen R := ⟨(q, q), by simp⟩

/-- The generator `p ⊗ s`. -/
private abbrev ps : Gen R := ⟨(p, s), by simp⟩

/-- The generator `s ⊗ q`. -/
private abbrev sq : Gen R := ⟨(s, q), by simp⟩

private theorem gen_cases (y : Gen R) : y = pp R ∨ y = qq R ∨ y = ps R ∨ y = sq R := by
  simpa only [Subtype.ext_iff] using
    eq_of_rightIdem_eq_leftIdem
      (y.property.trans (congrFun (torusLongitudeInverseTwistTypeDA_idem R) y.val.2))

/-- `δ¹₁(s ⊗ q) = ρ₁ ⊗ (q ⊗ q) + ι₀ ⊗ (p ⊗ s)`. -/
private def op₀ : Matrix (Gen R) (Gen R) (matchedSummand R genusOne.pair 1) :=
  .single (sq R) (qq R) (torusChord R 0 1) + .single (sq R) (ps R) (torusIdem R 0)

/-- The operation `δ¹₂` of the composite. -/
private def op₁ : matchedSummand R genusOne.pair 1 →ₗ[R]
    Matrix (Gen R) (Gen R) (matchedSummand R genusOne.pair 1) :=
  (torusIdemCoord R 0).smulRight (.single (pp R) (pp R) (torusIdem R 0)) +
    (torusIdemCoord R 1).smulRight (.single (qq R) (qq R) (torusIdem R 1) +
      .single (ps R) (ps R) (torusIdem R 0) + .single (sq R) (sq R) (torusIdem R 0)) +
    (torusChordCoord R 0 1).smulRight (.single (pp R) (ps R) (torusIdem R 0)) +
    (torusChordCoord R 0 2).smulRight (.single (pp R) (pp R) (torusChord R 0 2)) +
    (torusChordCoord R 0 3).smulRight (.single (pp R) (qq R) (torusChord R 0 3)) +
    (torusChordCoord R 2 3).smulRight (.single (pp R) (qq R) (torusChord R 2 3)) +
    (torusChordCoord R 1 2).smulRight (.single (ps R) (pp R) (torusChord R 0 2) +
      .single (qq R) (pp R) (torusChord R 1 2)) +
    (torusChordCoord R 1 3).smulRight (.single (ps R) (qq R) (torusChord R 0 3) +
      .single (qq R) (qq R) (torusChord R 1 3))

/-- The operation `δ¹₃` of the composite. -/
private def op₂ : matchedSummand R genusOne.pair 1 →ₗ[R] matchedSummand R genusOne.pair 1 →ₗ[R]
    Matrix (Gen R) (Gen R) (matchedSummand R genusOne.pair 1) :=
  (torusChordCoord R 0 2).smulRight
      ((torusChordCoord R 0 1).smulRight (.single (pp R) (sq R) (torusChord R 0 2))) +
    (torusChordCoord R 1 2).smulRight
      ((torusChordCoord R 0 1).smulRight (.single (ps R) (sq R) (torusChord R 0 2) +
        .single (qq R) (sq R) (torusChord R 1 2)))

attribute [local simp] smul_single mul_add add_mul oneStrandChord_mul_oneStrandChord_of_ne
  genusOne_pair_zero genusOne_pair_one genusOne_pair_two genusOne_pair_three
  Matrix.single_apply Matrix.single_mul_apply

section Composite

variable (a b c d : matchedSummand R genusOne.pair 1)

private theorem composite₀ (y y' : Gen R) :
    (if y.val.2 = y'.val.2 then longitudeTwistOp₀ R y.val.1 y'.val.1 else 0) +
      longitudeTwistOp₁ R (longitudeInverseTwistOp₀ R y.val.2 y'.val.2) y.val.1 y'.val.1 +
      ∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₀ R y.val.2 w)
        (longitudeInverseTwistOp₀ R w y'.val.2) y.val.1 y'.val.1 = op₀ R y y' := by
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [LongitudeTwistGen.sum_univ, longitudeTwistOp₀_def,
    longitudeTwistOp₁_apply, longitudeTwistOp₂_apply, longitudeInverseTwistOp₀_def, op₀]

private theorem composite₁ (y y' : Gen R) :
    longitudeTwistOp₁ R (longitudeInverseTwistOp₁ R a y.val.2 y'.val.2) y.val.1 y'.val.1 +
      (∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₀ R y.val.2 w)
        (longitudeInverseTwistOp₁ R a w y'.val.2) y.val.1 y'.val.1 +
      ∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₁ R a y.val.2 w)
        (longitudeInverseTwistOp₀ R w y'.val.2) y.val.1 y'.val.1) = op₁ R a y y' := by
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [LongitudeTwistGen.sum_univ, longitudeTwistOp₁_apply,
    longitudeTwistOp₂_apply, longitudeInverseTwistOp₀_def, longitudeInverseTwistOp₁_apply, op₁]
  module

private theorem composite₂ (y y' : Gen R) :
    longitudeTwistOp₁ R (longitudeInverseTwistOp₂ R a b y.val.2 y'.val.2) y.val.1 y'.val.1 +
      (∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₀ R y.val.2 w)
        (longitudeInverseTwistOp₂ R a b w y'.val.2) y.val.1 y'.val.1 +
      ∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₁ R a y.val.2 w)
        (longitudeInverseTwistOp₁ R b w y'.val.2) y.val.1 y'.val.1 +
      ∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₂ R a b y.val.2 w)
        (longitudeInverseTwistOp₀ R w y'.val.2) y.val.1 y'.val.1) = op₂ R a b y y' := by
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [LongitudeTwistGen.sum_univ, longitudeTwistOp₁_apply,
    longitudeTwistOp₂_apply, longitudeInverseTwistOp₀_def, longitudeInverseTwistOp₁_apply,
    longitudeInverseTwistOp₂_apply, op₂, mul_smul]

private theorem composite₃ (y y' : Gen R) :
    ∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₁ R a y.val.2 w)
        (longitudeInverseTwistOp₂ R b c w y'.val.2) y.val.1 y'.val.1 +
      ∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₂ R a b y.val.2 w)
        (longitudeInverseTwistOp₁ R c w y'.val.2) y.val.1 y'.val.1 = 0 := by
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [LongitudeTwistGen.sum_univ, longitudeTwistOp₂_apply,
    longitudeInverseTwistOp₁_apply, longitudeInverseTwistOp₂_apply]

private theorem composite₄ (y y' : Gen R) :
    ∑ w, longitudeTwistOp₂ R (longitudeInverseTwistOp₂ R a b y.val.2 w)
      (longitudeInverseTwistOp₂ R c d w y'.val.2) y.val.1 y'.val.1 = 0 := by
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [longitudeTwistOp₂_apply, longitudeInverseTwistOp₂_apply]

end Composite

/-- The operations of the composite. -/
private theorem coeff_composite : (torusLongitudeTwistInverseTwistTypeDA R).coeff =
    lowArityFamily (op₀ R) (op₁ R) (op₂ R) :=
  TypeDAStructure.boxTensorTypeDA_coeff_eq_lowArityFamily (torusLongitudeTwistTypeDA_coeff R)
    (torusLongitudeInverseTwistTypeDA_coeff R) _ _ _ _ (composite₀ R) (composite₁ R) (composite₂ R)
    (composite₃ R) (composite₄ R)

/-! ### The homotopy equivalence with the identity bimodule -/

/-- The map to the identity bimodule: `p ⊗ p ↦ ι₀ ⊗ x₀`, `q ⊗ q ↦ ι₁ ⊗ x₁`, `p ⊗ s ↦ ρ₁ ⊗ x₁`. -/
private def toId₀ : Matrix (Gen R) (Set.range genusOne.pair) (matchedSummand R genusOne.pair 1) :=
  .single (pp R) (torusPair 0) (torusIdem R 0) + .single (qq R) (torusPair 1) (torusIdem R 1) +
    .single (ps R) (torusPair 1) (torusChord R 0 1)

/-- The map from the identity bimodule, without algebra inputs. -/
private def ofId₀ : Matrix (Set.range genusOne.pair) (Gen R) (matchedSummand R genusOne.pair 1) :=
  .single (torusPair 0) (pp R) (torusIdem R 0) + .single (torusPair 1) (qq R) (torusIdem R 1)

/-- The map from the identity bimodule, with one algebra input. -/
private def ofId₁ : matchedSummand R genusOne.pair 1 →ₗ[R]
    Matrix (Set.range genusOne.pair) (Gen R) (matchedSummand R genusOne.pair 1) :=
  (torusChordCoord R 0 1).smulRight (.single (torusPair 0) (sq R) (torusIdem R 0))

/-- The homotopy. -/
private def htpy₀ : Matrix (Gen R) (Gen R) (matchedSummand R genusOne.pair 1) :=
  .single (ps R) (sq R) (torusIdem R 0)

section Relations

variable (a b c d : matchedSummand R genusOne.pair 1)

private theorem toId_rel₀ : op₀ R * toId₀ R = 0 := by
  ext y s : 1
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
  simp (disch := decide) [op₀, toId₀, Matrix.add_mul, add_self_eq_zero_of_charTwo R]

private theorem toId_rel₁ :
    toId₀ R * blockLinear (R := R) (oneStrandIdem R genusOne.pair) a + op₁ R a * toId₀ R = 0 := by
  suffices h : toId₀ R * blockLinear (R := R) (oneStrandIdem R genusOne.pair) a +
      op₁ R a * toId₀ R =
      (2 : R) • (toId₀ R * blockLinear (R := R) (oneStrandIdem R genusOne.pair) a) by
    rw [h, CharTwo.two_eq_zero, zero_smul]
  ext y s : 1
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
  simp (disch := decide) [op₁, toId₀, blockLinear_oneStrandIdem_genusOne_apply, Matrix.add_mul] <;>
  module

private theorem toId_rel₂ : op₂ R a b * toId₀ R = 0 := by
  ext y s : 1
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
  simp (disch := decide) [op₂, toId₀, Matrix.add_mul]

private theorem ofId_rel₀ : ofId₀ R * op₀ R = 0 := by
  ext s y : 1
  obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  simp (disch := decide) [op₀, ofId₀, Matrix.add_mul]

private theorem ofId_rel₁ : ofId₀ R * op₁ R a +
    (blockLinear (R := R) (oneStrandIdem R genusOne.pair) a * ofId₀ R + ofId₁ R a * op₀ R) = 0 := by
  suffices h : ofId₀ R * op₁ R a +
      (blockLinear (R := R) (oneStrandIdem R genusOne.pair) a * ofId₀ R + ofId₁ R a * op₀ R) =
      (2 : R) • (ofId₀ R * op₁ R a + torusChordCoord R 0 1 (by decide) a •
        .single (torusPair 0) (qq R) (torusChord R 0 1)) by rw [h, CharTwo.two_eq_zero, zero_smul]
  ext s y : 1
  obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  simp (disch := decide) [op₀, op₁, ofId₀, ofId₁, blockLinear_oneStrandIdem_genusOne_apply,
    Matrix.add_mul] <;>
  module

private theorem ofId_rel₂ : ofId₀ R * op₂ R a b +
    (blockLinear (R := R) (oneStrandIdem R genusOne.pair) a * ofId₁ R b + ofId₁ R a * op₁ R b) +
    ofId₁ R (a * b) = 0 := by
  suffices h : ofId₀ R * op₂ R a b +
      (blockLinear (R := R) (oneStrandIdem R genusOne.pair) a * ofId₁ R b + ofId₁ R a * op₁ R b) +
      ofId₁ R (a * b) =
      (2 : R) • (ofId₀ R * op₂ R a b + ofId₁ R (a * b)) by
    rw [h, CharTwo.two_eq_zero, zero_smul]
  ext s y : 1
  obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  simp (disch := decide) [op₁, op₂, ofId₀, ofId₁, blockLinear_oneStrandIdem_genusOne_apply,
    Matrix.add_mul] <;>
  module

private theorem ofId_rel₃ : ofId₁ R a * op₂ R b c = 0 := by
  ext s y : 1
  obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  simp (disch := decide) [op₂, ofId₁]

private theorem htpy_rel₀ : op₀ R * htpy₀ R + htpy₀ R * op₀ R =
    toId₀ R * ofId₀ R + .diagonal fun y ↦ oneStrandIdem R genusOne.pair (leftIdem y.val.1) := by
  ext y y' : 1
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [op₀, toId₀, ofId₀, htpy₀, Matrix.add_mul, diagonal_apply,
    add_self_eq_zero_of_charTwo R]

private theorem htpy_rel₁ : htpy₀ R * op₁ R a + op₁ R a * htpy₀ R = toId₀ R * ofId₁ R a := by
  ext y y' : 1
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [op₁, toId₀, ofId₁, htpy₀, Matrix.add_mul, add_self_eq_zero_of_charTwo R]

private theorem htpy_rel₂ : htpy₀ R * op₂ R a b + op₂ R a b * htpy₀ R = 0 := by
  ext y y' : 1
  obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
  obtain rfl | rfl | rfl | rfl := gen_cases R y' <;>
  simp (disch := decide) [op₂, htpy₀]

end Relations

/-- The homomorphism from the composite to the identity bimodule. -/
private def toId : TypeDAHom (torusLongitudeTwistInverseTwistTypeDA R) (torusIdentityTypeDA R) :=
  .ofLowArity (toId₀ R) 0 0
    (fun y s ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [toId₀])
    (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun y s ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [toId₀])
    (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (TypeDAStructure.morphismDifferential_lowArityFamily_eq_zero (coeff_composite R)
      (torusIdentityTypeDA_coeff R)
      (by simpa [map_matchedSummandDifferential_of_le_one] using toId_rel₀ R)
      (fun a ↦ by simpa [map_matchedSummandDifferential_of_le_one] using toId_rel₁ R a)
      (fun a b ↦ by simpa [map_matchedSummandDifferential_of_le_one] using toId_rel₂ R a b)
      (by simp) (by simp))

/-- The homomorphism from the identity bimodule to the composite. -/
private def ofId : TypeDAHom (torusIdentityTypeDA R) (torusLongitudeTwistInverseTwistTypeDA R) :=
  .ofLowArity (ofId₀ R) (ofId₁ R) 0
    (fun s y ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [ofId₀])
    (fun a s y ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [ofId₁])
    (fun _ _ _ _ ↦ by simp)
    (fun s y ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [ofId₀])
    (fun a s y ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [ofId₁])
    (fun _ _ _ _ ↦ by simp)
    (TypeDAStructure.morphismDifferential_lowArityFamily_eq_zero (torusIdentityTypeDA_coeff R)
      (coeff_composite R)
      (by simpa [map_matchedSummandDifferential_of_le_one] using ofId_rel₀ R)
      (fun a ↦ by simpa [map_matchedSummandDifferential_of_le_one] using ofId_rel₁ R a)
      (fun a b ↦ by simpa [map_matchedSummandDifferential_of_le_one] using ofId_rel₂ R a b)
      (fun a b c ↦ by simpa using ofId_rel₃ R a b c) (by simp))

/-- The composite starting and ending at the identity bimodule is the identity. -/
private theorem toId_comp_ofId :
    (toId R).comp (ofId R) (isUngradedDGAlgebra_matchedSummandDifferential 1) =
      .id _ (isIdempotentElem_oneStrandIdem genusOne.pair)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) := by
  refine TypeDAHom.ext ?_
  rw [TypeDAHom.id_coeff_eq_lowArityFamily]
  refine TypeDAHom.comp_coeff_eq_lowArityFamily _ TypeDAHom.ofLowArity_coeff
    TypeDAHom.ofLowArity_coeff ?_ (fun a ↦ ?_)
    (by simp) (by simp) (by simp)
  · ext s t : 1
    obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
    obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one t <;>
      simp [ofId₀, toId₀, Matrix.add_mul]
  · ext s t : 1
    obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;>
    obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one t <;>
      simp [ofId₁, toId₀]

/-- The homotopy from the composite starting and ending at the box tensor product to the
identity. -/
private def htpy :
    ((ofId R).comp (toId R) (isUngradedDGAlgebra_matchedSummandDifferential 1)).Homotopy
        (.id _ (isIdempotentElem_oneStrandIdem genusOne.pair)
          (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)) :=
  .ofLowArity (htpy₀ R) 0 0
    (fun y y' ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl | rfl | rfl := gen_cases R y' <;> simp [htpy₀])
    (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun y y' ↦ by
      obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl | rfl | rfl := gen_cases R y' <;> simp [htpy₀])
    (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun n a ↦ by
      have hf : (toId R).coeff = _ := TypeDAHom.ofLowArity_coeff
      have hg : (ofId R).coeff = _ := TypeDAHom.ofLowArity_coeff
      rw [TypeDAHom.id_coeff_eq_lowArityFamily, TypeDAHom.comp_coeff_eq_lowArityFamily _ hf hg
        (e₀ := toId₀ R * ofId₀ R)
        (e₁ := mulLeftLinearMap (Gen R) R (toId₀ R) ∘ₗ ofId₁ R) (e₂ := 0) rfl (by simp) (by simp)
        (by simp) (by simp), ← add_apply, ← lowArityFamily_add]
      refine TypeDAStructure.morphismDifferential_lowArityFamily (coeff_composite R)
        (coeff_composite R) ?_ (fun a ↦ ?_) (fun a b ↦ ?_) (by simp) (by simp) n a
      · simpa [map_matchedSummandDifferential_of_le_one] using htpy_rel₀ R
      · simpa [map_matchedSummandDifferential_of_le_one] using htpy_rel₁ R a
      · simpa [map_matchedSummandDifferential_of_le_one] using htpy_rel₂ R a b)

/-- **The inverse Dehn twist along the longitude is a right inverse of the Dehn twist, up to
homotopy**: `τ_ℓ ⊠ τ_ℓ⁻¹` is homotopy equivalent to the identity bimodule of the torus algebra.
There are homomorphisms `f` to the identity bimodule and `g` back with `f ∘ g` the identity and a
homotopy `H` from `g ∘ f` to the identity. They are compatible with the right idempotents and have
at most one algebra input, which are the hypotheses under which they induce a homotopy equivalence
between the box tensor products with any type `D` structure over the torus algebra, bounded or not
(`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorMorphism_eq_mul_add_idMorphism`). -/
theorem exists_homotopyEquiv_torusLongitudeTwistInverseTwistTypeDA :
    ∃ (f : TypeDAHom (torusLongitudeTwistInverseTwistTypeDA R) (torusIdentityTypeDA R))
      (g : TypeDAHom (torusIdentityTypeDA R) (torusLongitudeTwistInverseTwistTypeDA R))
      (H : (g.comp f (isUngradedDGAlgebra_matchedSummandDifferential 1)).Homotopy
        (.id _ (isIdempotentElem_oneStrandIdem genusOne.pair)
          (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _))),
      f.comp g (isUngradedDGAlgebra_matchedSummandDifferential 1) =
        .id _ (isIdempotentElem_oneStrandIdem genusOne.pair)
          (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∧
      IsRightIdemCompatibleFamily f.coeff (oneStrandIdem R genusOne.pair)
        (fun y ↦ rightIdem y.val.2) id ∧
      IsRightIdemCompatibleFamily g.coeff (oneStrandIdem R genusOne.pair)
        id (fun y ↦ rightIdem y.val.2) ∧
      IsRightIdemCompatibleFamily H.coeff (oneStrandIdem R genusOne.pair)
        (fun y ↦ rightIdem y.val.2) (fun y ↦ rightIdem y.val.2) ∧
      ∀ n, 2 ≤ n → f.coeff n = 0 ∧ g.coeff n = 0 ∧ H.coeff n = 0 := by
  have hf : (toId R).coeff = _ := TypeDAHom.ofLowArity_coeff
  have hg : (ofId R).coeff = _ := TypeDAHom.ofLowArity_coeff
  have hH : (htpy R).coeff = _ := TypeDAHom.Homotopy.ofLowArity_coeff
  refine ⟨toId R, ofId R, htpy R, toId_comp_ofId R, ?_, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [hf]
    refine isRightIdemCompatibleFamily_lowArityFamily (fun y s h ↦ ?_) (by simp) (by simp)
    obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
    obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [toId₀] at h ⊢
  · rw [hg]
    refine isRightIdemCompatibleFamily_lowArityFamily (fun s y h ↦ ?_) (fun a s y ↦ ?_) (by simp)
    · obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [ofId₀] at h ⊢
    · obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
      obtain rfl | rfl := eq_rangeFactorization_genusOne_pair_zero_or_one s <;> simp [ofId₁]
  · rw [hH]
    refine isRightIdemCompatibleFamily_lowArityFamily (fun y y' h ↦ ?_) (by simp) (by simp)
    obtain rfl | rfl | rfl | rfl := gen_cases R y <;>
    obtain rfl | rfl | rfl | rfl := gen_cases R y' <;> simp [htpy₀] at h ⊢
  · rw [hf, hg, hH]
    simp [lowArityFamily_eq_zero_of_two_le _ _ hn]

end StrandsAlgebra

end TauCeti
