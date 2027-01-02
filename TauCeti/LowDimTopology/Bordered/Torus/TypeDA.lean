/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.Coordinates
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
public import TauCeti.LinearAlgebra.Multilinear.LowArity
public import TauCeti.RingTheory.Idempotents.Corner.Peirce

/-!
# The identity type `DA` bimodule over the torus algebra

The identity type `DA` bimodule of a differential algebra whose idempotents sum to `1`
(`TauCeti.TypeDAStructure.identity`) has one generator at each idempotent, and its only operation is
multiplication in the algebra. Over the torus algebra it has two generators `x₀` and `x₁`, at the
idempotents `ι₀` and `ι₁`, and its operations are `δ¹₂(xᵢ, ιᵢ) = ιᵢ ⊗ xᵢ` and `δ¹₂(xᵢ, ρ) = ρ ⊗ xⱼ`
for each chord `ρ` from `ιᵢ` to `ιⱼ`. This file writes it in this form, in the coordinates of the
algebra input, for comparison with the bimodules of mapping classes of the torus.

## Main definitions

* `TauCeti.StrandsAlgebra.torusIdentityTypeDA`: the identity bimodule over the torus algebra.

## Main results

* `TauCeti.StrandsAlgebra.blockLinear_oneStrandIdem_genusOne_apply`: the matrix of blocks of an
  element, in coordinates.
* `TauCeti.StrandsAlgebra.torusIdentityTypeDA_coeff`: its operations.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (the identity type `DA` bimodule).
-/

public section

noncomputable section

namespace TauCeti

namespace StrandsAlgebra

open PointedMatchedCircle Matrix

/-- **The blocks of an element of the torus algebra**: the matrix `(ιₛ a ιₜ)ₛₜ`, which is the
operation `δ¹₂` of the identity bimodule, in the coordinates of `a`. Each idempotent and each chord
sits between the pairs of its two ends. -/
theorem blockLinear_oneStrandIdem_genusOne_apply {R : Type*} [CommSemiring R]
    (a : matchedSummand R genusOne.pair 1) :
    blockLinear (R := R) (oneStrandIdem R genusOne.pair) a =
      torusIdemCoord R 0 a • .single (torusPair 0) (torusPair 0) (torusIdem R 0) +
        torusIdemCoord R 1 a • .single (torusPair 1) (torusPair 1) (torusIdem R 1) +
        torusChordCoord R 0 1 (by decide) a •
          .single (torusPair 0) (torusPair 1) (torusChord R 0 1) +
        torusChordCoord R 1 2 (by decide) a •
          .single (torusPair 1) (torusPair 0) (torusChord R 1 2) +
        torusChordCoord R 2 3 (by decide) a •
          .single (torusPair 0) (torusPair 1) (torusChord R 2 3) +
        torusChordCoord R 0 2 (by decide) a •
          .single (torusPair 0) (torusPair 0) (torusChord R 0 2) +
        torusChordCoord R 1 3 (by decide) a •
          .single (torusPair 1) (torusPair 1) (torusChord R 1 3) +
        torusChordCoord R 0 3 (by decide) a •
          .single (torusPair 0) (torusPair 1) (torusChord R 0 3) := by
  ext s t : 1
  rw [blockLinear_apply]
  nth_rw 1 [torus_eq_sum a]
  rcases eq_rangeFactorization_genusOne_pair_zero_or_one s with rfl | rfl <;>
    rcases eq_rangeFactorization_genusOne_pair_zero_or_one t with rfl | rfl <;>
    simp [smul_single, mul_add, add_mul, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
      genusOne_pair_three]

variable (R : Type*) [CommRing R] [CharP R 2]

/-- **The identity type `DA` bimodule over the torus algebra**, the bimodule of the identity of the
torus: one generator at each of the two idempotents, with multiplication as its only operation
(`TauCeti.StrandsAlgebra.torusIdentityTypeDA_coeff`). -/
def torusIdentityTypeDA : TypeDAStructure (matchedSummandDifferential R genusOne.pair 1)
    (matchedSummandDifferential R genusOne.pair 1) (oneStrandIdem R genusOne.pair)
    (Set.range genusOne.pair) :=
  .identity (oneStrandIdem R genusOne.pair) (isUngradedDGAlgebra_matchedSummandDifferential 1)
    (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
    (fun p ↦ (isIdempotentElem_oneStrandIdem genusOne.pair p).eq) (sum_oneStrandIdem genusOne.pair)

@[simp]
theorem torusIdentityTypeDA_idem (s : Set.range genusOne.pair) :
    (torusIdentityTypeDA R).idem s = s := by
  rw [torusIdentityTypeDA, TypeDAStructure.identity_idem]

/-- **The identity bimodule over the torus algebra in coordinates**: its only operation is `δ¹₂`,
the matrix of blocks, given in coordinates by
`TauCeti.StrandsAlgebra.blockLinear_oneStrandIdem_genusOne_apply`. -/
theorem torusIdentityTypeDA_coeff : (torusIdentityTypeDA R).coeff =
    lowArityFamily 0 (blockLinear (R := R) (oneStrandIdem R genusOne.pair)) 0 := by
  refine funext fun n ↦ MultilinearMap.ext fun a ↦ ?_
  match n with
  | 0 => simp [torusIdentityTypeDA, TypeDAStructure.identity_coeff_eq_zero]
  | 1 =>
    ext s t : 1
    rw [torusIdentityTypeDA, TypeDAStructure.identity_coeff_one_apply, lowArityFamily_one,
      blockLinear_apply]
  | 2 => simp [torusIdentityTypeDA, TypeDAStructure.identity_coeff_eq_zero]
  | n + 3 =>
    rw [lowArityFamily_eq_zero _ _ _ (by omega), torusIdentityTypeDA,
      TypeDAStructure.identity_coeff_eq_zero _ _ _ _ (by omega)]

end StrandsAlgebra

end TauCeti
