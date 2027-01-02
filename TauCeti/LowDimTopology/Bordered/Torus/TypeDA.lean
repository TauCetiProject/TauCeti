/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Torus
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity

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

* `TauCeti.StrandsAlgebra.torusIdentityTypeDA_def`: it is the identity bimodule
  `TauCeti.TypeDAStructure.identity` of the differential algebra.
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

open PointedMatchedCircle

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

/-- The identity bimodule over the torus algebra is the identity bimodule
`TauCeti.TypeDAStructure.identity` of the differential algebra, so the results on the latter apply
to it. -/
theorem torusIdentityTypeDA_def : torusIdentityTypeDA R =
    .identity (oneStrandIdem R genusOne.pair) (isUngradedDGAlgebra_matchedSummandDifferential 1)
      (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
      (fun p ↦ (isIdempotentElem_oneStrandIdem genusOne.pair p).eq)
      (sum_oneStrandIdem genusOne.pair) :=
  (rfl)

@[simp]
theorem torusIdentityTypeDA_idem (s : Set.range genusOne.pair) :
    (torusIdentityTypeDA R).idem s = s := by
  rw [torusIdentityTypeDA, TypeDAStructure.identity_idem]

/-- **The identity bimodule over the torus algebra in coordinates**: its only operation is `δ¹₂`,
the matrix of blocks, given in coordinates by
`TauCeti.StrandsAlgebra.blockLinear_oneStrandIdem_genusOne_apply`. -/
theorem torusIdentityTypeDA_coeff : (torusIdentityTypeDA R).coeff =
    lowArityFamily 0 (blockLinear (R := R) (oneStrandIdem R genusOne.pair)) 0 := by
  rw [torusIdentityTypeDA, TypeDAStructure.identity_coeff_eq_lowArityFamily]

end StrandsAlgebra

end TauCeti
