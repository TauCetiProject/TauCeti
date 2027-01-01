/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Projective.HProjective
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.ProjectiveMap
public import TauCeti.Geometry.Toric.Delzant.NormalFan.Divisor
import TauCeti.Geometry.Toric.Delzant.NormalFan.LatticePoint

/-!
# The projective embedding by the lattice points of a smooth polytope

Let `P = {x ∈ V* | k j ≤ ⟨x, u j⟩ for every j}` be a lattice Delzant polytope with normal fan `Σ_P`
and divisor `D_P`, and let `R` be a commutative ring. The character sections `χ^m` of the lattice
points `m ∈ P ∩ M` generate `O(D_P)`
(`TauCeti.Toric.IsDelzant.iSup_nonvanishingLocus_polytopeDivisor_eq_top`), so they define a morphism
`φ_P : X_{Σ_P,R} ⟶ Proj R[x_m : m ∈ P ∩ M]` over `Spec R`
(`TauCeti.Toric.IsDelzant.polytopeProjectiveMap`). This file proves that `φ_P` is a closed immersion
(`TauCeti.Toric.IsDelzant.isClosedImmersion_polytopeProjectiveMap`).

The preimage of `D₊(x_m)` is the affine chart of the normal cone `σ_m` at `m`, for every lattice
point `m` of `P` and not only for the vertices, and there `φ_P` is given by
`x_{m'} / x_m ↦ χ^{m' - m}`. These monomials generate `R[σ_m^∨ ∩ M]`, since a smooth polytope is
very ample (`TauCeti.Toric.IsDelzant.closure_image_sub_eq_dualSemigroup`). Hence `φ_P` is a closed
immersion over each `D₊(x_m)`. The argument does not use that `X_{Σ_P,R}` is proper over `R`. Since
`P` has finitely many lattice points, it follows that `X_{Σ_P,R}` is projective over `R`
(`TauCeti.Toric.IsDelzant.isHProjective_finiteFanSchemeToSpec_normalFan`).

## Main declarations

* `TauCeti.Toric.IsDelzant.polytopeProjectiveMap`: the morphism `φ_P` to projective space.
* `TauCeti.Toric.IsDelzant.isClosedImmersion_polytopeProjectiveMap`: `φ_P` is a closed immersion.
* `TauCeti.Toric.IsDelzant.isHProjective_finiteFanSchemeToSpec_normalFan`: the toric scheme of the
  normal fan of a lattice Delzant polytope is projective over the coefficient ring.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, §3.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, Proposition 5.4.7 and Theorem 6.1.7.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.IsDelzant

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι] {N V : Type u} [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V} {u : ι → N} {k : ι → ℤ}
  (hΔ : IsDelzant i u fun j ↦ (k j : ℝ)) (hi : IsIntegralLattice i)

/-- **The morphism to projective space of a lattice Delzant polytope** `P`: the morphism from the
toric scheme of the normal fan given by the character sections `χ^m` of `O(D_P)`, with one
homogeneous coordinate for each lattice point `m` of `P`. -/
abbrev polytopeProjectiveMap :
    (hΔ.normalFan hi).finiteFanScheme R ⟶ Proj (MvPolynomial.homogeneousSubmodule
      ((hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi)) R) :=
  Fan.divisorProjectiveMap R (hΔ.iSup_nonvanishingLocus_polytopeDivisor_eq_top R hi)

/-- **The projective embedding by the lattice points of a smooth polytope.** The morphism to
projective space over `R` given by the lattice points of a lattice Delzant polytope is a closed
immersion, over every commutative ring `R`. -/
instance isClosedImmersion_polytopeProjectiveMap :
    IsClosedImmersion (hΔ.polytopeProjectiveMap R hi) := by
  have := hi.finiteDimensional
  refine Fan.isClosedImmersion_divisorProjectiveMap R _
    (fun τ ↦ (hΔ.exists_mem_divisorWeights_polytopeDivisor_forall_ray_le_eq_neg hi τ).imp
      fun _ h ↦ h.2) fun m hm ↦ ?_
  have hx : hi.realCharacter m = (hi.realCharacter m).toContinuousLinearMap :=
    (LinearMap.coe_toContinuousLinearMap _).symm
  have hxP := (hΔ.mem_divisorWeights_polytopeDivisor_iff_mem_facetPolyhedron hi hx).1 hm
  exact ⟨⟨_, hΔ.normalCone_mem_normalFan_cones hi hxP⟩,
    fun _ ↦ hΔ.toCone_le_normalCone_iff_apply_eq_neg_polytopeDivisor hi hx hxP,
    hΔ.closure_image_sub_eq_dualSemigroup hi hx hxP⟩

/-- **The toric scheme of a smooth lattice polytope is projective.** The structure morphism of the
toric scheme of the normal fan of a lattice Delzant polytope is H-projective: the scheme is a closed
subscheme of a projective space over `R` with finitely many homogeneous coordinates, hence proper
over `R`. The explicit embedding by the lattice points of the polytope is
`TauCeti.Toric.IsDelzant.isClosedImmersion_polytopeProjectiveMap`. -/
theorem isHProjective_finiteFanSchemeToSpec_normalFan :
    IsHProjective ((hΔ.normalFan hi).finiteFanSchemeToSpec R) := by
  have := ((hΔ.isComplete_normalFan hi).finite_divisorWeights (hΔ.polytopeDivisor hi)).to_subtype
  have := (isHProjective_iff_isProjectiveOver R (Proj (MvPolynomial.homogeneousSubmodule
    ((hΔ.normalFan hi).divisorWeights (hΔ.polytopeDivisor hi)) R))).2 inferInstance
  rw [Proj.over_polynomial] at this
  rw [← Fan.divisorProjectiveMap_toSpecCoeff R
    (hΔ.iSup_nonvanishingLocus_polytopeDivisor_eq_top R hi)]
  infer_instance

end TauCeti.Toric.IsDelzant
