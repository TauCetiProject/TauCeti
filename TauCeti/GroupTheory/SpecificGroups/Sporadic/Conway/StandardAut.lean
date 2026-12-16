/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Monomial
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ParkerLoop

/-!
# The standard automorphisms of the Parker loop and the Leech lattice modulo two

The Mathieu group `M₂₄`, the group of coordinate permutations preserving the extended binary
Golay code, occurs twice in Conway's construction of the Monster. It acts on the Leech lattice
`Λ` by the coordinate permutations `π_σ` of `TauCeti.Sporadic.Co0.coordPermHom`, hence on
`Λ / 2Λ` through `Co₁`. And the standard automorphisms of the Parker loop, the automorphisms of
the loop lying above a coordinate permutation, act on Conway's group `Q_x`, the diagonal
extension of the loop (`TauCeti.BinaryCode.CodeLoop.DiagonalExtension`).

This file shows that the two actions are compatible: the homomorphism
`TauCeti.BinaryGolay.leechModTwoHom` from `Q_x` onto `Λ / 2Λ`, whose kernel is the centre of
`Q_x`, carries the action of a standard automorphism above `σ` to the action of `π_σ`. The
reason is that the vectors defining the homomorphism are permuted by `π_σ`: it carries the
vector `λ_i` to `λ_{σ i}` and the vector `λ_d` of a Golay codeword `d` to `λ_{σ • d}`.

## Main results

* `TauCeti.Sporadic.Co0.carrierEquiv_coordPermHom_leechCoordinateVector`,
  `TauCeti.Sporadic.Co0.carrierEquiv_coordPermHom_leechGolayVector`: the coordinate permutation
  `π_σ` carries `λ_i` to `λ_{σ i}` and `λ_d` to `λ_{σ • d}`.
* `TauCeti.Sporadic.Co0.reductionHom_coordPermHom_leechCocodeMap`: the embedding of the Golay
  cocode in `Λ / 2Λ` is equivariant for the coordinate permutations.
* `TauCeti.BinaryGolay.leechModTwoHom_smul`: the homomorphism from `Q_x` onto `Λ / 2Λ` is
  equivariant for the standard automorphisms of the loop, acting on `Λ / 2Λ` through the
  coordinate permutations in `Co₁`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §§3–4.
* M. Seysen, *A computer-friendly construction of the monster*, arXiv:2002.10921, §6.
-/

public section

namespace TauCeti

open IntegralLattice BinaryCode Matrix

namespace Sporadic.Co0

variable (σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)

/-- The coordinate permutation `π_σ` carries the vector `λ_i` to `λ_{σ i}`. -/
@[simp]
theorem carrierEquiv_coordPermHom_leechCoordinateVector (i : Fin 24) :
    (coordPermHom σ).carrierEquiv (leechCoordinateVector i) =
      leechCoordinateVector ((σ : Equiv.Perm (Fin 24)) i) := by
  refine Subtype.ext (funext fun k ↦ ?_)
  simp [leechCoordinateVector_apply, Equiv.symm_apply_eq]

/-- The coordinate permutation `π_σ` carries the vector `λ_d` of a Golay codeword `d` to the
vector `λ_{σ • d}` of the permuted codeword. -/
@[simp]
theorem carrierEquiv_coordPermHom_leechGolayVector (d : BinaryGolay.code) :
    (coordPermHom σ).carrierEquiv (leechGolayVector d) = leechGolayVector
      (AdditiveCode.permutationAutToAddSubgroupMulEquiv BinaryGolay.code σ • d) := by
  refine Subtype.ext (funext fun k ↦ ?_)
  simp

/-- **The embedding of the Golay cocode in `Λ / 2Λ` is equivariant for the coordinate
permutations**: the coordinate permutation `π_σ` carries the image of a linear form `χ` on the
Golay code to the image of `χ ∘ σ⁻¹`. -/
theorem reductionHom_coordPermHom_leechCocodeMap (χ : Module.Dual (ZMod 2) BinaryGolay.code) :
    Isometry.reductionHom leechLattice 2 (coordPermHom σ) (leechCocodeMap χ) =
      leechCocodeMap (χ ∘ₗ DistribSMul.toLinearMap (ZMod 2) BinaryGolay.code
        (AdditiveCode.permutationAutToAddSubgroupMulEquiv BinaryGolay.code σ)⁻¹) := by
  obtain ⟨w, rfl⟩ := Submodule.dotProductDual_surjective BinaryGolay.code χ
  rw [Submodule.dotProductDual_comp_toLinearMap_inv, leechCocodeMap_dotProductDual,
    leechCocodeMap_dotProductDual, ← Isometry.coe_reductionModTwoHom_apply isEven_leechLattice,
    map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (σ : Equiv.Perm (Fin 24)) _)
  simp [Isometry.reductionHom_apply_mk]

end Sporadic.Co0

namespace BinaryGolay

open CodeLoop Sporadic

/-- **The homomorphism from Conway's group `Q_x` onto the Leech lattice modulo two is equivariant
for the standard automorphisms of the Parker loop.** A standard automorphism of a code loop of
the extended binary Golay code above the coordinate permutation `σ` acts on the diagonal
extension of the loop, and `TauCeti.BinaryGolay.leechModTwoHom` carries this action to the action
on `Λ / 2Λ` of the coordinate permutation `π_σ` in `Co₁`. -/
theorem leechModTwoHom_smul (θ : LoopFactorSet BinaryGolay.code) (p : standardAut θ)
    (x : DiagonalExtension θ) :
    leechModTwoHom θ (p • x) = .ofAdd
      ((Co0.coordPermHom ((AdditiveCode.permutationAutToAddSubgroupMulEquiv
        BinaryGolay.code).symm p.val.2) : Co1) • (leechModTwoHom θ x).toAdd) := by
  simp [leechModTwoHom_apply, Co1.mk_smul_modTwo, Co0.reductionHom_coordPermHom_leechCocodeMap,
    word_standardAut_apply]

end BinaryGolay

end TauCeti
