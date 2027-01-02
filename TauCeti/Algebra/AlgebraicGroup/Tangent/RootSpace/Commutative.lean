/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Values

/-!
# A commutative group has no nontrivial adjoint weights

The adjoint action of a commutative affine group on its Lie algebra is trivial, so a diagonalizable
group mapping to it has only the trivial adjoint weight. In particular a torus has no roots.

More generally, let a diagonalizable group map to an affine group `G` through a commutative
group `A`. Suppose the cotangent space of `G` at the identity is finite projective. Then the image
of `Lie A` in `Lie G` has weight `1`. No such assumption is needed on `A`.

## Main results

* `Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm`: the points of a commutative group
  `A` act trivially on the image of `Lie A` under the differential of a homomorphism from `A`.
* `TauCeti.Bialgebra.derivationComp_mem_adTangentValuedIn_mapDomain_of_isCocomm`: so for a point `g`
  of `A` the image of `Lie(A)(V)` lies in `Ad(g) Lie(G)(V)`.
* `BialgHom.range_dualCotangentMap_le_adjointWeightSpace_one`: if a diagonalizable group maps to `G`
  through a commutative group `A` and the cotangent space of `G` at the identity is finite
  projective, then the image of `Lie A` in `Lie G` has weight `1`.
* `BialgHom.range_dualCotangentMap_self_le_adjointWeightSpace_one`: the case that `A` is the
  diagonalizable group itself.
* `Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm`: there are no nontrivial adjoint
  weights in a commutative group.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

/-- Let `φ` be the comorphism of a homomorphism from a commutative group `A` to an affine group `G`.
Then the image in `G` of every point of `A` acts trivially on the image of `Lie A` in `Lie G`, with
values in every algebra `B`. -/
theorem Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm {R H A B : Type*}
    [CommSemiring R] [CommSemiring H] [CommSemiring A] [HopfAlgebra R H] [HopfAlgebra R A]
    [Coalgebra.IsCocomm R A] [CommSemiring B] [Algebra R B] (φ : H →ₐc[R] A)
    (g : WithConv (A →ₐ[R] TauCeti.Bialgebra.CounitAlgebra R A B))
    (d : Derivation R A (TauCeti.Bialgebra.CounitAlgebra R A B)) :
    adDerivation B (φ.mapDomain (A := TauCeti.Bialgebra.CounitAlgebra R H B) g)
        (TauCeti.derivationComp φ d) =
      TauCeti.derivationComp φ d := by
  rw [← TauCeti.derivationComp_adDerivation, adDerivation_eq_self_of_isCocomm]

/-- Let `φ` be the comorphism of a homomorphism from a commutative group `A` to an affine group `G`,
and let `g` be a point of `A` with values in `B`. If the tangent vector `d` of `A` has values in the
submodule `V` of `B`, then its image in `Lie G` lies in `Ad(g) Lie(G)(V)`. -/
theorem TauCeti.Bialgebra.derivationComp_mem_adTangentValuedIn_mapDomain_of_isCocomm
    {k H A B : Type*} [CommRing k] [CommRing H] [CommRing A] [HopfAlgebra k H] [HopfAlgebra k A]
    [Coalgebra.IsCocomm k A] [CommRing B] [Algebra k B] (φ : H →ₐc[k] A) (g : WithConv (A →ₐ[k] B))
    {V : Submodule k B} {d : Derivation k A (CounitAlgebra k A B)}
    (hd : d ∈ tangentValuedIn k A V) :
    derivationComp φ d ∈ adTangentValuedIn (φ.mapDomain g) V := by
  rw [mem_adTangentValuedIn_iff, ← map_inv, ← CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply,
    Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm, mem_tangentValuedIn_iff]
  intro h
  rw [algEquivSelf_derivationComp_apply]
  exact mem_tangentValuedIn_iff.mp hd _

/-- Suppose the affine group `G` has finite projective cotangent space at the identity. If a
homomorphism from a diagonalizable group to `G` factors through a commutative group `A`,
then the image of `Lie A` in `Lie G` has weight `1`. In particular the Lie algebra of a split torus
of `G` has weight `1`. No assumption on the cotangent space of `A` is needed. -/
theorem BialgHom.range_dualCotangentMap_le_adjointWeightSpace_one {R H A M : Type*} [CommRing R]
    [CommRing H] [CommRing A] [HopfAlgebra R H] [HopfAlgebra R A] [Coalgebra.IsCocomm R A]
    [CommGroup M] [Module.Finite R (TauCeti.Bialgebra.CotangentSpace R H)]
    [Module.Projective R (TauCeti.Bialgebra.CotangentSpace R H)]
    (φ : H →ₐc[R] A) (π : A →ₐc[R] MonoidAlgebra R M) :
    LinearMap.range (Derivation.dualCotangentMap φ) ≤
      Derivation.adjointWeightSpace (π.comp φ) 1 := by
  rintro _ ⟨y, rfl⟩
  rw [(π.comp φ).mem_adjointWeightSpace_iff_adDerivation, ← MonoidAlgebra.one_def, one_smul,
    Derivation.cotangentLinearEquiv_dualCotangentMap, Derivation.mapValue_derivationComp]
  -- The universal point of the diagonalizable group acts trivially on `Lie A`, hence on its image.
  rw [BialgHom.comp_toAlgHom, Derivation.pointInCounitAlgebra_comp,
    Derivation.adDerivation_mapDomain_derivationComp_of_isCocomm]

/-- If the affine group `G` has finite projective cotangent space at the identity, then for every
homomorphism from a diagonalizable group to `G` the image of its differential has weight `1`. -/
theorem BialgHom.range_dualCotangentMap_self_le_adjointWeightSpace_one {R H M : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup M]
    [Module.Finite R (TauCeti.Bialgebra.CotangentSpace R H)]
    [Module.Projective R (TauCeti.Bialgebra.CotangentSpace R H)]
    (π : H →ₐc[R] MonoidAlgebra R M) :
    LinearMap.range (Derivation.dualCotangentMap π) ≤ Derivation.adjointWeightSpace π 1 := by
  simpa only [BialgHom.id_comp] using
    π.range_dualCotangentMap_le_adjointWeightSpace_one (.id R _)

namespace Derivation

open TauCeti

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup M]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **A commutative group has no nontrivial adjoint weights.** -/
@[simp]
theorem nontrivialAdjointWeights_eq_empty_of_isCocomm [Coalgebra.IsCocomm R H]
    (π : H →ₐc[R] MonoidAlgebra R M) : nontrivialAdjointWeights π = ∅ := by
  refine (nontrivialAdjointWeights_eq_empty_iff π).mpr (top_unique ?_)
  simpa only [dualCotangentMap_id, LinearMap.range_id, BialgHom.comp_id] using
    (BialgHom.id R H).range_dualCotangentMap_le_adjointWeightSpace_one π

end Derivation
