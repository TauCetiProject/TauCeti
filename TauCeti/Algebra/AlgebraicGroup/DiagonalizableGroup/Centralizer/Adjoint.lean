/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.WeightSpace

/-!
# Central homomorphisms from diagonalizable groups and the adjoint representation

Let `G` be a geometrically connected affine group of finite type over a field `k`, and let
`D(X) → G` be a homomorphism from the diagonalizable group of a commutative group `X`, with
coordinate map `π : H →ₐc[k] k[X]`. This file proves that the homomorphism is central exactly when
`D(X)` acts trivially on the Lie algebra of `G`.

The Lie algebra of the centralizer of `D(X)` is the subspace of `Lie G` of trivial weight. If this
is all of `Lie G`, the centralizer is `G`, by
`BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`. The group `G` need not
be smooth, no hypothesis on the characteristic is needed, and `D(X)` may be non-reduced or not of
finite type. For example, `D(X)` may be the protorus with character group `ℚ`.

## Main declarations

* `BialgHom.lieSubalgebra_centralizerHopfIdeal_eq_top_iff`: the Lie algebra of the centralizer is
  `Lie G` if and only if `D(X)` has no nontrivial adjoint weights.
* `BialgHom.nontrivialAdjointWeights_eq_empty_of_isCentralPoint`: a central homomorphism has no
  nontrivial adjoint weights, over any commutative ring.
* `BialgHom.adjointWeightSpace_eq_of_toConv_eq_mul`: multiplying a homomorphism `D(X) → G` by a
  central one does not change the adjoint weight spaces.
* `BialgHom.isCentralPoint_iff_nontrivialAdjointWeights_eq_empty`: the coordinate map is a central
  point of `G` if and only if `D(X)` has no nontrivial adjoint weights.
* `BialgHom.isCentralPoint_of_comp`: a homomorphism `D(X) → G` is central if its composite with a
  homomorphism `G → G'` with central kernel is.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory TauCeti WithConv

namespace BialgHom

universe u w

/-- **Multiplying a homomorphism `D(X) → G` by a central one does not change the adjoint weight
spaces.** The central factor `ζ` is a point of `G` with values in `R[X]`, and need not be given as a
homomorphism. -/
theorem adjointWeightSpace_eq_of_toConv_eq_mul {R H X : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommGroup X] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {π π' : H →ₐc[R] MonoidAlgebra R X}
    {ζ : WithConv (H →ₐ[R] MonoidAlgebra R X)} (hζ : HopfAlgebra.IsCentralPoint ζ)
    (h : toConv π.toAlgHom = toConv π'.toAlgHom * ζ) (x : X) :
    Derivation.adjointWeightSpace π x = Derivation.adjointWeightSpace π' x := by
  ext v
  have hζ' : HopfAlgebra.IsCentralPoint
      (Derivation.pointInCounitAlgebra (MonoidAlgebra R X) ζ) := by
    convert hζ.mapValue
      (Bialgebra.CounitAlgebra.algEquivSelf R H (MonoidAlgebra R X)).symm.toAlgHom using 1
    exact WithConv.ofConv_injective (AlgHom.ext fun a ↦ by
      rw [Derivation.pointInCounitAlgebra_apply, AlgHom.mapValue_apply]
      exact (Bialgebra.CounitAlgebra.algEquivSelf_symm_apply R H _ _).symm)
  rw [π.mem_adjointWeightSpace_iff_adDerivation, π'.mem_adjointWeightSpace_iff_adDerivation, h,
    map_mul, ← Derivation.adRepresentation_apply, map_mul, mul_apply_eq_comp,
    Derivation.adRepresentation_apply, Derivation.adRepresentation_apply,
    Derivation.adDerivation_eq_self_of_isCentralPoint _ hζ']

section CommRing

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] {X : Type w} [CommGroup X]
  [Small.{u} X]

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The Lie algebra of the centralizer, for characters in any universe.** The Lie algebra of the
centralizer of `D(X)` is all of `Lie G` exactly when `D(X)` has no nontrivial adjoint weights. -/
theorem lieSubalgebra_centralizerHopfIdeal_eq_top_iff (π : H →ₐc[R] MonoidAlgebra R X) :
    (centralizerHopfIdeal π).lieSubalgebra (B := R) = ⊤ ↔
      Derivation.nontrivialAdjointWeights π = ∅ := by
  have he : ⇑(Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom ⁻¹' {1} = {1} :=
    Set.ext fun _ ↦ map_eq_one_iff _ Shrink.mulEquiv.symm.injective
  rw [← centralizerHopfIdeal_mapDomainBialgHom_shrink_comp.{_, _, _, u},
    ← LieSubalgebra.toSubmodule_inj,
    lieSubalgebra_centralizerHopfIdeal_toSubmodule,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp, he, iSup_singleton,
    Derivation.nontrivialAdjointWeights_eq_empty_iff]
  exact Submodule.map_eq_top_iff

/-- **A central homomorphism from a diagonalizable group acts trivially on the Lie algebra.** The
base is any commutative ring, and `G` need not be smooth or connected. -/
theorem nontrivialAdjointWeights_eq_empty_of_isCentralPoint (π : H →ₐc[R] MonoidAlgebra R X)
    (hπ : HopfAlgebra.IsCentralPoint (toConv π.toAlgHom)) :
    Derivation.nontrivialAdjointWeights π = ∅ := by
  rw [← lieSubalgebra_centralizerHopfIdeal_eq_top_iff,
    (centralizerHopfIdeal_eq_bot_iff_isCentralPoint π).mpr hπ, HopfIdeal.lieSubalgebra_bot]

end CommRing

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
variable {X : Type w} [CommGroup X] [Small.{u} X]

/-- **A homomorphism from a diagonalizable group to a geometrically connected affine group of finite
type is central exactly when it has no nontrivial adjoint weights.** The group need not be
smooth. -/
theorem isCentralPoint_iff_nontrivialAdjointWeights_eq_empty
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) ↔
      Derivation.nontrivialAdjointWeights π = ∅ := by
  have := hH.connectedSpace
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]

/-- **Centrality can be tested modulo a central subgroup.** Let `G → G'` be a homomorphism with
central kernel, with coordinate morphism `f`, where `G` is geometrically connected of finite type. A
homomorphism `D(X) → G` is central as soon as the composite `D(X) → G → G'` is. The kernel may be
non-reduced, `G` need not be smooth, and `G → G'` need not be surjective. -/
theorem isCentralPoint_of_comp (π : H →ₐc[k] MonoidAlgebra k X)
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) {K : _root_.CommHopfAlgCat.{u} k}
    [Module.Finite k (Bialgebra.CotangentSpace k K)] {f : K ⟶ H.obj}
    (hf : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral)
    (hπ : HopfAlgebra.IsCentralPoint (toConv (π.comp f.hom).toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  have := hH.connectedSpace
  -- Relabel the characters by a group in the universe of `k`.
  let i := MonoidAlgebra.mapDomainBialgHom k (Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom
  have hi : HopfAlgebra.IsCentralPoint (toConv ((i.comp π).comp f.hom).toAlgHom) := by
    have h := hπ.mapValue i.toAlgHom
    rwa [AlgHom.mapValue_apply, ofConv_toConv, ← BialgHom.comp_toAlgHom, ← BialgHom.comp_assoc] at h
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    ← centralizerHopfIdeal_mapDomainBialgHom_shrink_comp.{_, _, _, u},
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]
  exact Set.subset_empty_iff.mp <|
    (CommHopfAlgCat.nontrivialAdjointWeights_subset_comp_of_isCentral_kernel f hf (i.comp π)).trans
      (nontrivialAdjointWeights_eq_empty_of_isCentralPoint _ hi).subset

end BialgHom
