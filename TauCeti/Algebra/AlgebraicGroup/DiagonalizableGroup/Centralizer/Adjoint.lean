/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra

/-!
# Central homomorphisms from diagonalizable groups and the adjoint representation

Let `G` be a smooth geometrically connected affine group of finite type over a field `k`, and let
`D(X) → G` be a homomorphism from the diagonalizable group of a commutative group `X`, with
coordinate map `π : H →ₐc[k] k[X]`. This file proves that the homomorphism is central exactly when
`D(X)` acts trivially on the Lie algebra of `G`.

The centralizer of `D(X)` is smooth because `G` is, and its Lie algebra is the subspace of `Lie G`
of trivial weight. If this is all of `Lie G`, the centralizer is `G`, because `G` is geometrically
connected. No hypothesis on the characteristic is needed, and `D(X)` may be non-reduced or not of
finite type. For example, `D(X)` may be the protorus with character group `ℚ`.

## Main declarations

* `BialgHom.lieSubalgebra_centralizerHopfIdeal_eq_top_iff`: the Lie algebra of the centralizer is
  `Lie G` if and only if `D(X)` has no nontrivial adjoint weights.
* `BialgHom.nontrivialAdjointWeights_eq_empty_of_isCentralPoint`: a central homomorphism has no
  nontrivial adjoint weights, over any commutative ring.
* `BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: the centralizer of
  `D(X)` is `G` if and only if `D(X)` has no nontrivial adjoint weights.
* `BialgHom.isCentralPoint_iff_nontrivialAdjointWeights_eq_empty`: the same criterion for the
  coordinate map to be a central point of `G`.
* `BialgHom.isCentralPoint_of_isCentral_kernelHopfIdeal`: a homomorphism `D(X) → G` is central if
  its composite with a homomorphism `G → G'` with central kernel is.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory TauCeti WithConv

namespace BialgHom

universe u w

section CommRing

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] {X : Type w} [CommGroup X]
  [Small.{u} X]

/-- Relabelling the characters by a group in the universe of `R` does not change the centralizer. -/
private theorem centralizerHopfIdeal_shrink_comp (π : H →ₐc[R] MonoidAlgebra R X) :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom R
      (Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom).comp π) = centralizerHopfIdeal π :=
  centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_leftInverse π _ Shrink.mulEquiv.toMonoidHom
    (MonoidHom.ext Shrink.mulEquiv.apply_symm_apply)

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The Lie algebra of the centralizer, for characters in any universe.** The Lie algebra of the
centralizer of `D(X)` is all of `Lie G` exactly when `D(X)` has no nontrivial adjoint weights. -/
theorem lieSubalgebra_centralizerHopfIdeal_eq_top_iff (π : H →ₐc[R] MonoidAlgebra R X) :
    (centralizerHopfIdeal π).lieSubalgebra (B := R) = ⊤ ↔
      Derivation.nontrivialAdjointWeights π = ∅ := by
  have he : ⇑(Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom ⁻¹' {1} = {1} :=
    Set.ext fun _ ↦ map_eq_one_iff _ Shrink.mulEquiv.symm.injective
  rw [← centralizerHopfIdeal_shrink_comp, ← LieSubalgebra.toSubmodule_inj,
    lieSubalgebra_centralizerHopfIdeal_toSubmodule,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp, he, iSup_singleton,
    Derivation.nontrivialAdjointWeights_eq_empty_iff]
  exact Submodule.map_eq_top_iff

/-- **A central homomorphism from a diagonalizable group acts trivially on the Lie algebra.** The
base is any commutative ring, and `G` need not be smooth or connected. -/
theorem nontrivialAdjointWeights_eq_empty_of_isCentralPoint {π : H →ₐc[R] MonoidAlgebra R X}
    (hπ : HopfAlgebra.IsCentralPoint (toConv π.toAlgHom)) :
    Derivation.nontrivialAdjointWeights π = ∅ := by
  rw [← lieSubalgebra_centralizerHopfIdeal_eq_top_iff,
    (centralizerHopfIdeal_eq_bot_iff_isCentralPoint π).mpr hπ, HopfIdeal.lieSubalgebra_bot]

end CommRing

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H]
variable {X : Type w} [CommGroup X] [Small.{u} X]

/-- **A diagonalizable subgroup of a smooth geometrically connected affine group is centralized by
the whole group exactly when it has no nontrivial adjoint weights**, that is, when it acts trivially
on the Lie algebra. The homomorphism `D(X) → G` need not be a closed immersion. -/
theorem centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X) :
    centralizerHopfIdeal π = ⊥ ↔ Derivation.nontrivialAdjointWeights π = ∅ := by
  rw [← lieSubalgebra_centralizerHopfIdeal_eq_top_iff]
  have : Algebra.Smooth k (H ⧸ (centralizerHopfIdeal π).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π)
  exact ⟨fun h ↦ by rw [h, HopfIdeal.lieSubalgebra_bot],
    HopfIdeal.eq_bot_of_lieSubalgebra_eq_top hH _⟩

/-- **A homomorphism from a diagonalizable group to a smooth geometrically connected affine group is
central exactly when it has no nontrivial adjoint weights.** -/
theorem isCentralPoint_iff_nontrivialAdjointWeights_eq_empty
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) ↔
      Derivation.nontrivialAdjointWeights π = ∅ := by
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty hH]

/-- **Centrality can be tested modulo a central subgroup.** Let `G → G'` be a homomorphism with
central kernel, with coordinate morphism `f`, where `G` is smooth and geometrically connected. A
homomorphism `D(X) → G` is central as soon as the composite `D(X) → G → G'` is. The kernel may be
non-reduced, and `G → G'` need not be surjective. -/
theorem isCentralPoint_of_isCentral_kernelHopfIdeal
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) {K : _root_.CommHopfAlgCat.{u} k}
    [Module.Finite k (Bialgebra.CotangentSpace k K)] {f : K ⟶ H.obj}
    (hf : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral) {π : H →ₐc[k] MonoidAlgebra k X}
    (hπ : HopfAlgebra.IsCentralPoint (toConv (π.comp f.hom).toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  -- Relabel the characters by a group in the universe of `k`.
  let i := MonoidAlgebra.mapDomainBialgHom k (Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom
  have hi : HopfAlgebra.IsCentralPoint (toConv ((i.comp π).comp f.hom).toAlgHom) := by
    refine (HopfAlgebra.isCentralPoint_def _).mpr fun B _ _ φ g ↦ ?_
    simpa [AlgHom.mapValue_apply, AlgHom.comp_assoc] using
      hπ.commute_mapValue (φ.comp (i : MonoidAlgebra k X →ₐ[k] _)) g
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint, ← centralizerHopfIdeal_shrink_comp,
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty hH]
  exact Set.subset_empty_iff.mp <|
    (CommHopfAlgCat.nontrivialAdjointWeights_subset_comp_of_isCentral_kernel f hf (i.comp π)).trans
      (nontrivialAdjointWeights_eq_empty_of_isCentralPoint hi).subset

end BialgHom
