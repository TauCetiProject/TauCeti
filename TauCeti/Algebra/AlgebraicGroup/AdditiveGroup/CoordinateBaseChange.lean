/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.LinearAlgebra.SymmetricAlgebra.Scalar
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Base change of the bundled coordinate Hopf algebra of `𝔾ₐ`

`TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv` identifies `K ⊗[k] O(𝔾ₐ)` with the coordinate
bialgebra of `𝔾ₐ` over `K`. This file bundles that equivalence as an isomorphism in
`CommHopfAlgCat K`, so that the base change of `𝔾ₐ` over `k` *is* `𝔾ₐ` over `K` as a commutative
Hopf algebra, and not merely as a bialgebra.

If the prime spectrum of `K` is connected, then so is that of the coordinate algebra of `𝔾ₐ` over
`K` (`SymmetricAlgebra.instConnectedSpacePrimeSpectrum`). The base-change equivalence
transports this to `K ⊗[k] O(𝔾ₐ)`. The ring `K` may have zero divisors or nilpotent elements.

The antipode needs no separate argument: a bialgebra map between Hopf algebras automatically
commutes with the antipodes, which is what `CommHopfAlgCat.isoMk` uses.

The bundled form is what a consumer of a *presentation* needs. It is an abbreviation so that the
existing simp lemmas for `gaScalarTensorBialgEquiv` apply directly to its forward and inverse
maps. A closed subgroup scheme of a group scheme over `k` is a Hopf-ideal quotient of its coordinate
Hopf algebra; base-changing that presentation produces a quotient of `K ⊗[k] O(G)`, and reading the
result as a closed subgroup scheme over `K` means transporting along an isomorphism in
`CommHopfAlgCat K`. This is the
`𝔾ₐ` companion of `TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso`, and, as there, the
extension ring's carrier universe must contain the base ring's; the unbundled bialgebra
equivalence has no such restriction.

## Main declarations

* `TauCeti.AdditiveGroup.coordinateHopfAlgebraBaseChangeIso`: the bundled isomorphism.
* `TauCeti.AdditiveGroup.hom_baseChangeMap_comp_coordinateHopfAlgebraBaseChangeIso_hom`: the base
  change of a homomorphism `𝔾ₐ → G`, read in the standard coordinates, as a bialgebra morphism.
* `TauCeti.AdditiveGroup.connectedSpace_primeSpectrum_baseChange_coordinateHopfAlgebra`:
  the base-changed coordinate algebra has connected prime spectrum if `K` has.
* `TauCeti.AdditiveGroup.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra`:
  the additive group is geometrically connected over every field.

## References

The underlying equivalence is `TauCeti.AdditiveGroup.gaScalarTensorBialgEquiv`, itself the
rank-one case of `SymmetricAlgebra.scalarTensorBialgEquiv`. See W. C. Waterhouse,
*Introduction to Affine Group Schemes*, §1, and J. S. Milne, *Algebraic Groups* (2017), §2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AdditiveGroup

universe u v

variable (k : Type u) (K : Type max u v) [CommRing k] [CommRing K] [Algebra k K]

/-- Base change of the bundled coordinate Hopf algebra of `𝔾ₐ` is the coordinate Hopf algebra of
`𝔾ₐ` over the new base. -/
noncomputable abbrev coordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra k) ≅ coordinateHopfAlgebra K :=
  _root_.CommHopfAlgCat.isoMk (gaScalarTensorBialgEquiv (k := k) (K := K))

/-- The bialgebra morphism underlying the base change of a homomorphism `𝔾ₐ → G`, read in the
standard coordinates of `𝔾ₐ` over the new base. -/
theorem hom_baseChangeMap_comp_coordinateHopfAlgebraBaseChangeIso_hom
    {H : _root_.CommHopfAlgCat.{u} k} (x : H ⟶ coordinateHopfAlgebra k) :
    (CommHopfAlgCat.baseChangeMap (K := K) x ≫
        (coordinateHopfAlgebraBaseChangeIso k K).hom).hom =
      (gaScalarTensorBialgEquiv (k := k) (K := K)).toBialgHom.comp
        (Bialgebra.TensorProduct.map (BialgHom.id K K) x.hom) := by
  rw [_root_.CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_baseChangeMap,
    _root_.CommHopfAlgCat.isoMk_hom, _root_.CommHopfAlgCat.hom_ofHom]

/-- The base change of the coordinate Hopf algebra of `𝔾ₐ` has connected prime spectrum
when that of the extension ring is connected. -/
theorem connectedSpace_primeSpectrum_baseChange_coordinateHopfAlgebra
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    [ConnectedSpace (PrimeSpectrum K)] :
    ConnectedSpace (PrimeSpectrum
      (CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra k))) := by
  let e := (gaScalarTensorBialgEquiv (k := k) (K := K)).toAlgEquiv
  exact e.toRingHom.connectedSpace_primeSpectrum_of_injective e.injective

/-- The coordinate Hopf algebra of the additive group is geometrically connected over every
field. -/
theorem geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
    (k : Type u) [Field k] :
    geometricallyConnectedCommHopfAlgProperty k (coordinateHopfAlgebra k) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  have := connectedSpace_primeSpectrum_baseChange_coordinateHopfAlgebra k K
  let e := Algebra.TensorProduct.comm k (coordinateHopfAlgebra k) K
  exact e.toRingHom.connectedSpace_primeSpectrum_of_injective e.injective

end TauCeti.AdditiveGroup
