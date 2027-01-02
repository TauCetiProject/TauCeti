/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.TensorProduct.CommonOverfield
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Geometric connectedness under base change

Geometric connectedness of a commutative Hopf algebra is preserved by and descends along extension
of the base field. In particular, `H` is geometrically connected over `k` if and only if the scalar
extension `K ⊗[k] H` is geometrically connected over any field extension `K / k`.
The base field, extension field, and coordinate algebra may lie in independent universes.

If `K` is algebraically closed, ordinary connectedness of `K ⊗[k] H` suffices. Thus geometric
connectedness can be checked over a single algebraically closed extension, such as the algebraic
closure of `k`, without a finite-type assumption.

Preservation compares an arbitrary further extension `L / K` with the original geometric
connectedness condition using the canonical algebra equivalence

```text
L ⊗[K] (K ⊗[k] H) ≃ L ⊗[k] H.
```

For descent, a common overfield of `K` and an arbitrary extension of `k` compares the
two scalar extensions, after which connectedness descends along an injective map.

## Main declarations

* `TauCeti.geometricallyConnectedCommHopfAlgProperty.connectedSpace_tensorProduct`: geometric
  connectedness gives connectedness after a field extension in any universe.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.of_connectedSpace`: an affine group with
  connected spectrum is geometrically connected.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.baseChange`: geometric connectedness is
  preserved by extension of the base field.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.of_baseChange`: geometric connectedness
  descends from an extension of the base field.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.baseChange_iff`: geometric connectedness is
  equivalent before and after extension of the base field.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange`: geometric
  connectedness can be tested over any single algebraically closed extension.
* `TauCeti.CommHopfAlgCat.connectedSpace_baseChange_baseChange`: over a base ring, the geometric
  fibres of a base change are connected if those of the group are.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.a.
-/

public section

open scoped TensorProduct

namespace TauCeti

attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe u v w x

/-- A geometrically connected commutative Hopf algebra has connected spectrum after every field
extension, including extensions in a different universe from the base field.
No finite-type assumption is needed. -/
theorem geometricallyConnectedCommHopfAlgProperty.connectedSpace_tensorProduct
    (k : Type u) (K : Type w) [Field k] [Field K] [Algebra k K]
    (H : CommHopfAlgCat.{v} k)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) :
    ConnectedSpace (PrimeSpectrum ((H : Type v) ⊗[k] K)) := by
  have : ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] (H : Type v))) :=
    hH.connectedSpace_algebraicClosureBaseChange
  exact connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed_tensorProduct k H
    (AlgebraicClosure k) K

/-- **An affine group with connected spectrum is geometrically connected** over its base field.
The counit supplies the rational point of the spectrum. No finite-type assumption is needed, and
the base field and the coordinate algebra may lie in independent universes. -/
theorem geometricallyConnectedCommHopfAlgProperty.of_connectedSpace (k : Type u) [Field k]
    (H : CommHopfAlgCat.{v} k) [ConnectedSpace (PrimeSpectrum H)] :
    geometricallyConnectedCommHopfAlgProperty k H :=
  (geometricallyConnectedCommHopfAlgProperty_iff k H).mpr fun K _ _ ↦
    connectedSpace_primeSpectrum_tensorProduct_of_algHom (Bialgebra.counitAlgHom k H) K

/-- **Geometric connectedness is preserved by extension of the base field.**

For fields `k → K`, if the spectrum of `H ⊗[k] L` is connected for every field extension
`L / k`, then the spectrum of `(K ⊗[k] H) ⊗[K] L` is connected for every field extension
`L / K`. The two rings are identified by cancellation of successive scalar extensions. -/
theorem geometricallyConnectedCommHopfAlgProperty.baseChange
    (k : Type u) (K : Type w) [Field k] [Field K] [Algebra k K]
    (H : CommHopfAlgCat.{v} k)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) :
    geometricallyConnectedCommHopfAlgProperty K
      (CommHopfAlgCat.baseChange (K := K) H) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro L _ _
  let _ : Algebra k L := Algebra.compHom L (algebraMap k K)
  let _ : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.baseChangeTowerRightAlgEquiv k K H L).toRingEquiv).connectedSpace_iff.mpr
      (hH.connectedSpace_tensorProduct k L H)

/-- **Geometric connectedness descends from an extension of the base field.**

If `K ⊗[k] H` is geometrically connected over a field extension `K / k`, then `H` is
geometrically connected over `k`. -/
theorem geometricallyConnectedCommHopfAlgProperty.of_baseChange
    (k : Type u) (K : Type w) [Field k] [Field K] [Algebra k K]
    (H : CommHopfAlgCat.{v} k)
    (hH : geometricallyConnectedCommHopfAlgProperty K
      (CommHopfAlgCat.baseChange (K := K) H)) :
    geometricallyConnectedCommHopfAlgProperty k H := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro L _ _
  let d := Algebra.TensorProduct.commonOverfield k K L
  have hΩ : ConnectedSpace (PrimeSpectrum ((H : Type v) ⊗[k] d.Ω)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv (d.comparison H)).connectedSpace_iff.mp
      (hH.connectedSpace_tensorProduct K d.Ω (CommHopfAlgCat.baseChange (K := K) H))
  exact (d.map H).toRingHom.connectedSpace_primeSpectrum_of_injective (d.map_injective H)

/-- Geometric connectedness is equivalent before and after extension of the base field. -/
theorem geometricallyConnectedCommHopfAlgProperty.baseChange_iff
    (k : Type u) (K : Type w) [Field k] [Field K] [Algebra k K]
    (H : CommHopfAlgCat.{v} k) :
    geometricallyConnectedCommHopfAlgProperty K
        (CommHopfAlgCat.baseChange (K := K) H) ↔
      geometricallyConnectedCommHopfAlgProperty k H :=
  ⟨geometricallyConnectedCommHopfAlgProperty.of_baseChange k K H,
    geometricallyConnectedCommHopfAlgProperty.baseChange k K H⟩

/-- Geometric connectedness can be tested by ordinary connectedness after a single algebraically
closed field extension. In particular, one may use the algebraic closure of the base field.
Neither a finite-type hypothesis nor a common universe for the fields and algebra is needed. -/
theorem geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange
    (k : Type u) (K : Type w) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    (H : CommHopfAlgCat.{v} k) :
    geometricallyConnectedCommHopfAlgProperty k H ↔
      ConnectedSpace (PrimeSpectrum (K ⊗[k] (H : Type v))) :=
  (geometricallyConnectedCommHopfAlgProperty.baseChange_iff k K H).symm.trans
    ((geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K
      (CommHopfAlgCat.baseChange (K := K) H)).trans
      (PrimeSpectrum.homeomorphOfRingEquiv
        (H.baseChangeAlgEquiv (K := K)).toRingEquiv).connectedSpace_iff)

/-- **The geometric fibres of a base change** of an affine group over a ring are geometric fibres of
the group. So they are connected if the geometric fibres of the group are. -/
theorem CommHopfAlgCat.connectedSpace_baseChange_baseChange {R : Type u} [CommRing R]
    {H : _root_.CommHopfAlgCat.{v} R}
    (hconn : ∀ (E : Type x) [Field E] [IsAlgClosed E] [Algebra R E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
    (S : Type w) [CommRing S] [Algebra R S] (E : Type x) [Field E] [IsAlgClosed E] [Algebra S E] :
    ConnectedSpace (PrimeSpectrum (E ⊗[S] CommHopfAlgCat.baseChange (K := S) H)) := by
  let _ : Algebra R E := Algebra.compHom E (algebraMap R S)
  have : IsScalarTower R S E := .of_algebraMap_eq' rfl
  exact PrimeSpectrum.connectedSpace_tensorProduct_tensorProduct_iff.mpr (hconn E)

end TauCeti
