/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import Mathlib.RingTheory.Etale.Field
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.WeilRestriction.Connected

/-!
# Weil restriction of connected groups

Let `L / k` be a finite separable field extension and `G` a connected affine group over `L`, not
necessarily of finite type. Then the Weil restriction `Res_{L/k} G` is connected, also after every
extension of the field `k`. Indeed, `G` is geometrically connected, because it has the identity as a
rational point, and Weil restriction preserves geometric connectedness of affine schemes
(`TauCeti.Algebra.WeilRestriction.connectedSpace_primeSpectrum_tensorProduct`).

## Main results

* `TauCeti.geometricallyConnectedCommHopfAlgProperty.weilRestriction`: `Res_{L/k} G` is
  geometrically connected.
* `TauCeti.connectedSpace_tensorProduct_weilRestriction`: `Res_{L/k} G` is connected over every
  field extension of `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.a and §2.i.
-/

public section

open CategoryTheory PrimeSpectrum
open scoped TensorProduct

namespace TauCeti

universe u v w

variable (k : Type u) {L : Type w} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L]

/-- **The Weil restriction of a connected affine group along a finite separable field extension is
geometrically connected.** -/
theorem geometricallyConnectedCommHopfAlgProperty.weilRestriction (H : CommHopfAlgCat.{v} L)
    [ConnectedSpace (PrimeSpectrum H)] :
    geometricallyConnectedCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) := by
  have : Algebra.FormallyEtale k L := .of_isSeparable k L
  exact (geometricallyConnectedCommHopfAlgProperty_iff k _).2 fun K _ _ ↦
    Algebra.WeilRestriction.connectedSpace_primeSpectrum_tensorProduct k
      (fun F _ _ ↦ connectedSpace_primeSpectrum_tensorProduct_of_algHom
        (Bialgebra.counitAlgHom L H) F) K

/-- The Weil restriction of a connected affine group along a finite separable field extension
`L / k` is connected over every field extension `K` of `k`. -/
theorem connectedSpace_tensorProduct_weilRestriction (H : Type v) [CommRing H] [HopfAlgebra L H]
    [ConnectedSpace (PrimeSpectrum H)] (K : Type*) [Field K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum (K ⊗[k] Algebra.WeilRestriction k L H)) :=
  (homeomorphOfRingEquiv (Algebra.TensorProduct.comm k K _).toRingEquiv).connectedSpace_iff.2
    ((geometricallyConnectedCommHopfAlgProperty.weilRestriction k
      (.of L H)).connectedSpace_tensorProduct k K)

end TauCeti
