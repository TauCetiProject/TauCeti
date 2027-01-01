/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Splitting

/-!
# Weil restriction of connected groups

Let `L / k` be a finite separable field extension and `G` a connected affine group over `L`, not
necessarily of finite type. Then the Weil restriction `Res_{L/k} G` is connected, also after every
extension of the field `k`. Indeed, over an algebraic closure of `k` it becomes the product of the
conjugates of `G` along the embeddings of `L`
(`TauCeti.CommHopfAlgCat.baseChangeWeilRestrictionIso`), and these are connected because `G` is
geometrically connected.

## Main results

* `TauCeti.geometricallyConnectedCommHopfAlgProperty.weilRestriction`: `Res_{L/k} G` is
  geometrically connected.
* `TauCeti.connectedSpace_tensorProduct_weilRestriction`: `Res_{L/k} G` is connected over every
  field extension of `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.a and §2.i.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u w

variable (k : Type u) {L : Type w} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L]

/-- **The Weil restriction of a connected affine group along a finite separable field extension is
geometrically connected.** -/
theorem geometricallyConnectedCommHopfAlgProperty.weilRestriction (H : CommHopfAlgCat.{u} L)
    [ConnectedSpace (PrimeSpectrum H)] :
    geometricallyConnectedCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) := by
  let Ω := AlgebraicClosure k
  have := Algebra.IsFiniteSplit.finite_algHom k Ω L
  refine of_baseChange k Ω _ <| (geometricallyConnectedCommHopfAlgProperty Ω).prop_of_iso
    (CommHopfAlgCat.baseChangeWeilRestrictionIso k L Ω H).symm <| iteratedTensorProduct _ fun τ ↦ ?_
  let _ := (τ : L →+* Ω).toAlgebra
  exact baseChange L Ω H (of_connectedSpace L H)

/-- The Weil restriction of a connected affine group along a finite separable field extension
`L / k` is connected over every field extension `K` of `k`. -/
theorem connectedSpace_tensorProduct_weilRestriction (H : Type u) [CommRing H] [HopfAlgebra L H]
    [ConnectedSpace (PrimeSpectrum H)] (K : Type*) [Field K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum (K ⊗[k] Algebra.WeilRestriction k L H)) :=
  (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm k K _).toRingEquiv).connectedSpace_iff.2
      ((geometricallyConnectedCommHopfAlgProperty.weilRestriction k
        (.of L H)).connectedSpace_tensorProduct k K)

end TauCeti
