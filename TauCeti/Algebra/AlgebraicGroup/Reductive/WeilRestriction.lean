/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Property

/-!
# Weil restriction of reductive groups

Let `L / k` be a finite separable field extension and `G` an affine group of finite type over `L`.
The Weil restriction `Res_{L/k} G` is reductive if and only if `G` is reductive. This is an instance
of the criterion `TauCeti.FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff`, because reductivity is
invariant under extension of the ground field and a finite product is reductive if and only if every
factor is.

Separability cannot be dropped: `Res_{L/k} 𝔾ₘ` is not reductive for a nontrivial finite purely
inseparable extension `L / k`, by
`TauCeti.Algebra.WeilRestriction.not_reductive_multiplicativeGroup_of_isPurelyInseparable`.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.weilRestriction_iff`: `Res_{L/k} G` is reductive if and only
  if `G` is.
* `TauCeti.reductiveCommHopfAlgProperty.iff_of_bialgEquiv_weilRestriction`: the same for a group
  isomorphic to `Res_{L/k} G`.
* `TauCeti.reductiveCommHopfAlgProperty.connectedSpace_tensorProduct_weilRestriction`: if `G` is
  reductive, then `Res_{L/k} G` is connected over every field extension of `k`.

## References

* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations, and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §3.3.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L]

/-- **The Weil restriction of an affine group along a finite separable field extension is reductive
if and only if the group is.** -/
theorem reductiveCommHopfAlgProperty.weilRestriction_iff (H : FiniteTypeCommHopfAlgCat.{u, u} L) :
    reductiveCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) ↔
      reductiveCommHopfAlgProperty L H :=
  FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff reductiveCommHopfAlgProperty
    (fun _ _ _ _ _ ↦ reductiveCommHopfAlgProperty.baseChange_iff)
    (fun _ _ _ _ _ ↦ reductiveCommHopfAlgProperty.iteratedTensorProduct_iff) H

/-- An affine group over `k` that is isomorphic to the Weil restriction of an affine group `G` along
a finite separable field extension is reductive if and only if `G` is. -/
theorem reductiveCommHopfAlgProperty.iff_of_bialgEquiv_weilRestriction
    {R : FiniteTypeCommHopfAlgCat.{u, u} k} {H : FiniteTypeCommHopfAlgCat.{u, u} L}
    (e : R ≃ₐc[k] Algebra.WeilRestriction k L H) :
    reductiveCommHopfAlgProperty k R ↔ reductiveCommHopfAlgProperty L H :=
  ((reductiveCommHopfAlgProperty k).prop_iff_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk e))).trans (weilRestriction_iff H)

open TensorProduct in
/-- **The Weil restriction of a reductive group is geometrically connected.** If `G` is reductive
over a finite separable extension `L` of `k`, then `Res_{L/k} G` is connected over every field
extension of `k`. -/
theorem reductiveCommHopfAlgProperty.connectedSpace_tensorProduct_weilRestriction
    {H : FiniteTypeCommHopfAlgCat.{u, u} L} (hH : reductiveCommHopfAlgProperty L H)
    (K : Type*) [Field K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum (K ⊗[k] Algebra.WeilRestriction k L H)) := by
  have h := ((reductiveCommHopfAlgProperty_iff k _).1
    (weilRestriction_iff (k := k) H |>.2 hH)).2.1.connectedSpace_tensorProduct k K
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm k K _).toRingEquiv).connectedSpace_iff.2 h

end TauCeti
