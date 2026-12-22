/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Coordinate
import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry

/-!
# Connectedness of the Weil restriction of the multiplicative group

Let `B` be a finite-dimensional commutative algebra over a field `k`. The Weil restriction
`Res_{B/k} 𝔾ₘ`, with coordinate Hopf algebra `WeilRestriction k B B[T;T⁻¹]`, is geometrically
connected. This applies in particular to `B = K` for a finite field extension `K / k`. Together
with smoothness and commutativity (`WeilRestriction.instSmooth`, `WeilRestriction.instIsCocomm`),
`Res_{K/k} 𝔾ₘ` is then a smooth connected commutative group. For `K / k` purely inseparable and
nontrivial it is the standard example of a pseudo-reductive group which is not reductive; neither
of these two properties is proved here.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.geometricallyConnectedCommHopfAlgProperty_multiplicativeGroup`:
  the Weil restriction of `𝔾ₘ` along a finite-dimensional algebra over a field is geometrically
  connected.

## Proof

The comparison `multiplicativeGroupUnitEquiv` identifies the Weil restriction with
the principal open defined by the norm form. After scalar extension to a field its
spectrum is irreducible by `TauCeti.UnitGroup.irreducibleSpace_baseChange_iff`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §1.1 and §A.5.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

universe u

variable {k : Type u} {B : Type*} [Field k] [CommRing B] [Algebra k B] [Module.Finite k B]

/-- **The Weil restriction of `𝔾ₘ` is geometrically connected.** For a finite-dimensional
commutative algebra `B` over a field `k`, the coordinate Hopf algebra
`WeilRestriction k B B[T;T⁻¹]` of `Res_{B/k} 𝔾ₘ` stays connected after every extension of `k`. -/
theorem geometricallyConnectedCommHopfAlgProperty_multiplicativeGroup :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.of k (WeilRestriction k B B[T;T⁻¹])) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_of_isAlgClosed]
  intro K _ _ _
  let W := WeilRestriction k B B[T;T⁻¹]
  let b := Module.Free.chooseBasis k B
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
    (multiplicativeGroupUnitEquiv b)
  have := (UnitGroup.irreducibleSpace_baseChange_iff b K).mpr inferInstance
  let c := (Algebra.TensorProduct.comm k W K).toRingEquiv.trans e.toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv c).connectedSpace_iff.mpr inferInstance

end TauCeti.Algebra.WeilRestriction
