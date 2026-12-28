/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Multiplicative markings from the Weil pairing

Let `W` be an elliptic curve over a separably closed field in which `N` is invertible.
If the Weil pairing `e_N(P, Q)` of two `N`-torsion points is a primitive `N`-th root of unity,
it generates `μ_N` (`IsPrimitiveRoot.mem_zmultiples_weilPairing`). Since `N` kills `Q`,
there is a unique homomorphism
`IsPrimitiveRoot.weilPairingMarking` from `μ_N`, written additively, to `W[N]` sending
`e_N(P, Q)` to `Q`. Pairing with `P` is a left inverse, so this marking is injective. In
particular `Q` has exact order `N` (`IsPrimitiveRoot.addOrderOf_right_of_weilPairing`).
-/

public noncomputable section

open TauCeti.Isogeny

namespace IsPrimitiveRoot

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] {W : WeierstrassCurve F}
  [W.IsElliptic] {N : ℕ} [NeZero N] {hN : (N : F) ≠ 0}
  {P Q : Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
  (hPQ : IsPrimitiveRoot (((weilPairing W N hN P Q).toMul : Fˣ) : F) N)

include hPQ in
/-- Every element of `μ_N`, written additively, is an integer multiple of the primitive
Weil pairing value `e_N(P, Q)`. -/
theorem mem_zmultiples_weilPairing (x : Additive (rootsOfUnity N F)) :
    x ∈ AddSubgroup.zmultiples (weilPairing W N hN P Q) := by
  simpa only [Subtype.coe_eta, ofMul_toMul] using
    (coe_units_iff.mp hPQ).mem_zmultiples_ofMul_of_isCyclic x

include hPQ in
/-- A primitive Weil pairing value `e_N(P, Q)` has order `N` in `μ_N`, written additively. -/
theorem addOrderOf_weilPairing : addOrderOf (weilPairing W N hN P Q) = N := by
  rw [← ofMul_toMul (weilPairing W N hN P Q), addOrderOf_ofMul_eq_orderOf,
    ← (coe_submonoidClass_iff.mp (coe_units_iff.mp hPQ)).eq_orderOf]

/-- The multiplicative marking determined by the primitive Weil pairing value `e_N(P, Q)`
and its prescribed image `Q`. -/
def weilPairingMarking :
    Additive (rootsOfUnity N F) →+ Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ) :=
  addMonoidHomOfForallMemZMultiples hPQ.mem_zmultiples_weilPairing (g' := Q) (by
    rw [hPQ.addOrderOf_weilPairing]
    exact addOrderOf_dvd_of_nsmul_eq_zero (AddSubgroup.torsionBy.nsmul Q))

/-- The marking sends the Weil pairing of the two points to the second point. -/
@[simp]
theorem weilPairingMarking_apply_weilPairing :
    hPQ.weilPairingMarking (weilPairing W N hN P Q) = Q := by
  rw [weilPairingMarking, addMonoidHomOfForallMemZMultiples_apply_gen]

/-- The image of the primitive pairing value determines the marking among all homomorphisms. -/
theorem eq_weilPairingMarking_of_apply_weilPairing_eq
    {β : Additive (rootsOfUnity N F) →+ Submodule.torsionBy ℤ W.toAffine.Point (N : ℤ)}
    (hβ : β (weilPairing W N hN P Q) = Q) : β = hPQ.weilPairingMarking := by
  rw [AddMonoidHom.eq_iff_eq_on_generator hPQ.mem_zmultiples_weilPairing, hβ,
    weilPairingMarking_apply_weilPairing]

/-- Pairing with the first point is a left inverse of the multiplicative marking. -/
@[simp]
theorem weilPairing_comp_weilPairingMarking :
    (weilPairing W N hN P).comp hPQ.weilPairingMarking = AddMonoidHom.id _ := by
  rw [AddMonoidHom.eq_iff_eq_on_generator hPQ.mem_zmultiples_weilPairing,
    AddMonoidHom.comp_apply, weilPairingMarking_apply_weilPairing, AddMonoidHom.id_apply]

/-- Pairing the first point with the marked point of `ξ` recovers `ξ`. -/
@[simp]
theorem weilPairing_weilPairingMarking (ξ : Additive (rootsOfUnity N F)) :
    weilPairing W N hN P (hPQ.weilPairingMarking ξ) = ξ := by
  rw [← AddMonoidHom.comp_apply, weilPairing_comp_weilPairingMarking, AddMonoidHom.id_apply]

/-- The multiplicative marking embeds `μ_N` in the `N`-torsion of the curve. -/
theorem weilPairingMarking_injective : Function.Injective hPQ.weilPairingMarking :=
  Function.LeftInverse.injective (g := weilPairing W N hN P) hPQ.weilPairing_weilPairingMarking

include hPQ in
/-- If the Weil pairing of two `N`-torsion points is a primitive `N`-th root of unity, then the
second point has exact order `N`: it is the image of `e_N(P, Q)` under the injective marking. -/
theorem addOrderOf_right_of_weilPairing : addOrderOf Q = N := by
  have h := addOrderOf_injective _ hPQ.weilPairingMarking_injective (weilPairing W N hN P Q)
  rwa [weilPairingMarking_apply_weilPairing, hPQ.addOrderOf_weilPairing] at h

end IsPrimitiveRoot
