/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer

/-!
# Dynamic Levi subgroups as identity components of centralizers

Let `l` be a cocharacter of an affine group `G = Spec H` of finite type over a field of
characteristic zero, with unit tangent differential `dl(1)` in `Lie(G)`. The dynamic Levi subgroup
`Z_G(l)` is contained in the centralizer `C_G(dl(1))` and has the same Lie algebra
(`BialgHom.centralizerHopfIdeal_le_leviDefiningHopfIdeal` and
`BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`). When `G` is connected,
so is `Z_G(l)`, and hence `Z_G(l)` is the identity component of `C_G(dl(1))`, as closed subgroup
schemes (`BialgHom.leviDefiningHopfIdeal_eq_identityComponent_centralizerHopfIdeal`).

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed., §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **In characteristic zero, the dynamic Levi subgroup of a cocharacter is the connected
centralizer of its differential.** For a cocharacter `l` of a connected affine group `G` of finite
type over a field of characteristic zero, the dynamic Levi subgroup `Z_G(l)` is the identity
component `C_G(dl(1))°` of the centralizer of the unit tangent differential of `l`, as closed
subgroup schemes of `G`. -/
theorem leviDefiningHopfIdeal_eq_identityComponent_centralizerHopfIdeal
    [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] LaurentPolynomial k) :
    leviDefiningHopfIdeal l =
      (TauCeti.centralizerHopfIdeal (FiniteTypeCommHopfAlgCat.of k H)
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm (derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).identityComponent
      := by
  -- By Cartier's theorem `G` is smooth, so the dynamic Levi of `l` is geometrically connected.
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.of k H))
  refine HopfIdeal.eq_of_lieSubalgebra_eq_of_geometricallyConnected
    (K := _root_.CommHopfAlgCat.of k H)
    l.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
    (HopfIdeal.geometricallyConnected_identityComponent _) ?_
  rw [HopfIdeal.lieSubalgebra_identityComponent]
  exact l.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal

end BialgHom
