/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Faithful
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# A faithful completely reducible representation makes a group reductive

Over a field `k` of characteristic zero, a geometrically connected affine group of finite type
which has a faithful completely reducible finite-dimensional representation is reductive.

Smoothness is Cartier's theorem. The unipotent radical of the geometric fibre is trivial, by
`unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_of_isFaithful` in the namespace
`TauCeti.FiniteTypeCommHopfAlgCat`: after extension to an algebraic closure the representation stays
faithful and, in characteristic zero, completely reducible.

Characteristic zero is needed. For a purely inseparable extension `k'/k` of degree `p`, the Weil
restriction of `𝔾_m` from `k'` to `k` acts faithfully and irreducibly on `k'` by multiplication,
but it is not reductive: its geometric fibre has a nontrivial unipotent radical. The hypothesis
enters through Cartier's theorem and through the ascent of complete reducibility. Geometric
connectedness is needed because reductive groups are connected by definition here: the constant
group `ℤ/2ℤ` acting on `k` by a sign is faithful and completely reducible but not reductive.

## Main results

* `TauCeti.reductive_identityComponent_of_isFaithful_of_isCompletelyReducible`: over a field of
  characteristic zero, let an affine group of finite type, connected or not, have a faithful
  completely reducible representation. Then the identity component of its extension to the algebraic
  closure is reductive.
* `TauCeti.reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible`: a geometrically
  connected affine group of finite type over a field of characteristic zero with a faithful
  completely reducible representation is reductive.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a, 19.b and 22.
* J. S. Milne, *Shimura varieties and moduli*, proof of Corollary 6.5.
-/

public section

namespace TauCeti

universe u

/-- **A faithful completely reducible representation makes the identity component reductive.** Over
a field of characteristic zero, let an affine group of finite type, connected or not, have a
faithful completely reducible representation. Then the identity component of its extension to the
algebraic closure is reductive. -/
theorem reductive_identityComponent_of_isFaithful_of_isCompletelyReducible
    {k : Type u} [Field k] [CharZero k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {M : Type u} [AddCommMonoid M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    (hcr : Comodule.IsCompletelyReducible k H M) :
    reductiveCommHopfAlgProperty (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.identityComponent
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)) := by
  let HK := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
  let _ : IsReduced HK := HopfAlgebra.isReduced_of_charZero (AlgebraicClosure k) _
  exact HK.reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation
    (H.unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_of_isFaithful hM hcr)

/-- **A faithful completely reducible representation makes a connected group reductive.** Over a
field of characteristic zero, a geometrically connected affine group of finite type with a
faithful completely reducible representation is reductive. -/
theorem reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible
    {k : Type u} [Field k] [CharZero k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {M : Type u} [AddCommMonoid M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    (hcr : Comodule.IsCompletelyReducible k H M) :
    reductiveCommHopfAlgProperty k H :=
  (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation
    k H).mpr ⟨(smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k H.obj),
      hconnected, H.unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_of_isFaithful hM hcr⟩

end TauCeti
