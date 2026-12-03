/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Containment
public import TauCeti.Algebra.AlgebraicGroup.Smooth.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.Derivation.Idempotent

/-!
# Smooth closed subgroups with the full Lie algebra

Let `G` be a geometrically connected affine group of finite type over a field, and let
`H ≤ G` be a smooth closed subgroup. If their Lie algebras agree, then `H = G`: a proper
smooth closed subgroup has strictly smaller Lie dimension. The subgroup may be disconnected.
In characteristic zero Cartier's theorem supplies subgroup smoothness automatically.

Over an algebraically closed field the identity component also has the same Lie algebra as
the group, because tangent vectors at the identity kill its defining idempotent.

## Main declarations

* `TauCeti.HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top`: the identity component
  has the same Lie algebra as the group.
* `TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top`: a smooth closed subgroup of a
  geometrically connected finite-type affine group with the full Lie algebra is the whole group.
* `TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_geometricallyConnected`: over any
  characteristic-zero field, a closed subgroup scheme of a geometrically connected finite-type
  affine group with the full Lie algebra is the whole group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section


namespace TauCeti.HopfIdeal

universe u v

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The identity component of a finite-type affine group over an algebraically closed field has
the same Lie algebra as the group. -/
theorem lieSubalgebra_identityComponentHopfIdeal_eq_top :
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).lieSubalgebra (B := k) = ⊤ := by
  let _ : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let e : H := PrimeSpectrum.connectedComponentIdempotent (R := H)
    (Bialgebra.augmentationPoint k H)
  rw [eq_top_iff]
  intro d _
  rw [mem_lieSubalgebra_iff_of_toIdeal_eq_span _
    HopfAlgebra.identityComponentHopfIdeal_toIdeal_eq_span]
  rintro x rfl
  have he : IsIdempotentElem e := PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent _
  rw [map_sub, d.map_one_eq_zero, d.apply_eq_zero_of_isIdempotentElem he, sub_zero]

end AlgClosed

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k H]

/-- A smooth closed subgroup with full Lie algebra in a geometrically connected finite-type
affine group over any field equals the whole group. Only the subgroup is assumed smooth,
and it may be disconnected. -/
theorem eq_bot_of_lieSubalgebra_eq_top (hH : geometricallyConnectedCommHopfAlgProperty k H)
    (I : HopfIdeal k H) [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (hI : I.lieSubalgebra (B := k) = ⊤) : I = ⊥ := by
  by_contra hne
  have hlt := I.finrank_quotientLie_lt hH hne
  rw [(quotientLieEquiv (B := k) I).toLinearEquiv.finrank_eq, hI,
    LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq] at hlt
  exact lt_irrefl _ hlt

/-- Over any field of characteristic zero, a closed subgroup scheme of a geometrically connected
finite-type affine group with the full ambient Lie algebra is the whole group (`I = ⊥`). -/
theorem eq_bot_of_lieSubalgebra_eq_top_of_geometricallyConnected
    {k : Type u} [Field k] [CharZero k] {K : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k K]
    (hK : geometricallyConnectedCommHopfAlgProperty k K) (I : HopfIdeal k K)
    (hI : I.lieSubalgebra (B := k) = ⊤) : I = ⊥ := by
  let _ : Algebra.Smooth k (K ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.of k (K ⧸ I.toIdeal)))
  exact eq_bot_of_lieSubalgebra_eq_top hK I hI

end TauCeti.HopfIdeal
