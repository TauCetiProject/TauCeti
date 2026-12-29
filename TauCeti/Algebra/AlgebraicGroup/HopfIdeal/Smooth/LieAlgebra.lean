/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.Derivation.Idempotent

/-!
# Smooth closed subgroups with the full Lie algebra

Let `G` be a geometrically connected affine group of finite type over a field, and let
`H ≤ G` be a smooth closed subgroup. If their Lie algebras agree, then `H = G`: a proper
smooth closed subgroup has strictly smaller Lie dimension. The subgroup may be disconnected.
In characteristic zero Cartier's theorem supplies subgroup smoothness automatically.

The identity component also has the same Lie algebra as the group, because tangent vectors at
the identity kill its defining idempotent.

Applied inside the coordinate ring of a geometrically connected closed subgroup `A`, this gives
the Lie inclusion criterion: in characteristic zero, `A` is contained in a closed subgroup `J`
exactly when `Lie(A) ⊆ Lie(J)`. Indeed the image of `J` in `O(A)` cuts out `A ∩ J`, whose Lie
algebra is `Lie(A) ∩ Lie(J) = Lie(A)`. Two geometrically connected closed subgroups with the same
Lie algebra are therefore equal.

## Main declarations

* `TauCeti.HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top`: the identity component
  has the same Lie algebra as the group.
* `TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top`: a smooth closed subgroup of a
  geometrically connected finite-type affine group with the full Lie algebra is the whole group.
* `TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero`: over any
  characteristic-zero field, a closed subgroup scheme of a geometrically connected finite-type
  affine group with the full Lie algebra is the whole group.
* `TauCeti.HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected_of_smooth`: over any field, a
  geometrically connected closed subgroup `A` of finite type lies in a closed subgroup `J` if
  `Lie(A) ⊆ Lie(J)` and `A ∩ J` is smooth.
* `TauCeti.HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected`: over any field, a
  smooth closed subgroup of a geometrically connected closed subgroup of finite type is equal to it
  if the Lie algebras agree.
* `TauCeti.HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected`,
  `TauCeti.HopfIdeal.le_iff_lieSubalgebra_le_of_geometricallyConnected`: over any
  characteristic-zero field, a geometrically connected closed subgroup `A` of finite type lies in a
  closed subgroup `J` exactly when `Lie(A) ⊆ Lie(J)`.
* `TauCeti.HopfIdeal.eq_of_lieSubalgebra_eq_of_geometricallyConnected`: over any
  characteristic-zero field, geometrically connected closed subgroups of finite type with the same
  Lie algebra are equal.
* `TauCeti.HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le`: in characteristic
  zero, a homomorphism from a connected group factors through a closed subgroup exactly when its
  differential does.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u v

section IdentityComponent

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The identity component of a finite-type affine group over a field has the same Lie algebra as
the group. -/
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

end IdentityComponent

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
theorem eq_bot_of_lieSubalgebra_eq_top_of_charZero
    {k : Type u} [Field k] [CharZero k] {K : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k K]
    (hK : geometricallyConnectedCommHopfAlgProperty k K) (I : HopfIdeal k K)
    (hI : I.lieSubalgebra (B := k) = ⊤) : I = ⊥ := by
  let _ : Algebra.Smooth k (K ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.of k (K ⧸ I.toIdeal)))
  exact eq_bot_of_lieSubalgebra_eq_top hK I hI

/-- If `Lie(A) ⊆ Lie(J)` for closed subgroups `A` and `J`, then the closed subgroup `A ∩ J` of `A`,
cut out by the image of `J` in the coordinate ring of `A`, has the full Lie algebra. -/
theorem lieSubalgebra_map_mkBialgHom_eq_top {K : _root_.CommHopfAlgCat.{v} k} {A J : HopfIdeal k K}
    (hLie : A.lieSubalgebra (B := k) ≤ J.lieSubalgebra (B := k)) :
    (J.map (Bialgebra.Quotient.mkBialgHom A.toIdeal)).lieSubalgebra (B := k) = ⊤ := by
  rw [eq_top_iff]
  intro d _
  rw [lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
    ← quotientLieHom_apply, ← quotientLieEquiv_apply_coe]
  exact hLie (quotientLieEquiv A d).property

/-- **Lie inclusion criterion for smooth intersections**, over any field: a geometrically connected
closed subgroup `A` of finite type is contained in a closed subgroup `J` as soon as
`Lie(A) ⊆ Lie(J)` and `A ∩ J` is smooth. The ambient group need not be of finite type.

The order on Hopf ideals reverses inclusion of closed subgroups, so `J ≤ A` says that the closed
subgroup cut out by `A` lies in the one cut out by `J`, and `A ⊔ J` cuts out `A ∩ J`. -/
theorem le_of_lieSubalgebra_le_of_geometricallyConnected_of_smooth
    {K : _root_.CommHopfAlgCat.{v} k} {A J : HopfIdeal k K} [Algebra.FiniteType k (K ⧸ A.toIdeal)]
    [Algebra.Smooth k (K ⧸ (A ⊔ J).toIdeal)]
    (hA : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient K A))
    (hLie : A.lieSubalgebra (B := k) ≤ J.lieSubalgebra (B := k)) : J ≤ A := by
  -- The image of `J` in `O(A)` cuts out `A ∩ J` inside `A`, and has the full Lie algebra.
  have e : ((K ⧸ A.toIdeal) ⧸ (J.map (Bialgebra.Quotient.mkBialgHom A.toIdeal)).toIdeal) ≃ₐ[k]
      K ⧸ (A ⊔ J).toIdeal := by
    rw [map_toIdeal, sup_toIdeal]
    exact DoubleQuot.quotQuotEquivQuotSupₐ k A.toIdeal J.toIdeal
  have : Algebra.Smooth k
      ((K ⧸ A.toIdeal) ⧸ (J.map (Bialgebra.Quotient.mkBialgHom A.toIdeal)).toIdeal) :=
    .of_equiv e.symm
  have hJ := eq_bot_of_lieSubalgebra_eq_top hA _ (lieSubalgebra_map_mkBialgHom_eq_top hLie)
  rwa [map_eq_bot_iff_le_ker _ _ (Bialgebra.Quotient.mkBialgHom_surjective A.toIdeal),
    kerOfSurjective_mkBialgHom] at hJ

/-- **A smooth closed subgroup of a geometrically connected closed subgroup with the same Lie
algebra is equal to it**, over any field. The ambient group need not be of finite type.

The order on Hopf ideals reverses inclusion of closed subgroups, so `A ≤ J` says that the closed
subgroup cut out by `J` lies in the one cut out by `A`. -/
theorem eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected {K : _root_.CommHopfAlgCat.{v} k}
    {A J : HopfIdeal k K} [Algebra.FiniteType k (K ⧸ A.toIdeal)] [Algebra.Smooth k (K ⧸ J.toIdeal)]
    (hA : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient K A)) (h : A ≤ J)
    (hLie : A.lieSubalgebra (B := k) ≤ J.lieSubalgebra (B := k)) : A = J := by
  have : Algebra.Smooth k (K ⧸ (A ⊔ J).toIdeal) := by rwa [sup_eq_right.mpr h]
  exact le_antisymm h (le_of_lieSubalgebra_le_of_geometricallyConnected_of_smooth hA hLie)

section CharZero

variable [CharZero k] {K : _root_.CommHopfAlgCat.{v} k}

/-- **Lie inclusion criterion.** Over any field of characteristic zero, a geometrically connected
closed subgroup `A` of finite type is contained in a closed subgroup `J` as soon as
`Lie(A) ⊆ Lie(J)`. The subgroup `J` may be disconnected, and the ambient group need not be of
finite type.

The order on Hopf ideals reverses inclusion of closed subgroups, so `J ≤ A` says that the closed
subgroup cut out by `A` lies in the one cut out by `J`. -/
theorem le_of_lieSubalgebra_le_of_geometricallyConnected {A J : HopfIdeal k K}
    [Algebra.FiniteType k (K ⧸ A.toIdeal)]
    (hA : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient K A))
    (hLie : A.lieSubalgebra (B := k) ≤ J.lieSubalgebra (B := k)) : J ≤ A := by
  -- `A ∩ J` is of finite type, as a closed subgroup of `A`, so it is smooth by Cartier's theorem.
  have : Algebra.FiniteType k (K ⧸ (A ⊔ J).toIdeal) :=
    have h : A.toIdeal ≤ (A ⊔ J).toIdeal := toIdeal_le_toIdeal.mpr le_sup_left
    .of_surjective (Ideal.Quotient.factorₐ k h) (Ideal.Quotient.factor_surjective h)
  have : Algebra.Smooth k (K ⧸ (A ⊔ J).toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.of k (K ⧸ (A ⊔ J).toIdeal)))
  exact le_of_lieSubalgebra_le_of_geometricallyConnected_of_smooth hA hLie

/-- Over any field of characteristic zero, a geometrically connected closed subgroup `A` of
finite type is contained in a closed subgroup `J` exactly when `Lie(A) ⊆ Lie(J)`. -/
theorem le_iff_lieSubalgebra_le_of_geometricallyConnected {A J : HopfIdeal k K}
    [Algebra.FiniteType k (K ⧸ A.toIdeal)]
    (hA : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient K A)) :
    J ≤ A ↔ A.lieSubalgebra (B := k) ≤ J.lieSubalgebra (B := k) :=
  ⟨fun h ↦ lieSubalgebra_antitone h, le_of_lieSubalgebra_le_of_geometricallyConnected hA⟩

/-- Over any field of characteristic zero, two geometrically connected closed subgroups of finite
type with the same Lie algebra are equal. -/
theorem eq_of_lieSubalgebra_eq_of_geometricallyConnected {A J : HopfIdeal k K}
    [Algebra.FiniteType k (K ⧸ A.toIdeal)] [Algebra.FiniteType k (K ⧸ J.toIdeal)]
    (hA : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient K A))
    (hJ : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient K J))
    (hLie : A.lieSubalgebra (B := k) = J.lieSubalgebra (B := k)) : A = J :=
  le_antisymm (le_of_lieSubalgebra_le_of_geometricallyConnected hJ hLie.ge)
    (le_of_lieSubalgebra_le_of_geometricallyConnected hA hLie.le)

/-- **Lie criterion for factoring through a closed subgroup.** In characteristic zero, a
homomorphism from a geometrically connected group of finite type factors through a closed subgroup
exactly when its differential takes values in the Lie algebra of the subgroup. -/
theorem exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le
    {H K : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k K]
    (hK : geometricallyConnectedCommHopfAlgProperty k K) (I : HopfIdeal k H) (f : H ⟶ K) :
    (∃ g : CommHopfAlgCat.quotient H I ⟶ K, CommHopfAlgCat.mkQuotient H I ≫ g = f) ↔
      (derivationCompLieHom (B := k) f.hom).range ≤ I.lieSubalgebra (B := k) := by
  have h : (I.map f.hom).lieSubalgebra (B := k) = ⊤ ↔
      (derivationCompLieHom (B := k) f.hom).range ≤ I.lieSubalgebra (B := k) := by
    rw [lieSubalgebra_map, LieHom.range_eq_map, LieSubalgebra.map_le_iff_le_comap, top_le_iff]
  rw [← h]
  refine ⟨?_, fun hI ↦ ⟨CommHopfAlgCat.liftQuotient I f ((map_eq_bot_iff I f.hom).mp
    (eq_bot_of_lieSubalgebra_eq_top_of_charZero hK _ hI)),
    _root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient I f _⟩⟩
  rintro ⟨g, rfl⟩
  have hI : I.map (CommHopfAlgCat.mkQuotient H I ≫ g).hom = ⊥ := by
    refine (map_eq_bot_iff I _).mpr fun x hx ↦ ?_
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  rw [hI, lieSubalgebra_bot]

end CharZero

end TauCeti.HopfIdeal
