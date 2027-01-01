/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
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
* `TauCeti.FiniteTypeCommHopfAlgCat.identityComponentLieEquiv`: the isomorphism from the Lie algebra
  of the identity component to that of the group, the differential of the inclusion.
* `CommHopfAlgCat.Hom.range_derivationCompLieHom_comp_mkQuotient_identityComponent`: a
  homomorphism and its restriction to the identity component have the same image on Lie algebras.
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
  {B : Type*} [CommRing B] [Algebra k B]

/-- The identity component of a finite-type affine group over a field has the same Lie algebra as
the group, with values in any algebra `B`. -/
theorem lieSubalgebra_identityComponentHopfIdeal_eq_top :
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).lieSubalgebra (B := B) = ⊤ := by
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

variable (H B) in
/-- **The Lie algebra of the identity component is that of the group**: the differential of the
inclusion of the identity component is an isomorphism, on tangent vectors with values in any algebra
`B`. -/
noncomputable def _root_.TauCeti.FiniteTypeCommHopfAlgCat.identityComponentLieEquiv :
    Derivation k (FiniteTypeCommHopfAlgCat.identityComponent H) (Bialgebra.CounitAlgebra k
      (FiniteTypeCommHopfAlgCat.identityComponent H) B) ≃ₗ⁅B⁆
        Derivation k H (Bialgebra.CounitAlgebra k H B) :=
  LieEquiv.ofBijective (derivationCompLieHom (B := B)
      (CommHopfAlgCat.mkQuotient H.obj HopfAlgebra.identityComponentHopfIdeal).hom) <| by
    rw [derivationCompLieHom_mkQuotient]
    refine ⟨quotientLieHom_injective _, LieHom.range_eq_top _ |>.mp ?_⟩
    rw [← lieSubalgebra_eq_range]
    exact lieSubalgebra_identityComponentHopfIdeal_eq_top

@[simp]
theorem _root_.TauCeti.FiniteTypeCommHopfAlgCat.identityComponentLieEquiv_apply
    (d : Derivation k (FiniteTypeCommHopfAlgCat.identityComponent H) (Bialgebra.CounitAlgebra k
      (FiniteTypeCommHopfAlgCat.identityComponent H) B)) :
    H.identityComponentLieEquiv B d = derivationComp (B := B) (Bialgebra.Quotient.mkBialgHom
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal) d := by
  rw [← CommHopfAlgCat.hom_mkQuotient]
  exact derivationCompLieHom_apply _ _

/-- The inclusion of the identity component sends the tangent vector attached to `d` back to
`d`. -/
@[simp]
theorem _root_.TauCeti.FiniteTypeCommHopfAlgCat.derivationComp_identityComponentLieEquiv_symm
    (d : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    derivationComp (B := B) (Bialgebra.Quotient.mkBialgHom
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal)
        ((H.identityComponentLieEquiv B).symm d) = d := by
  rw [← FiniteTypeCommHopfAlgCat.identityComponentLieEquiv_apply, LieEquiv.apply_symm_apply]

/-- A tangent vector `d` of the identity component is the one attached to its image in the Lie
algebra of the group. -/
@[simp]
theorem _root_.TauCeti.FiniteTypeCommHopfAlgCat.identityComponentLieEquiv_symm_derivationComp
    (d : Derivation k (FiniteTypeCommHopfAlgCat.identityComponent H) (Bialgebra.CounitAlgebra k
      (FiniteTypeCommHopfAlgCat.identityComponent H) B)) :
    (H.identityComponentLieEquiv B).symm (derivationComp (B := B) (Bialgebra.Quotient.mkBialgHom
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal) d) = d := by
  rw [← FiniteTypeCommHopfAlgCat.identityComponentLieEquiv_apply, LieEquiv.symm_apply_apply]

variable (B) in
/-- A homomorphism from an affine group of finite type over a field and its restriction to the
identity component have the same image on Lie algebras, with values in any algebra `B`. -/
theorem _root_.CommHopfAlgCat.Hom.range_derivationCompLieHom_comp_mkQuotient_identityComponent
    {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj) :
    (derivationCompLieHom (B := B) (f ≫ CommHopfAlgCat.mkQuotient H.obj
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H))).hom).range =
      (derivationCompLieHom (B := B) f.hom).range := by
  have h := lieSubalgebra_identityComponentHopfIdeal_eq_top (H := H) (B := B)
  rw [lieSubalgebra_eq_range, ← derivationCompLieHom_mkQuotient, LieHom.range_eq_top] at h
  refine SetLike.coe_injective ?_
  rw [_root_.CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, LieHom.coe_range, LieHom.coe_range,
    LieHom.coe_comp, h.range_comp]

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

end CharZero

end TauCeti.HopfIdeal
