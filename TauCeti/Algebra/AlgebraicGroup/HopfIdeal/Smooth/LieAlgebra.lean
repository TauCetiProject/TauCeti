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

Let `G` be a smooth connected affine group of finite type over an algebraically closed field,
and `H ≤ G` a smooth closed subgroup with `Lie(H) = Lie(G)`. Then `H = G`.

The subgroup `H` need not be connected, so the comparison of smooth connected closed subgroups
by their Lie algebras does not apply to it directly. Its identity component `H°` is smooth and
connected, and has the same Lie algebra as `H`: a tangent vector at the identity kills every
idempotent, in particular the one cutting out `H°`. The coordinate map `O(G) → O(H°)` is then
surjective with surjective differential, so it is injective.

Over any field of characteristic zero, Cartier's theorem supplies smoothness automatically, and
`HopfIdeal.finrank_quotientLie_lt` yields the same conclusion for any geometrically connected
finite-type affine group without requiring an algebraically closed base field.

Applied inside the coordinate ring of a geometrically connected closed subgroup `A`, this gives
the Lie inclusion criterion: in characteristic zero, `A` is contained in a closed subgroup `J`
exactly when `Lie(A) ⊆ Lie(J)`. Indeed the image of `J` in `O(A)` cuts out `A ∩ J`, whose Lie
algebra is `Lie(A) ∩ Lie(J) = Lie(A)`. Two geometrically connected closed subgroups with the same
Lie algebra are therefore equal.

## Main declarations

* `TauCeti.HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top`: the identity component
  has the same Lie algebra as the group.
* `TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top`: a smooth closed subgroup of a
  connected group with the full Lie algebra is the whole group.
* `TauCeti.HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_geometricallyConnected`: over any
  characteristic-zero field, a closed subgroup scheme of a geometrically connected finite-type
  affine group with the full Lie algebra is the whole group.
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

/-- A smooth closed subgroup of a connected finite-type affine group over an algebraically
closed field is the whole group as soon as its Lie algebra is the whole Lie algebra. The ambient
group is then automatically smooth.

The order on Hopf ideals reverses inclusion of closed subgroups, so `I = ⊥` says that the closed
subgroup cut out by `I` is everything. -/
theorem eq_bot_of_lieSubalgebra_eq_top [ConnectedSpace (PrimeSpectrum H)]
    (I : HopfIdeal k H) [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (hI : I.lieSubalgebra (B := k) = ⊤) : I = ⊥ := by
  -- The group is smooth: its Krull dimension is at most its Lie dimension, and at least the
  -- dimension of the smooth subgroup, which is the Lie dimension.
  have : Algebra.Smooth k H := by
    rw [HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim]
    refine le_antisymm ?_ HopfAlgebra.ringKrullDim_le_finrank_lie
    have hfinrank : Module.finrank k (I.lieSubalgebra (B := k)) =
        Module.finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
      rw [hI]
      exact LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq
    rw [← hfinrank, ← ringKrullDim_quotient_eq_finrank_lieSubalgebra_of_smooth I]
    exact ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective
  let Q := FiniteTypeCommHopfAlgCat.quotient H I
  let J := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := Q)
  let _ : Algebra.Smooth k Q := ‹Algebra.Smooth k (H ⧸ I.toIdeal)›
  -- The coordinate map of the inclusion of the identity component of the subgroup.
  let f : H →ₐc[k] Q ⧸ J.toIdeal :=
    (Bialgebra.Quotient.mkBialgHom J.toIdeal).comp (Bialgebra.Quotient.mkBialgHom I.toIdeal)
  have hf : Function.Surjective f :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hdf : Function.Surjective (derivationCompLieHom (B := k) f) := by
    rw [derivationCompLieHom_comp, LieHom.coe_comp]
    -- A closed subgroup with the full Lie algebra has surjective differential.
    have hsurj (K : Type u) [CommRing K] [HopfAlgebra k K] (L : HopfIdeal k K)
        (hL : L.lieSubalgebra (B := k) = ⊤) :
        Function.Surjective
          (derivationCompLieHom (B := k) (Bialgebra.Quotient.mkBialgHom L.toIdeal)) :=
      fun d ↦ ⟨(quotientLieEquiv L).symm ⟨d, hL ▸ LieSubalgebra.mem_top d⟩, by
        rw [derivationCompLieHom_apply, ← quotientLieHom_apply, ← quotientLieEquiv_apply_coe,
          LieEquiv.apply_symm_apply]⟩
    exact (hsurj H I hI).comp (hsurj Q J lieSubalgebra_identityComponentHopfIdeal_eq_top)
  have hker := ker_eq_bot_of_smooth_of_connected_of_conormalSubspace_eq_bot f hf
    ((smoothCommHopfAlgProperty_iff _).mpr inferInstance) inferInstance
    ((smoothCommHopfAlgProperty_iff _).mpr
      (FiniteTypeCommHopfAlgCat.smooth_identityComponent Q))
    (FiniteTypeCommHopfAlgCat.connectedSpace_identityComponent Q)
    (conormalSubspace_ker_eq_bot_of_derivationCompLieHom_surjective f hdf)
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [← hker, mem_ker]
  have hx0 : Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal x = 0 := by
    rw [Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  simp only [f, BialgHom.comp_apply, hx0, map_zero]

end AlgClosed

section CharZero

/-- Over any field of characteristic zero, a closed subgroup scheme of a geometrically connected
finite-type affine group with the full ambient Lie algebra is the whole group (`I = ⊥`). -/
theorem eq_bot_of_lieSubalgebra_eq_top_of_geometricallyConnected
    {k : Type u} [Field k] [CharZero k] {K : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k K]
    (hK : geometricallyConnectedCommHopfAlgProperty k K) (I : HopfIdeal k K)
    (hI : I.lieSubalgebra (B := k) = ⊤) : I = ⊥ := by
  by_contra hne
  let _ : Algebra.Smooth k K :=
    (smoothCommHopfAlgProperty_iff K).mp (smoothCommHopfAlgProperty_of_charZero k K)
  let _ : Algebra.Smooth k (K ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.of k (K ⧸ I.toIdeal)))
  have hlt := I.finrank_quotientLie_lt hK hne
  rw [(quotientLieEquiv (B := k) I).toLinearEquiv.finrank_eq, hI,
    LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq] at hlt
  exact lt_irrefl _ hlt

variable {k : Type u} [Field k] [CharZero k] {K : _root_.CommHopfAlgCat.{v} k}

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
  -- The image of `J` in `O(A)` cuts out `A ∩ J` inside `A`, and has the full Lie algebra.
  have hJ : J.map (Bialgebra.Quotient.mkBialgHom A.toIdeal) = ⊥ := by
    apply eq_bot_of_lieSubalgebra_eq_top_of_geometricallyConnected hA
    rw [eq_top_iff]
    intro d _
    rw [lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
      ← quotientLieHom_apply, ← quotientLieEquiv_apply_coe]
    exact hLie (quotientLieEquiv A d).property
  rwa [map_eq_bot_iff_le_ker _ _ (Bialgebra.Quotient.mkBialgHom_surjective A.toIdeal),
    kerOfSurjective_mkBialgHom] at hJ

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
