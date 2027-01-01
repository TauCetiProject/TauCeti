/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.FiniteEtale.Exactness
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.AlgebraicGeometry.FiniteEtale.Clopen
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.AlgebraicGeometry.Geometrically.SepClosed
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Functor.FullOfGraph
import TauCeti.Topology.Connected.Clopen

/-!
# Base change of finite étale schemes along geometrically connected morphisms

Let `f : T ⟶ S` be a universally open geometrically connected morphism, for instance the
projection `X ×_k L ⟶ X` for a scheme `X` over a separably closed field `k` and a field extension
`L / k`. We show that base change of finite étale schemes along `f` is fully faithful, with no
hypothesis on `S`.

An open surjective map `g : Y' ⟶ Y` with connected fibres is a quotient map, and every clopen
subset of `Y'` is a union of fibres, so `U ↦ g ⁻¹' U` is a bijection from the clopen subsets of
`Y` onto those of `Y'`
(`Topology.IsCoinducing.exists_isClopen_preimage_eq_of_isPreconnected`). Applied to the
projection `Y ×_S T ⟶ Y`, this says that every subobject of a base change `Y ×_S T` is the base
change of a subobject of `Y`
(`TauCeti.FiniteEtaleScheme.exists_mono_pullback_iso_of_geometricallyConnected`). A morphism of
finite étale schemes is an open and closed subscheme of the fibre product, namely its graph, so it
descends too.

## Main results

* `TauCeti.FiniteEtaleScheme.exists_mono_pullback_iso_of_geometricallyConnected`: subobjects of
  base changes descend.
* `TauCeti.FiniteEtaleScheme.full_pullback_of_geometricallyConnected`: base change along `f` is
  full. It is faithful because `f` is surjective (`TauCeti.FiniteEtaleScheme.faithful_pullback`).
* `TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackOfGeometricallyConnected`: the resulting
  bijection on morphisms.
* `TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackOfIsSepClosed`: the case of the projection
  `X ×_k T ⟶ X` for a connected scheme `T` over a separably closed field `k`.
* `TauCeti.FiniteEtaleScheme.connectedSpace_of_essSurj_pullback`: if base change along
  `X ×_k T ⟶ X` is essentially surjective and `X ×_k T` is nonempty, then `T` is connected.
* `TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isSepClosed_of_essSurj`: for a connected
  scheme `T` over a separably closed field `k`, base change along `X ×_k T ⟶ X` is an equivalence as
  soon as it is essentially surjective.

## References

* A. Grothendieck, *SGA 1*, Exposé X, Corollary 1.8.
* [The Stacks Project, Lemma 33.7.6](https://stacks.math.columbia.edu/tag/0363).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}}

/-- **Subobjects of base changes descend.** Let `f : T ⟶ S` be universally open and geometrically
connected and `Y` finite étale over `S`. Every monomorphism `j : W ⟶ Y ×_S T` of finite étale
`T`-schemes is, up to isomorphism, the base change of a monomorphism `i : V ⟶ Y` of finite étale
`S`-schemes. -/
theorem exists_mono_pullback_iso_of_geometricallyConnected (f : T ⟶ S) [GeometricallyConnected f]
    [UniversallyOpen f] (Y : FiniteEtaleScheme S) {W : FiniteEtaleScheme T}
    (j : W ⟶ (pullback f).obj Y) [Mono j] :
    ∃ (V : FiniteEtaleScheme S) (i : V ⟶ Y) (e : (pullback f).obj V ≅ W),
      Mono i ∧ e.hom ≫ j = (pullback f).map i := by
  let g := pullbackFst f Y
  have : GeometricallyConnected g :=
    MorphismProperty.of_isPullback (isPullback_pullbackFst f Y).flip inferInstance
  have : UniversallyOpen g :=
    MorphismProperty.of_isPullback (isPullback_pullbackFst f Y).flip inferInstance
  have hg : Topology.IsQuotientMap g := g.isOpenMap.isQuotientMap g.continuous g.surjective
  have hj : IsClopen (Set.range j.hom.left) :=
    ⟨j.hom.left.isClosedMap.isClosed_range, j.hom.left.isOpenEmbedding.isOpen_range⟩
  obtain ⟨U, hU, hUj⟩ := hg.isCoinducing.exists_isClopen_preimage_eq_of_isPreconnected
    (fun y ↦ (g.isConnected_preimage_singleton y).isPreconnected) hj
  exact exists_mono_pullback_iso_of_isClopen f Y j hU hUj

/-- **Base change along a geometrically connected morphism is full.** If `f : T ⟶ S` is
universally open and geometrically connected, every morphism `Y ×_S T ⟶ Y' ×_S T` over `T` between
base changes of finite étale `S`-schemes is the base change of a morphism `Y ⟶ Y'` over `S`. -/
instance full_pullback_of_geometricallyConnected (f : T ⟶ S) [GeometricallyConnected f]
    [UniversallyOpen f] : (pullback f).Full :=
  -- `pullback f` reflects isomorphisms: it is faithful, and finite étale schemes over `S` form a
  -- balanced category.
  Functor.full_of_exists_iso_of_isSplitMono _ fun Y _ j _ ↦
    have ⟨V, i, e, _, he⟩ := exists_mono_pullback_iso_of_geometricallyConnected f Y j
    ⟨V, i, e, he⟩

/-- **Base change along a geometrically connected morphism is fully faithful.** If `f : T ⟶ S` is
universally open and geometrically connected, base change along `f` is a bijection from the
morphisms `Y ⟶ Y'` of finite étale `S`-schemes to the morphisms `Y ×_S T ⟶ Y' ×_S T` over `T`. -/
noncomputable def fullyFaithfulPullbackOfGeometricallyConnected (f : T ⟶ S)
    [GeometricallyConnected f] [UniversallyOpen f] : (pullback f).FullyFaithful :=
  .ofFullyFaithful _

/-- **Extension of a separably closed base field is fully faithful on finite étale covers.** Let
`X'` be the product of a scheme `X` over a separably closed field `k` with a connected `k`-scheme,
for instance the base change of `X` to a field extension of `k`. Then base change along `X' ⟶ X` is
a bijection from the morphisms between two finite étale `X`-schemes to the morphisms between their
base changes to `X'`. -/
noncomputable def fullyFaithfulPullbackOfIsSepClosed {k : Type u} [Field k] [IsSepClosed k]
    {T X X' : Scheme.{u}} {t : T ⟶ Spec (.of k)} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ T} {g : X' ⟶ X}
    [ConnectedSpace T] (H : IsPullback g p' p t) : (pullback g).FullyFaithful :=
  have : GeometricallyConnected g :=
    MorphismProperty.of_isPullback H.flip (geometricallyConnected_of_isSepClosed t)
  have : UniversallyOpen g := MorphismProperty.of_isPullback H.flip inferInstance
  fullyFaithfulPullbackOfGeometricallyConnected g

/-- **Connectedness from descent of finite étale covers.** Let `X'` be a nonempty product of two
schemes `X` and `T` over a field. If every finite étale `X'`-scheme is the base change of a finite
étale `X`-scheme, then `T` is connected. -/
theorem connectedSpace_of_essSurj_pullback {k : Type u} [Field k] {T X X' : Scheme.{u}}
    {t : T ⟶ Spec (.of k)} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ T} {g : X' ⟶ X}
    (H : IsPullback g p' p t) [(pullback g).EssSurj] [Nonempty X'] : ConnectedSpace T := by
  obtain ⟨x⟩ := ‹Nonempty X'›
  have : Nonempty T := ⟨p' x⟩
  suffices h : PreconnectedSpace T from { h with toNonempty := inferInstance }
  refine preconnectedSpace_iff_clopen.mpr fun D hD ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_
  -- The inverse image of an open and closed subset `D` of `T` is a finite étale `X'`-scheme. As it
  -- is a base change along `g`, it is the inverse image of a subset `C` of `X`.
  obtain ⟨C, hC⟩ : ∃ C : Set X, p' ⁻¹' D = g ⁻¹' C := by
    let U : X'.Opens := ⟨p' ⁻¹' D, hD.isOpen.preimage p'.continuous⟩
    have : IsClosedImmersion U.ι :=
      U.isClosedImmersion_ι_iff.mpr (hD.isClosed.preimage p'.continuous)
    let Y := (pullback g).objPreimage (ofHom U.ι)
    let e : (pullback g).obj Y ≅ ofHom U.ι := (pullback g).objObjPreimageIso _
    refine ⟨Set.range Y.obj.hom, ?_⟩
    rw [← Scheme.Pullback.range_snd_of_isPullback (isPullback_pullbackFst g Y),
      range_hom_eq_of_iso e, ofHom_obj]
    -- The structure morphism of `Over.mk U.ι` is `U.ι` by definition.
    exact (Scheme.Opens.range_ι U).symm
  -- Over the point `g x` of `X` there is a point of `X'` over every point of `T`.
  have key (τ : T) : ∃ z : X', g z = g x ∧ p' z = τ :=
    Scheme.exists_preimage_of_isPullback H (g x) τ (Subsingleton.elim _ _)
  obtain ⟨τ, hτ⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨z, hz, rfl⟩ := key τ
  have hx : g x ∈ C := hz ▸ hC.le hτ
  refine Set.eq_univ_of_forall fun τ' ↦ ?_
  obtain ⟨z', hz', rfl⟩ := key τ'
  exact hC.ge (Set.mem_preimage.mpr (hz'.symm ▸ hx))

/-- **Base change is an equivalence once finite étale covers descend.** Let `X'` be the product of a
scheme `X` over a separably closed field `k` with a connected `k`-scheme, for instance the base
change of `X` to a field extension of `k`. If every finite étale `X'`-scheme is the base change of a
finite étale `X`-scheme, then base change along `X' ⟶ X` is an equivalence on finite étale schemes.
If `X'` is nonempty, the second factor is automatically connected
(`connectedSpace_of_essSurj_pullback`). -/
theorem isEquivalence_pullback_of_isSepClosed_of_essSurj {k : Type u} [Field k] [IsSepClosed k]
    {T X X' : Scheme.{u}} {t : T ⟶ Spec (.of k)} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ T} {g : X' ⟶ X}
    [ConnectedSpace T] (H : IsPullback g p' p t) [(pullback g).EssSurj] :
    (pullback g).IsEquivalence :=
  have := (fullyFaithfulPullbackOfIsSepClosed H).faithful
  have := (fullyFaithfulPullbackOfIsSepClosed H).full
  { }

end TauCeti.FiniteEtaleScheme
