/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Geometrically.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Connected.CardComponents
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Geometric connectedness: affine products, rational points and surjective descent

This file proves that the spectrum of a tensor product of commutative algebras is geometrically
connected when the spectra of both factors are geometrically connected and universally open over
the base, as they always are over a field. The tensor product spectrum is identified with the
fibre product of the two spectra over the base.

It also proves that a connected scheme `X` over a field `k` with a `k`-rational point, that is, a
section of its structure morphism, is geometrically connected. The rational point is needed: for a
separable quadratic extension `L` of `k`, the connected scheme `Spec L` becomes two points over
`L`. Smooth connected schemes with a rational point are therefore geometrically integral
(`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section`).

Finally, it proves that geometric connectedness descends along surjective morphisms: if `f ≫ g`
is geometrically connected and `f` is surjective, then `g` is geometrically connected. In
particular a retract over `S` of a geometrically connected scheme over `S` is geometrically
connected.

## Implementation notes

The proof first base changes to the algebraic closure `Ω` of `k`. The projection `X_Ω ⟶ X` is
open and, being integral, closed, and its fibre over the rational point is a single point, so
`X_Ω` has a single connected component by Mathlib's
`IsOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton`. A field `K` over `k` embeds
together with `Ω` into a common field `M`. Since `Ω` is algebraically closed, `Spec M ⟶ Spec Ω` is
geometrically connected, so `X_M` is connected, and it surjects onto `X_K`.

## Main declarations

* `TauCeti.geometricallyConnected_respectsIso`: geometric connectedness of morphisms of schemes
  respects isomorphisms.
* `TauCeti.geometricallyConnected_tensorProduct`: the tensor product of two commutative algebras
  with geometrically connected, universally open spectra is geometrically connected.
* `TauCeti.geometricallyConnected_of_section`: a connected scheme over a field with a rational
  point is geometrically connected.
* `TauCeti.connectedSpace_of_connectedSpace_pullback`: a scheme over `S` is connected if its
  base change along some surjective morphism to `S` is.
* `TauCeti.connectedSpace_pullback_of_isIso`: the base change of an isomorphism along a morphism
  with connected source is connected.
* `TauCeti.connectedSpace_pullback_of_isPullback`: if `X_K` is connected, so is `X'_K'` for
  `X' = X ×_k k'` and a bijection `K → K'` over `k → k'`.
* `AlgebraicGeometry.GeometricallyConnected.of_comp_surjective`: if `f ≫ g` is geometrically
  connected and `f` is surjective, then `g` is geometrically connected. In particular a retract of
  a geometrically connected scheme over `S` is geometrically connected over `S`.
* `AlgebraicGeometry.GeometricallyConnected.of_forall_isIso_appTop_pullback_snd`: a morphism
  whose base changes along field-valued points are isomorphisms on global functions is
  geometrically connected.

## References

* [The Stacks Project, Lemma 33.7.14 (04KV)](https://stacks.math.columbia.edu/tag/04KV), the case
  of a rational point.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace TauCeti

/-- Geometric connectedness of morphisms of schemes respects isomorphisms, being stable under
base change. -/
instance geometricallyConnected_respectsIso :
    MorphismProperty.RespectsIso @GeometricallyConnected :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- If the base change `X ×_S S'` of `X ⟶ S` along a surjective morphism `S' ⟶ S` is connected, so
is `X`, as the projection `X ×_S S' ⟶ X` is surjective. -/
theorem connectedSpace_of_connectedSpace_pullback {X S S' : Scheme.{u}} (p : X ⟶ S) (g : S' ⟶ S)
    [Surjective g] [ConnectedSpace ↥(pullback p g)] : ConnectedSpace X :=
  (pullback.fst p g).surjective.connectedSpace (Scheme.Hom.continuous _)

/-- The base change `X ×_S Y` of an isomorphism `X ⟶ S` along `Y ⟶ S` is connected if `Y` is, as the
projection `X ×_S Y ⟶ Y` is an isomorphism. -/
instance connectedSpace_pullback_of_isIso {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [IsIso f]
    [ConnectedSpace Y] : ConnectedSpace ↥(pullback f g) :=
  (pullback.snd f g).homeomorph.symm.surjective.connectedSpace (Homeomorph.continuous _)

/-- If `X' = X ×_k k'` and `ι : K → K'` is bijective, then `X'_K'` is connected if `X_K` is. -/
theorem connectedSpace_pullback_of_isPullback {k k' K K' : Type u} [Field k] [Field k']
    [Algebra k k'] [Field K] [Algebra k K] [Field K'] [Algebra k' K'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of k')} {g : X' ⟶ X} (ι : K →+* K')
    (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))
    (sq : IsPullback g p' p (Spec.algebraMap k k')) (hbij : Function.Bijective ι)
    [ConnectedSpace ↥(pullback p (Spec.algebraMap k K))] :
    ConnectedSpace ↥(pullback p' (Spec.algebraMap k' K')) :=
  have := isIso_geometricMap ι hι sq hbij
  (geometricMap sq.w ι hι).homeomorph.symm.surjective.connectedSpace (Homeomorph.continuous _)

section TensorProduct

variable {k : Type u} [CommRing k]

/-- The spectrum of a tensor product of commutative `k`-algebras is geometrically connected over
`k` when the spectra of both factors are geometrically connected and universally open over `k`.
Universal openness is automatic when `k` is a field. -/
theorem geometricallyConnected_tensorProduct
    (S T : Type u) [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    [UniversallyOpen (Spec.map (CommRingCat.ofHom (algebraMap k S)))]
    [UniversallyOpen (Spec.map (CommRingCat.ofHom (algebraMap k T)))]
    (hS : GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k S))))
    (hT : GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap k T)))) :
    GeometricallyConnected
      (Spec.map (CommRingCat.ofHom (algebraMap k (S ⊗[k] T)))) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
    (pullbackSpecIso k S T).hom, pullbackSpecIso_hom_base]
  exact .comp _ _

end TensorProduct

section RationalPoint

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [ConnectedSpace X]
  {s : Spec (.of k) ⟶ X}

/-- A connected scheme over a field `k` with a rational point stays connected after base change
to an algebraic field extension of `k`. -/
private theorem connectedSpace_pullback_of_isIntegralHom (hs : s ≫ f = 𝟙 _) {L : Type u}
    [Field L] (g : Spec (.of L) ⟶ Spec (.of k)) [IsIntegralHom g] :
    ConnectedSpace (pullback f g : Scheme.{u}) := by
  let p := pullback.fst f g
  have : Nonempty (pullback f g : Scheme.{u}) := p.surjective.nonempty
  -- The fibre of `p` over the rational point is the base change of `s`, a single point.
  have hfib : (p ⁻¹' {s default}).Subsingleton := by
    let e : pullback p s ≅ Spec (.of L) := pullbackSymmetry p s ≪≫
      pullbackRightPullbackFstIso f g s ≪≫ pullback.congrHom hs rfl ≪≫
      asIso (pullback.snd (𝟙 _) g)
    have : Subsingleton (pullback p s : Scheme.{u}) := e.hom.homeomorph.injective.subsingleton
    rw [← Set.range_unique, ← Scheme.Pullback.range_fst]
    exact Set.subsingleton_range _
  have : Subsingleton (_root_.ConnectedComponents (pullback f g : Scheme.{u})) :=
    (ENat.card_le_one_iff_subsingleton _).mp
      ((p.isOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton p.isClosedMap
        (s default)).trans (Set.encard_le_one_iff_subsingleton.mpr hfib))
  have : PreconnectedSpace (pullback f g : Scheme.{u}) :=
    preconnectedSpace_iff_subsingleton_connectedComponents.mpr this
  exact ⟨inferInstance⟩

/-- **A connected scheme with a rational point is geometrically connected.** If `X` is a
connected scheme over a field `k` and the structure morphism `f : X ⟶ Spec k` has a section `s`,
then `X ×_k Spec K` is connected for every field `K` over `k`. -/
theorem geometricallyConnected_of_section (hs : s ≫ f = 𝟙 _) : GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  let ι : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : IsIntegralHom ι :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have := connectedSpace_pullback_of_isIntegralHom hs ι
  -- A field `M` over both `K` and the algebraic closure: a residue field of their product.
  obtain ⟨z⟩ : Nonempty (pullback x ι : Scheme.{u}) := (pullback.fst x ι).surjective.nonempty
  let M : Type u := (pullback x ι).residueField z
  let m : Spec (.of M) ⟶ pullback x ι := (pullback x ι).fromSpecResidueField z
  let a := m ≫ pullback.fst x ι
  let b := m ≫ pullback.snd x ι
  have hab : b ≫ ι = a ≫ x := by simp [a, b, pullback.condition]
  -- `Spec M ⟶ Spec Ω` is geometrically connected, so `X_M = X_Ω ×_Ω Spec M` is connected.
  have : ConnectedSpace (pullback f (a ≫ x) : Scheme.{u}) :=
    (pullbackLeftPullbackSndIso f ι b ≪≫ pullback.congrHom rfl hab).hom.homeomorph
      |>.connectedSpace_iff.mp inferInstance
  have : ConnectedSpace (pullback (pullback.snd f x) a : Scheme.{u}) :=
    (pullbackLeftPullbackSndIso f x a).inv.homeomorph.connectedSpace_iff.mp inferInstance
  -- `X_M ⟶ X_K` is surjective.
  exact connectedSpace_of_connectedSpace_pullback (pullback.snd f x) a

end RationalPoint

end TauCeti

namespace AlgebraicGeometry

/-- **Geometric connectedness descends along surjections.** If `f ≫ g` is geometrically connected
and `f` is surjective, then `g` is geometrically connected: every geometric fibre of `g` is the
image of the corresponding connected fibre of `f ≫ g` under the base change of `f`, which is
again surjective. -/
theorem GeometricallyConnected.of_comp_surjective {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [GeometricallyConnected (f ≫ g)] [Surjective f] : GeometricallyConnected g := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  have : ConnectedSpace (pullback (f ≫ g) y : Scheme.{u}) :=
    pullback_of_geometrically GeometricallyConnected.geometrically_connectedSpace _ _
  have : ConnectedSpace (pullback f (pullback.fst g y) : Scheme.{u}) :=
    (pullbackRightPullbackFstIso g y f).hom.homeomorph.connectedSpace_iff.mpr inferInstance
  exact (pullback.snd f (pullback.fst g y)).surjective.connectedSpace
    (pullback.snd f (pullback.fst g y)).continuous

/-- A morphism `f : X ⟶ S` is geometrically connected if, for every field-valued point
`y : Spec K ⟶ S`, the base change `X ×_S Spec K ⟶ Spec K` is an isomorphism on global functions:
then the global functions of `X ×_S Spec K` are `K`, a local ring, so it is connected. -/
theorem GeometricallyConnected.of_forall_isIso_appTop_pullback_snd {X S : Scheme.{u}}
    {f : X ⟶ S}
    (H : ∀ (K : Type u) [Field K] (y : Spec (.of K) ⟶ S), IsIso (pullback.snd f y).appTop) :
    GeometricallyConnected f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  have := H K y
  let e : CommRingCat.of K ≅ Γ(pullback f y, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm ≪≫ asIso (pullback.snd f y).appTop
  have : IsLocalRing Γ(pullback f y, ⊤) := e.commRingCatIsoToRingEquiv.isLocalRing
  exact Scheme.connectedSpace_of_isLocalRing_Γ _

end AlgebraicGeometry
