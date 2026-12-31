/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Connected.CardComponents
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic
import TauCeti.CategoryTheory.Limits.MorphismProperty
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
(`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section`). Over any base `S`, if
`X ⟶ S` has a section and its fibre over a point of `S` is connected, the base change of `X` along
every field-valued point of `S` with that image is connected.

Over a general base, a universally closed morphism `X ⟶ S` with a section, such that a point `s` of
`S` has a single preimage, has connected base change to every scheme `T` over `S` with a point over
`s` to which all points of `T` specialize.

Finally, it proves that geometric connectedness descends along surjective morphisms: if `f ≫ g`
is geometrically connected and `f` is surjective, then `g` is geometrically connected. In
particular a retract over `S` of a geometrically connected scheme over `S` is geometrically
connected. If `f` is moreover universally closed and geometrically connected, the converse holds.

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
* `TauCeti.geometricallyConnected_iff_forall_connectedSpace_pullback_of_isAlgClosed`: a
  morphism is geometrically connected if and only if its fibres over points valued in algebraically
  closed fields are connected.
* `TauCeti.geometricallyConnected_tensorProduct`: the tensor product of two commutative algebras
  with geometrically connected, universally open spectra is geometrically connected.
* `TauCeti.geometricallyConnected_of_section`: a connected scheme over a field with a rational
  point is geometrically connected.
* `TauCeti.geometricallyConnected_fiberToSpecResidueField_of_section`: a connected fibre of a
  morphism with a section is geometrically connected.
* `TauCeti.connectedSpace_pullback_of_section`: if `X ⟶ S` has a section and a connected fibre over
  the image of a field-valued point of `S`, the base change of `X` along that point is connected.
* `TauCeti.connectedSpace_fiber_pullback_snd_of_section`: for morphisms with a section, connected
  fibres are stable under base change.
* `TauCeti.connectedSpace_of_connectedSpace_pullback`: a scheme over `S` is connected if its
  base change along some surjective morphism to `S` is.
* `TauCeti.connectedSpace_pullback_of_isIso`: the base change of an isomorphism along a morphism
  with connected source is connected.
* `TauCeti.connectedSpace_pullback_of_isPullback`: if `X_K` is connected, so is `X'_K'` for
  `X' = X ×_k k'` and a bijection `K → K'` over `k → k'`.
* `AlgebraicGeometry.connectedSpace_of_isPullback_of_section`: connectedness of base changes of a
  universally closed morphism with a section.
* `AlgebraicGeometry.GeometricallyConnected.of_comp_surjective`: if `f ≫ g` is geometrically
  connected and `f` is surjective, then `g` is geometrically connected. In particular a retract of
  a geometrically connected scheme over `S` is geometrically connected over `S`.
* `TauCeti.geometricallyConnected_comp_iff`: if `f` is universally closed and geometrically
  connected, then `f ≫ g` is geometrically connected if and only if `g` is.
* `AlgebraicGeometry.GeometricallyConnected.connectedSpace_left`: a geometrically connected scheme
  over a base with one point is connected, as an instance for objects of `Over S`.
* `AlgebraicGeometry.GeometricallyConnected.of_isLimit_fan`: finite products of geometrically
  connected schemes over a base are geometrically connected.
* `AlgebraicGeometry.GeometricallyConnected.of_forall_isIso_appTop_pullback_snd`: a morphism
  whose base changes along points valued in algebraically closed fields are isomorphisms on global
  functions is geometrically connected.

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

/-- If `X' = X ×_k k'` and `ι : K → K'` is bijective, then `X'_K'` is connected if `X_K` is. The
main example is an extension `k'/k` of fields inside `K = K'`. -/
theorem connectedSpace_pullback_of_isPullback {k k' K K' : Type u} [CommRing k] [CommRing k']
    [Algebra k k'] [CommRing K] [Algebra k K] [CommRing K'] [Algebra k' K'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of k')} {g : X' ⟶ X} (ι : K →+* K')
    (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))
    (sq : IsPullback g p' p (Spec.algebraMap k k')) (hbij : Function.Bijective ι)
    [ConnectedSpace ↥(pullback p (Spec.algebraMap k K))] :
    ConnectedSpace ↥(pullback p' (Spec.algebraMap k' K')) :=
  have := isIso_geometricMap ι hι sq hbij
  (geometricMap sq.w ι hι).homeomorph.symm.surjective.connectedSpace (Homeomorph.continuous _)

/-- A morphism `f : X ⟶ S` is geometrically connected if and only if its geometric fibres, the base
changes `X ×_S Spec K` along points `y : Spec K ⟶ S` with `K` algebraically closed, are
connected. -/
theorem geometricallyConnected_iff_forall_connectedSpace_pullback_of_isAlgClosed {X S : Scheme.{u}}
    {f : X ⟶ S} :
    GeometricallyConnected f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S),
      ConnectedSpace (pullback f y : Scheme.{u}) := by
  refine ⟨fun _ K _ _ y ↦ GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd f y),
    fun h ↦ ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩⟩
  let i := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have := h _ (i ≫ y)
  have : ConnectedSpace (pullback (pullback.snd f y) i : Scheme.{u}) :=
    (pullbackLeftPullbackSndIso f y i).hom.homeomorph.connectedSpace_iff.mpr this
  exact connectedSpace_of_connectedSpace_pullback (pullback.snd f y) i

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

/-- **Connected fibres of a morphism with a section are geometrically connected.** If `f : X ⟶ S`
has a section, for instance the unit of a group scheme, then every connected fibre of `f` is
geometrically connected over the residue field, as the section gives it a rational point. -/
theorem geometricallyConnected_fiberToSpecResidueField_of_section {X S : Scheme.{u}} {f : X ⟶ S}
    {e : S ⟶ X} (he : e ≫ f = 𝟙 S) (s : S) [ConnectedSpace (f.fiber s)] :
    GeometricallyConnected (f.fiberToSpecResidueField s) := by
  let κ : Type u := S.residueField s
  let i : Spec (.of κ) ⟶ S := S.fromSpecResidueField s
  -- The fibre is, by definition, the base change of `X` along `i`.
  have : ConnectedSpace ↥(pullback f i) := ‹ConnectedSpace (f.fiber s)›
  exact geometricallyConnected_of_section (f := pullback.snd f i)
    (s := pullback.lift (i ≫ e) (𝟙 _) (by simp [he])) (pullback.lift_snd _ _ _)

/-- **Base change of a connected fibre along a point.** Let `f : X ⟶ S` have a section, for
instance the unit of a group scheme, and let `p : Spec K ⟶ S` be a point with values in a field. If
the fibre of `f` over the image of `p` is connected, then so is the base change of `X` along `p`. -/
theorem connectedSpace_pullback_of_section {X S : Scheme.{u}} {f : X ⟶ S} {e : S ⟶ X}
    (he : e ≫ f = 𝟙 S) {K : Type u} [Field K] (p : Spec (.of K) ⟶ S)
    [ConnectedSpace (f.fiber (p (IsLocalRing.closedPoint K)))] :
    ConnectedSpace ↥(pullback f p) := by
  have : GeometricallyConnected (pullback.snd f p) :=
    (AlgebraicGeometry.geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback
      (.of_hasPullback f p)).2 fun t ↦ Subsingleton.elim (IsLocalRing.closedPoint K) t ▸
        geometricallyConnected_fiberToSpecResidueField_of_section he _
  exact GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd f p)

/-- **Connected fibres are stable under base change** for morphisms with a section, for instance for
group schemes: if the fibre of `f : X ⟶ S` over the image of a point `t` of `T` is connected, then
so is the fibre over `t` of the base change of `f` to `T`. -/
theorem connectedSpace_fiber_pullback_snd_of_section {X S T : Scheme.{u}} {f : X ⟶ S} {e : S ⟶ X}
    (he : e ≫ f = 𝟙 S) (g : T ⟶ S) (t : T) [ConnectedSpace (f.fiber (g t))] :
    ConnectedSpace ((pullback.snd f g).fiber t) := by
  have : GeometricallyConnected ((pullback.snd f g).fiberToSpecResidueField t) :=
    (AlgebraicGeometry.fiberToSpecResidueField_iff_of_isPullback _ (.of_hasPullback f g) t).2
      (geometricallyConnected_fiberToSpecResidueField_of_section he _)
  exact GeometricallyConnected.connectedSpace_of_subsingleton
    ((pullback.snd f g).fiberToSpecResidueField t)

end RationalPoint

end TauCeti

namespace AlgebraicGeometry

/-- **Connected base change from a section.** Let `f : X ⟶ S` be universally closed
with a section `e`, and let `s : S` be a point whose only preimage is `e s`. If `g : T ⟶ S` sends
`t₀` to `s` and every point of `T` specializes to `t₀`, then the base change of `X` to `T` is
connected. -/
theorem connectedSpace_of_isPullback_of_section {X S T P : Scheme.{u}} {f : X ⟶ S}
    [UniversallyClosed f] {e : S ⟶ X} (he : e ≫ f = 𝟙 S) {s : S}
    (hs : ∀ x, f x = s → x = e s) {g : T ⟶ S} {t₀ : T} (ht₀ : g t₀ = s) (ht : ∀ t, t ⤳ t₀)
    {p : P ⟶ X} {q : P ⟶ T} (h : IsPullback p q f g) : ConnectedSpace P := by
  -- The fibre of `q` over `t₀` is the single point `e' t₀`, for the induced section `e'` of `q`.
  let e' : T ⟶ P := h.lift (g ≫ e) (𝟙 T) (by simp [he])
  have he' (y : P) (hy : q y = t₀) : y = e' t₀ := by
    have hpy : p y = e s := hs _ (by
      rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply, hy, ht₀])
    obtain ⟨t, rfl⟩ := (Scheme.Pullback.range_section_of_isPullback h he (s' := e')
      (h.lift_snd _ _ _) (h.lift_fst _ _ _)).ge ⟨s, hpy.symm⟩
    rw [← hy, ← Scheme.Hom.comp_apply e' q, h.lift_snd]
    simp
  have : UniversallyClosed q := MorphismProperty.of_isPullback h ‹_›
  -- Every point of `P` specializes to that point, as `q` is closed.
  have key (y : P) : y ⤳ e' t₀ := by
    obtain ⟨z, hz, hzt⟩ := q.isClosedMap.specializingMap (ht (q y))
    exact he' z hzt ▸ hz
  refine { isPreconnected_univ := isPreconnected_of_forall (e' t₀) fun y _ ↦ ?_
           toNonempty := ⟨e' t₀⟩ }
  exact ⟨closure {y}, Set.subset_univ _, specializes_iff_mem_closure.mp (key y),
    subset_closure (Set.mem_singleton y), isPreconnected_singleton.closure⟩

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

/-- If `f` is universally closed and geometrically connected, then `f ≫ g` is geometrically
connected if and only if `g` is. For universally open morphisms, the implication from right to left
is Mathlib's `GeometricallyConnected.comp`. -/
theorem _root_.TauCeti.geometricallyConnected_comp_iff {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [UniversallyClosed f] [GeometricallyConnected f] :
    GeometricallyConnected (f ≫ g) ↔ GeometricallyConnected g := by
  refine ⟨fun _ ↦ .of_comp_surjective f g, fun _ ↦
    ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩⟩
  have : ConnectedSpace (pullback g y : Scheme.{u}) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd g y)
  -- The fibre of `f ≫ g` maps to that of `g` by a closed surjection `q` with connected fibres.
  let q := pullback.snd f (pullback.fst g y)
  have hq := (q.isClosedMap.isQuotientMap q.continuous q.surjective).isCoinducing
  rw [← (pullbackRightPullbackFstIso g y f).hom.homeomorph.connectedSpace_iff,
    connectedSpace_iff_univ]
  exact hq.isConnected_preimage_of_isClosed q.isConnected_preimage_singleton isClosed_univ
    isConnected_univ

/-- A geometrically connected scheme over a base with one point, for instance over a field, is
connected. For schemes given as objects over the base this is an instance, since the base and the
structure morphism can be read off from the object. -/
instance GeometricallyConnected.connectedSpace_left {S : Scheme.{u}} [Subsingleton S] [Nonempty S]
    (X : Over S) [GeometricallyConnected X.hom] : ConnectedSpace X.left :=
  GeometricallyConnected.connectedSpace_of_subsingleton X.hom

/-- The case of `GeometricallyConnected.of_isLimit_fan` in which the schemes are universally open
over the base. -/
private theorem GeometricallyConnected.of_isLimit_fan_of_universallyOpen {S : Scheme.{u}}
    {ι : Type*} [Finite ι] {X : ι → Over S} {c : Fan X} (hc : IsLimit c)
    [∀ i, UniversallyOpen (X i).hom] [∀ i, GeometricallyConnected (X i).hom] :
    GeometricallyConnected c.pt.hom := by
  -- Geometric connectedness is stable under composition for universally open morphisms.
  let P : MorphismProperty Scheme.{u} := @UniversallyOpen ⊓ @GeometricallyConnected
  have : P.IsStableUnderBaseChange := .inf
  have : P.ContainsIdentities := ⟨fun Y ↦ ⟨inferInstance,
    ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun _ _ y ↦
      TauCeti.connectedSpace_pullback_of_isIso (𝟙 Y) y⟩⟩⟩
  have := Over.ConstructProducts.over_finiteProducts_of_finiteWidePullbacks (B := S)
  exact (P.pt_hom_mem_of_isLimit_fan (fun f g ⟨_, _⟩ ⟨_, _⟩ ↦ ⟨inferInstance, .comp f g⟩) hc
    fun i ↦ ⟨inferInstance, inferInstance⟩).2

/-- **Finite products of geometrically connected schemes.** The product over `S` of finitely many
schemes `X i` geometrically connected over `S` is geometrically connected over `S`. -/
theorem GeometricallyConnected.of_isLimit_fan {S : Scheme.{u}} {ι : Type*} [Finite ι]
    {X : ι → Over S} {c : Fan X} (hc : IsLimit c) [∀ i, GeometricallyConnected (X i).hom] :
    GeometricallyConnected c.pt.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  -- The base change to `Spec K` is the product of the base changes of the `X i`, and these are
  -- universally open over `Spec K`, as is every scheme over a field.
  have (i : ι) : GeometricallyConnected ((Over.pullback y).obj (X i)).hom := by
    simpa using (inferInstance : GeometricallyConnected (pullback.snd (X i).hom y))
  have : GeometricallyConnected ((Over.pullback y).obj c.pt).hom :=
    of_isLimit_fan_of_universallyOpen (isLimitFanMkObjOfIsLimit (Over.pullback y) _ c.proj hc)
  exact connectedSpace_left ((Over.pullback y).obj c.pt)

/-- A morphism `f : X ⟶ S` is geometrically connected if, for every algebraically closed field `K`
and every point `y : Spec K ⟶ S`, the base change `X ×_S Spec K ⟶ Spec K` is an isomorphism on
global functions: then the global functions of `X ×_S Spec K` are `K`, a local ring, so it is
connected. -/
theorem GeometricallyConnected.of_forall_isIso_appTop_pullback_snd {X S : Scheme.{u}}
    {f : X ⟶ S}
    (H : ∀ (K : Type u) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S),
      IsIso (pullback.snd f y).appTop) :
    GeometricallyConnected f := by
  refine TauCeti.geometricallyConnected_iff_forall_connectedSpace_pullback_of_isAlgClosed.mpr
    fun K _ _ y ↦ ?_
  have := H K y
  let e : CommRingCat.of K ≅ Γ(pullback f y, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm ≪≫ asIso (pullback.snd f y).appTop
  have : IsLocalRing Γ(pullback f y, ⊤) := e.commRingCatIsoToRingEquiv.isLocalRing
  exact Scheme.connectedSpace_of_isLocalRing_Γ _

end AlgebraicGeometry
