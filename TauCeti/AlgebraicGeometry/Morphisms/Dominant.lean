/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
import TauCeti.Topology.Sober

/-!
# Dominant morphisms and rational functions

A morphism `f : X ⟶ Y` of schemes is dominant (`AlgebraicGeometry.IsDominant`) when its image is
dense. Between irreducible schemes this says exactly that `f` sends the generic point of `X` to the
generic point of `Y`. The map of stalks at the generic point is then a homomorphism
`f^* : K(Y) ⟶ K(X)` of generic stalks, the pullback of rational functions along `f`. (The generic
stalk `K(X)` of an irreducible scheme is a local ring; it is the function field, a field, when `X`
is integral.) It is the homomorphism through which `f` acts on the generic point: the canonical
morphism `Spec K(X) ⟶ X` followed by `f` is `Spec f^*` followed by the canonical morphism
`Spec K(Y) ⟶ Y`, and `f^*` is the only homomorphism with this property.

This is how a dominant morphism of integral curves is compared with a homomorphism of function
fields given by other means, for instance by explicit formulae: it suffices to compute the image of
the generic point. Into a separated target nothing more is needed: the generic point is dense in a
reduced irreducible scheme, so a morphism into a separated scheme is determined by what it does to
the generic point, and a dominant one by its pullback of rational functions.

The generic stalk morphism used below is defined in
`TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.functionFieldMap`: the pullback `K(Y) ⟶ K(X)` of rational
  functions along a dominant morphism `f : X ⟶ Y` of irreducible schemes.
* `AlgebraicGeometry.Scheme.Hom.functionFieldEquiv`: the ring isomorphism `K(Y) ≃+* K(X)` when
  that pullback is an isomorphism.

* `AlgebraicGeometry.Scheme.Hom.fromBaseFunctionField`: a dominant morphism inducing an
  isomorphism on generic stalks gives a map from the spectrum of the base's generic stalk.

## Main results

* `AlgebraicGeometry.IsDominant.of_isPullback_of_isOpenMap` and
  `AlgebraicGeometry.IsDominant.pullback_fst_of_isOpenMap`: base change of a dominant morphism
  along a morphism with open underlying map (for instance an étale morphism) is dominant, without
  reducedness or irreducibility assumptions.
* `AlgebraicGeometry.Scheme.Hom.exists_specializes_of_mem_closure_range`: every point in the closure
  of the image of a quasi-compact morphism is a specialization of a point of the image. If the
  morphism is dominant, this is every point of the target
  (`AlgebraicGeometry.Scheme.Hom.exists_specializes_of_isDominant`).
* `AlgebraicGeometry.Scheme.Hom.preimage_closure_range_of_generalizingMap`: inverse image along a
  generalizing morphism commutes with the closure of the image of a quasi-compact morphism.
* `AlgebraicGeometry.Scheme.Hom.dense_preimage_range_of_generalizingMap` and
  `AlgebraicGeometry.IsDominant.of_isPullback_of_generalizingMap`: the inverse image along a
  generalizing morphism of the image of a quasi-compact dominant morphism is dense, so the base
  change of a quasi-compact dominant morphism along a generalizing morphism is dominant.
* `AlgebraicGeometry.Scheme.Hom.dense_preimage_of_generalizingMap`: the inverse image along a
  generalizing morphism of a dense open with quasi-compact inclusion is dense.
* `AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenMap`: a morphism with open underlying map
  (for instance an open immersion) from a nonempty scheme into a preirreducible scheme is dominant.
* `AlgebraicGeometry.isDominant_morphismRestrict_iff`: a morphism is dominant exactly when its
  restriction over a dense open of the target is.
* `AlgebraicGeometry.Scheme.Hom.ker_app_le_nilradical_of_isDominant`: on a quasi-compact open,
  a section killed by a dominant morphism is nilpotent.
* `AlgebraicGeometry.Scheme.Hom.app_injective_of_isDominant`: pullback of functions along a
  dominant morphism to a reduced scheme is injective, over every open of the target.
* `AlgebraicGeometry.Scheme.Hom.stalkMap_injective_of_isDominant`: the stalk maps of a dominant
  morphism from an integral scheme to a scheme with reduced local rings are injective, and
  `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_isDominant`: they are isomorphisms when the
  morphism is moreover surjective on stalks, for instance a preimmersion.
* `AlgebraicGeometry.Scheme.Hom.dense_preimage_of_isDominant`: the preimage of a nonempty open
  under a dominant morphism from a preirreducible scheme is dense.
* `AlgebraicGeometry.Scheme.Hom.genericPoint_eq_of_isDominant`: a dominant morphism of
  irreducible schemes sends the generic point to the generic point.
* `AlgebraicGeometry.Scheme.Hom.genericPoint_mem_preimage_iff`: for a dominant morphism of
  irreducible schemes, the generic point lies over an open exactly when the generic point of the
  target lies in it.
* `AlgebraicGeometry.isDominant_iff_genericPoint_eq`: conversely, a morphism of irreducible
  schemes sending the generic point to the generic point is dominant.
* `AlgebraicGeometry.eq_genericPoint_of_mem_range_fromSpecStalk`: the only point in the image of
  the canonical morphism `Spec K(Y) ⟶ Y` is the generic point of `Y`.
* `AlgebraicGeometry.Scheme.closure_mem_irreducibleComponents_of_isField_stalk`: a point whose
  stalk is a field is the generic point of an irreducible component, the converse of Mathlib's
  `AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents`;
  `AlgebraicGeometry.Scheme.eq_genericPoint_of_isField_stalk` is the irreducible case.
* `AlgebraicGeometry.Scheme.Hom.isDominant_of_SpecMap_fromSpecStalk`: a morphism of irreducible
  schemes whose action on the generic point is given by a homomorphism of generic stalks is
  dominant.
* `AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk`: `Spec f^*` followed by
  `Spec K(Y) ⟶ Y` is `Spec K(X) ⟶ X` followed by `f`.
* `AlgebraicGeometry.Scheme.Hom.eq_functionFieldMap_iff`: `f^*` is the only homomorphism of
  generic stalks with this property.
* `AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap`: `f^*` sends the germ of a
  section `s` over an open `U` to the germ of its pullback `f^* s` over `f⁻¹ U`;
  `AlgebraicGeometry.Scheme.Hom.appLE_germToFunctionField` and
  `AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp_algebraMap_comp_germ` are its versions for
  pullback to a smaller nonempty open `V ≤ f⁻¹ U`.
* `AlgebraicGeometry.Scheme.Hom.isDominant_iff_exists_germToFunctionField_comp_eq`: conversely, a
  morphism of irreducible schemes is dominant exactly when some homomorphism of generic stalks is
  compatible in this way with the pullback of sections.
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_algebraMap_stalk`: `f^*` is compatible with the
  maps of stalks `𝒪_{Y,f x} ⟶ 𝒪_{X,x}`.
* `AlgebraicGeometry.Scheme.Hom.appLE_injective_of_isDominant`: from an irreducible scheme to an
  integral scheme, the pullback of sections `Γ(Y, U) ⟶ Γ(X, V)` along a dominant morphism is
  injective for nonempty `V`.
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_id` and
  `AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp`: functoriality.
* `AlgebraicGeometry.Scheme.Hom.isScalarTower_functionField_of_comp_eq`: a commuting square of
  dominant morphisms makes the generic stalks into two scalar towers.
* `AlgebraicGeometry.Scheme.Hom.stalkCongr_hom_stalkMap_genericPoint`: the stalk map at the
  generic point, after identifying its source with the generic stalk of the target.
* `AlgebraicGeometry.Scheme.Hom.isIso_functionFieldMap`: along a dominant morphism whose stalk map
  at the generic point is an isomorphism (for instance an open immersion), `f^*` is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree`: between
  integral schemes, the degree `[K(X) : f^* K(Y)]` is the residue degree at the generic point.
* `AlgebraicGeometry.Scheme.Hom.isIso_functionFieldMap_iff_isIso_stalkMap`: `f^*` is an
  isomorphism exactly when the stalk map at the generic point is, and
  `AlgebraicGeometry.Scheme.Hom.isIso_functionFieldMap_of_isOpenImmersion_morphismRestrict`: this
  holds when `f` is an open immersion over a nonempty open of the target.
* `AlgebraicGeometry.Scheme.Hom.isAlgebraic_functionField_of_isIso`: when `f^*` is an isomorphism,
  `K(X)` is algebraic over `K(Y)`.
* `AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint`: the canonical morphism `Spec K(X) ⟶ X`
  is dominant.
* `AlgebraicGeometry.isDominant_fromSpecResidueField_genericPoint`: so is the canonical morphism
  `Spec κ(η) ⟶ X` from the residue field at the generic point.
* `AlgebraicGeometry.isDominant_of_isOpenImmersion` and
  `AlgebraicGeometry.isIso_functionFieldMap_of_isOpenImmersion`: a nonempty open immersion into an
  irreducible scheme is dominant and induces an isomorphism of generic stalks.
* `AlgebraicGeometry.Scheme.Hom.ext_of_functionFieldMap_eq`: dominant morphisms over a base `S`
  from a reduced irreducible scheme to an irreducible scheme separated over `S` agree as soon as
  their pullbacks of rational functions agree.
* `AlgebraicGeometry.Scheme.Hom.stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq` and
  `Scheme.Hom.functionFieldEquiv_symm_algebraMap_stalk_mem_range_of_specMap_comp_eq`:
  along a morphism from the spectrum of a local ring `R` compatible with the generic-point pullback
  of a dominant morphism inducing an isomorphism on generic stalks, the stalk at the closed-point
  image maps into the image of `R` in the target generic stalk `K(Y)`. The homomorphism `φ` from
  `R` to that stalk is not assumed injective, so this image can be a proper quotient of `R`.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter I, Theorem 4.4 (dominant
  rational maps of varieties and homomorphisms of function fields).
* `appLE_germToFunctionField` and `functionFieldMap_comp_algebraMap_comp_germ` are adapted from
  the
  [lookahead formalization](https://github.com/roed-math/TauCeti-w2-fresh/tree/678c1bad7a8c53d6cffb49946b9fefc73d4c0435).
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

open CategoryTheory.Limits in
/-- Base change of a dominant morphism along a morphism whose underlying map is open is
dominant, for any cartesian square. No flatness or reducedness assumption is needed. -/
theorem IsDominant.of_isPullback_of_isOpenMap {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (H : IsPullback fst snd f g) [IsDominant f] (hg : IsOpenMap g) :
    IsDominant snd := by
  rw [← H.isoPullback_hom_snd]
  have : IsDominant (pullback.snd f g) := by
    rw [isDominant_iff, DenseRange, Scheme.Pullback.range_snd]
    exact f.denseRange.preimage hg
  infer_instance

open CategoryTheory.Limits in
/-- Base change of a dominant morphism along a morphism whose underlying map is open is
dominant. No flatness or reducedness assumption is needed. -/
theorem IsDominant.pullback_fst_of_isOpenMap {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [IsDominant g] (hf : IsOpenMap f) : IsDominant (pullback.fst f g) :=
  of_isPullback_of_isOpenMap (IsPullback.of_hasPullback f g).flip hf

open CategoryTheory.Limits in
/-- Every point in the closure of the image of a quasi-compact morphism is a specialization of a
point of the image. -/
theorem Scheme.Hom.exists_specializes_of_mem_closure_range {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] {y : Y} (hy : y ∈ closure (Set.range f)) : ∃ x, f x ⤳ y := by
  -- Over an affine open neighbourhood `Spec R` of `y`, the source is covered by one affine scheme
  -- `Spec S`, and the image of `Spec S ⟶ Spec R` contains the minimal primes over the kernel of
  -- `R ⟶ S`.
  obtain ⟨R, j, _, ⟨p, rfl⟩, -⟩ := Y.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y) trivial
  obtain ⟨S, h, hh⟩ := compactSpace_iff_exists.mp
    (inferInstance : CompactSpace ↥(pullback f j))
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (h ≫ pullback.snd f j)
  have hr : Set.range (Spec.map φ) = j ⁻¹' Set.range f := by
    rw [hφ, Scheme.Hom.comp_base, TopCat.coe_comp, hh.range_comp, Scheme.Pullback.range_snd]
  have hp : p ∈ closure (Set.range (Spec.map φ)) :=
    hr ▸ j.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hy
  have hker : RingHom.ker φ.hom ≤ p.asIdeal :=
    (PrimeSpectrum.closure_range_comap φ.hom).subset hp
  have := PrimeSpectrum.isPrime p
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hker
  obtain ⟨s, hs, -, rfl⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes φ.hom (I := ⊥) q hq
  obtain ⟨x, hx⟩ : Spec.map φ ⟨s, hs⟩ ∈ j ⁻¹' Set.range f := hr ▸ Set.mem_range_self _
  exact ⟨x, hx ▸ ((PrimeSpectrum.le_iff_specializes _ p).mp hqp).map j.continuous⟩

/-- Every point of the target of a quasi-compact dominant morphism is a specialization of a point
of the image. -/
theorem Scheme.Hom.exists_specializes_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [IsDominant f] (y : Y) : ∃ x, f x ⤳ y :=
  f.exists_specializes_of_mem_closure_range (f.denseRange y)

/-- For a quasi-compact morphism `f` and a generalizing morphism `g` with the same target, the
inverse image along `g` of the closure of the image of `f` is the closure of the inverse image. -/
theorem Scheme.Hom.preimage_closure_range_of_generalizingMap {X Y S : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) [QuasiCompact f] (hg : GeneralizingMap g) :
    g ⁻¹' closure (Set.range f) = closure (g ⁻¹' Set.range f) := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (g.continuous.closure_preimage_subset _)
  -- `g y` is a specialization of a point of the image, which lifts to a generization of `y`.
  obtain ⟨x, hx⟩ := f.exists_specializes_of_mem_closure_range hy
  obtain ⟨y', hy', hgy'⟩ := hg hx
  exact hy'.mem_closed isClosed_closure (subset_closure ⟨x, hgy'.symm⟩)

/-- The inverse image along a generalizing morphism of the image of a quasi-compact dominant
morphism is dense. -/
theorem Scheme.Hom.dense_preimage_range_of_generalizingMap {X Y S : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) [QuasiCompact f] [IsDominant f] (hg : GeneralizingMap g) :
    Dense (g ⁻¹' Set.range f) := by
  rw [dense_iff_closure_eq, ← f.preimage_closure_range_of_generalizingMap g hg,
    f.denseRange.closure_range, Set.preimage_univ]

open CategoryTheory.Limits in
/-- Base change of a quasi-compact dominant morphism along a generalizing morphism (for instance a
flat morphism) is dominant, for any cartesian square. -/
theorem IsDominant.of_isPullback_of_generalizingMap {P X Y S : Scheme.{u}} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (H : IsPullback fst snd f g) [QuasiCompact f]
    [IsDominant f] (hg : GeneralizingMap g) : IsDominant snd := by
  rw [← H.isoPullback_hom_snd]
  have : IsDominant (pullback.snd f g) := by
    rw [isDominant_iff, DenseRange, Scheme.Pullback.range_snd]
    exact f.dense_preimage_range_of_generalizingMap g hg
  infer_instance

/-- The inverse image along a generalizing morphism `g : X' ⟶ X` of a dense open `U` of `X` is
dense, if the inclusion of `U` is quasi-compact (for instance, if `X` is locally Noetherian). -/
theorem Scheme.Hom.dense_preimage_of_generalizingMap {X X' : Scheme.{u}} (g : X' ⟶ X)
    (hg : GeneralizingMap g) {U : X.Opens} [QuasiCompact U.ι] (hU : Dense (U : Set X)) :
    Dense (g ⁻¹ᵁ U : Set X') := by
  have := Opens.isDominant_ι hU
  simpa using U.ι.dense_preimage_range_of_generalizingMap g hg

/-- The target of a dominant morphism from an irreducible scheme is irreducible. -/
theorem Scheme.Hom.irreducibleSpace_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace Y := by
  have himage : IsIrreducible (Set.range f) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn
  refine (irreducibleSpace_def Y).mpr ?_
  simpa only [Set.top_eq_univ, f.denseRange.closure_eq] using himage.closure

/-- A morphism with open underlying map (for instance an open immersion) from a nonempty scheme
into a preirreducible scheme is dominant: its image is a nonempty open subset, which is dense. -/
theorem Scheme.Hom.isDominant_of_isOpenMap {X Y : Scheme.{u}} [PreirreducibleSpace Y]
    (f : X ⟶ Y) [Nonempty X] (hf : IsOpenMap f) : IsDominant f :=
  ⟨hf.denseRange_of_isPreirreducibleSpace⟩

/-- The preimage of a nonempty open under a dominant morphism is nonempty. -/
instance Scheme.Hom.nonempty_preimage_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] (U : Y.Opens) [Nonempty U] : Nonempty (f ⁻¹ᵁ U) := by
  obtain ⟨x, hx⟩ := f.denseRange.exists_mem_open U.is_open' ⟨_, (Classical.arbitrary U).property⟩
  exact ⟨⟨x, hx⟩⟩

/-- The preimage of a nonempty open under a dominant morphism from a preirreducible scheme is
dense. -/
theorem Scheme.Hom.dense_preimage_of_isDominant {X Y : Scheme.{u}} [PreirreducibleSpace X]
    (f : X ⟶ Y) [IsDominant f] {U : Y.Opens} (hU : (U : Set Y).Nonempty) :
    Dense (f ⁻¹ᵁ U : Set X) :=
  (f ⁻¹ᵁ U).isOpen.dense <| by
    simpa [← Set.nonempty_preimage_iff] using f.denseRange.inter_open_nonempty _ U.isOpen hU

/-- An open immersion from a nonempty scheme into a preirreducible scheme is dominant. -/
instance isDominant_of_isOpenImmersion {U X : Scheme.{u}} [PreirreducibleSpace X] [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace⟩

/-- A morphism is dominant exactly when its restriction over a dense open of the target is. -/
theorem isDominant_morphismRestrict_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} (hU : Dense (U : Set Y)) : IsDominant (f ∣_ U) ↔ IsDominant f := by
  refine ⟨fun _ ↦ ?_, fun h ↦ IsZariskiLocalAtTarget.restrict h U⟩
  have := AlgebraicGeometry.Opens.isDominant_ι hU
  have : IsDominant ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact IsDominant.of_comp (f ⁻¹ᵁ U).ι f

/-- A section killed by a dominant morphism vanishes at every point of its domain. -/
private lemma Scheme.Hom.basicOpen_eq_bot_of_app_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] {U : Y.Opens} {s : Γ(Y, U)} (hs : f.app U s = 0) : Y.basicOpen s = ⊥ := by
  rw [← Opens.not_nonempty_iff_eq_bot]
  intro hne
  obtain ⟨x, hx⟩ := f.denseRange.exists_mem_open (Y.basicOpen s).isOpen hne
  have := f.mem_preimage.mpr hx
  rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero] at this
  exact this

/-- On a quasi-compact open, pullback along a dominant morphism has nil kernel. -/
theorem Scheme.Hom.ker_app_le_nilradical_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] {U : Y.Opens} (hU : IsCompact (U : Set Y)) :
    RingHom.ker (f.app U).hom ≤ _root_.nilradical Γ(Y, U) := by
  intro s hs
  rw [mem_nilradical, Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hU]
  exact f.basicOpen_eq_bot_of_app_eq_zero (RingHom.mem_ker.mp hs)

/-- Pullback of functions along a dominant morphism to a reduced scheme is injective, over every
open of the target. Unlike Mathlib's `AlgebraicGeometry.Scheme.Hom.app_injective`, this does not
need the morphism to be quasi-compact. -/
theorem Scheme.Hom.app_injective_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y) [IsDominant f]
    [IsReduced Y] (U : Y.Opens) : Function.Injective (f.app U) := by
  refine (injective_iff_map_eq_zero (f.app U).hom).2 fun s hs ↦ ?_
  exact eq_zero_of_basicOpen_eq_bot s (f.basicOpen_eq_bot_of_app_eq_zero hs)

/-- The stalk maps of a dominant morphism from an integral scheme to a scheme with reduced
local rings (for instance a reduced scheme) are injective. -/
theorem Scheme.Hom.stalkMap_injective_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X]
    [IsDominant f] (x : X) [_root_.IsReduced (Y.presheaf.stalk (f x))] :
    Function.Injective (f.stalkMap x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f x))
  refine hU.stalkMap_injective f x hxU fun g hg ↦ ?_
  rw [Scheme.Hom.germ_stalkMap_apply] at hg
  -- `f` kills `g`, since the stalks of the integral scheme `X` see every nonzero section.
  have hfg : f.app U g = 0 :=
    germ_injective_of_isIntegral X (U := f ⁻¹ᵁ U) x hxU (hg.trans (map_zero _).symm)
  have hn : IsNilpotent g := mem_nilradical.mp
    (f.ker_app_le_nilradical_of_isDominant hU.isCompact (RingHom.mem_ker.mpr hfg))
  exact (hn.map (Y.presheaf.germ U (f x) hxU).hom).eq_zero

/-- A dominant morphism surjective on stalks (for instance a dominant preimmersion) from an
integral scheme to a scheme with reduced local rings (for instance a reduced scheme) induces
isomorphisms of local rings: its stalk maps are surjective, and injective by
`AlgebraicGeometry.Scheme.Hom.stalkMap_injective_of_isDominant`. -/
theorem Scheme.Hom.isIso_stalkMap_of_isDominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [SurjectiveOnStalks f] [IsIntegral X] [IsDominant f] (x : X)
    [_root_.IsReduced (Y.presheaf.stalk (f x))] : IsIso (f.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨f.stalkMap_injective_of_isDominant x, f.stalkMap_surjective x⟩

variable {X Y Z : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]

/-- A dominant morphism of irreducible schemes sends the generic point to the generic point. -/
theorem Scheme.Hom.genericPoint_eq_of_isDominant (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  -- `f` sends the generic point of `X` to a generic point of the closure of its image, which is
  -- all of `Y`
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

/-- Under a dominant morphism of irreducible schemes, the generic point of the source lies over an
open of the target exactly when the generic point of the target lies in it. -/
theorem Scheme.Hom.genericPoint_mem_preimage_iff (f : X ⟶ Y) [IsDominant f] {U : Y.Opens} :
    genericPoint X ∈ f ⁻¹ᵁ U ↔ genericPoint Y ∈ U := by
  simp [f.genericPoint_eq_of_isDominant]

/-- A morphism of irreducible schemes is dominant exactly when it sends the generic point to the
generic point. -/
theorem isDominant_iff_genericPoint_eq {f : X ⟶ Y} :
    IsDominant f ↔ f (genericPoint X) = genericPoint Y :=
  -- conversely, the image contains the generic point of `Y`, whose closure is `Y`
  ⟨fun _ ↦ f.genericPoint_eq_of_isDominant, fun h ↦
    ⟨(dense_iff_closure_eq.mpr (genericPoint_closure _)).mono
      (Set.singleton_subset_iff.mpr ⟨_, h⟩)⟩⟩

/-- The canonical morphism `Spec K(X) ⟶ X` from the spectrum of the generic stalk of an
irreducible scheme is dominant: its image is the generic point, which is dense. -/
instance isDominant_fromSpecStalk_genericPoint :
    IsDominant (X.fromSpecStalk (genericPoint X)) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_closure _)).mono
    (Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩)⟩

/-- The canonical morphism `Spec κ(η) ⟶ X` from the residue field at the generic point of an
irreducible scheme is dominant: its image is the generic point, which is dense. -/
instance isDominant_fromSpecResidueField_genericPoint :
    IsDominant (X.fromSpecResidueField (genericPoint X)) :=
  ⟨by
    rw [DenseRange, Scheme.range_fromSpecResidueField]
    exact dense_iff_closure_eq.mpr (genericPoint_closure _)⟩

/-- The only point in the image of the canonical morphism `Spec K(Y) ⟶ Y` of an irreducible
scheme is the generic point: the points of the image are generizations of the generic point. -/
theorem eq_genericPoint_of_mem_range_fromSpecStalk {y : Y}
    (hy : y ∈ Set.range (Y.fromSpecStalk (genericPoint Y))) : y = genericPoint Y := by
  rw [Scheme.range_fromSpecStalk] at hy
  exact (hy.antisymm (genericPoint_specializes _)).eq

omit [IrreducibleSpace X] in
/-- **A point whose stalk is a field is the generic point of an irreducible component**: it has no
proper generization. This is the converse of Mathlib's
`AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents`. -/
theorem Scheme.closure_mem_irreducibleComponents_of_isField_stalk {x : X}
    (hx : IsField (X.presheaf.stalk x)) : closure {x} ∈ irreducibleComponents X := by
  -- the generizations of `x` are the image of `Spec 𝒪_{X,x}`, a single point
  refine TauCeti.mem_genericPoints_iff.mpr fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ : y ∈ Set.range (X.fromSpecStalk x) := by
    rwa [Scheme.range_fromSpecStalk]
  let := hx.toField
  rw [Subsingleton.elim (α := PrimeSpectrum (X.presheaf.stalk x)) z (IsLocalRing.closedPoint _),
    Scheme.fromSpecStalk_closedPoint]

/-- **A point whose stalk is a field is the generic point** of an irreducible scheme. -/
theorem Scheme.eq_genericPoint_of_isField_stalk {x : X} (hx : IsField (X.presheaf.stalk x)) :
    x = genericPoint X := by
  have : x ∈ genericPoints X := closure_mem_irreducibleComponents_of_isField_stalk hx
  rwa [genericPoints_eq_singleton] at this

namespace Scheme.Hom

/-- A morphism `f : X ⟶ Y` of irreducible schemes is dominant when the canonical morphism
`Spec K(X) ⟶ X` followed by `f` factors as `Spec φ` followed by the canonical morphism
`Spec K(Y) ⟶ Y`, for a homomorphism `φ : K(Y) ⟶ K(X)` of generic stalks (function fields
when `X` and `Y` are integral). It is not necessary to assume that `φ` is local, since the spectrum
of the generic stalk of `Y` has a single point, which maps to the generic point. Then `φ` is the
pullback of rational functions along `f` (`Scheme.Hom.eq_functionFieldMap_iff`), so it is local. -/
theorem isDominant_of_SpecMap_fromSpecStalk (f : X ⟶ Y) (φ : Y.functionField ⟶ X.functionField)
    (h : Spec.map φ ≫ Y.fromSpecStalk (genericPoint Y) = X.fromSpecStalk (genericPoint X) ≫ f) :
    IsDominant f := by
  -- evaluating `h` at the closed point of `Spec K(X)`, `f` sends the generic point of `X` into the
  -- image of `Spec K(Y)`, whose only point is the generic point
  have hf : f (genericPoint X) ∈ Set.range (Y.fromSpecStalk (genericPoint Y)) :=
    ⟨Spec.map φ (IsLocalRing.closedPoint _), (Scheme.Hom.comp_apply _ _ _).symm.trans <|
      congr($h _).trans <| (Scheme.Hom.comp_apply _ _ _).trans
        (congrArg f Scheme.fromSpecStalk_closedPoint)⟩
  exact isDominant_iff_genericPoint_eq.mpr (eq_genericPoint_of_mem_range_fromSpecStalk hf)

/-- The **pullback of rational functions** `f^* : K(Y) ⟶ K(X)` along a dominant morphism
`f : X ⟶ Y` of irreducible schemes: the map of stalks of `f` at the generic point of `X`, which `f`
sends to the generic point of `Y` (`genericPoint_eq_of_isDominant`). It is characterised by
`SpecMap_functionFieldMap_fromSpecStalk` and `eq_functionFieldMap_iff`, and it sends the germ of a
section `s` to the germ of `f^* s` (`germToFunctionField_functionFieldMap`). -/
noncomputable def functionFieldMap (f : X ⟶ Y) [IsDominant f] :
    Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq f.genericPoint_eq_of_isDominant) ≫
    f.stalkMap (genericPoint X)

/-- Identifying the target's generic stalk with the stalk at the image of the source's generic
point, then applying the stalk map, gives the pullback of rational functions. -/
theorem stalkCongr_hom_stalkMap_genericPoint (f : X ⟶ Y) [IsDominant f] :
    (Y.presheaf.stalkCongr (.of_eq f.genericPoint_eq_of_isDominant.symm)).hom ≫
      f.stalkMap (genericPoint X) = f.functionFieldMap := by
  rw [TopCat.Presheaf.stalkCongr_hom, functionFieldMap]

/-- **The pullback of rational functions describes the image of the generic point**: for a
dominant morphism `f : X ⟶ Y` of irreducible schemes, the canonical morphism `Spec K(X) ⟶ X`
followed by `f` is `Spec f^*` followed by the canonical morphism `Spec K(Y) ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem SpecMap_functionFieldMap_fromSpecStalk (f : X ⟶ Y) [IsDominant f] :
    Spec.map f.functionFieldMap ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  rw [functionFieldMap, Spec.map_comp_assoc, SpecMap_stalkSpecializes_fromSpecStalk,
    SpecMap_stalkMap_fromSpecStalk]

/-- **The pullback of rational functions is unique**: a homomorphism `φ : K(Y) ⟶ K(X)` of generic
stalks (function fields when `X` and `Y` are integral) is the pullback `f^*` along a dominant
morphism `f : X ⟶ Y` of irreducible schemes exactly when `Spec φ` followed by the canonical
morphism `Spec K(Y) ⟶ Y` is the canonical morphism `Spec K(X) ⟶ X` followed by `f`. -/
theorem eq_functionFieldMap_iff (f : X ⟶ Y) [IsDominant f]
    (φ : Y.functionField ⟶ X.functionField) :
    φ = f.functionFieldMap ↔
      Spec.map φ ≫ Y.fromSpecStalk (genericPoint Y) = X.fromSpecStalk (genericPoint X) ≫ f := by
  rw [← f.SpecMap_functionFieldMap_fromSpecStalk, cancel_mono, Spec.map_inj]

/-- The pullback of rational functions `f^*` along a dominant morphism `f : X ⟶ Y` of irreducible
schemes sends the germ at the generic point of a section `s` of `𝒪_Y` over a nonempty open `U` to
the germ of its pullback `f^* s` over `f⁻¹ U`. -/
@[reassoc (attr := simp)]
theorem germToFunctionField_functionFieldMap (f : X ⟶ Y) [IsDominant f] (U : Y.Opens)
    [Nonempty U] :
    Y.germToFunctionField U ≫ f.functionFieldMap = f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
  rw [Scheme.germToFunctionField, Scheme.germToFunctionField, functionFieldMap,
    TopCat.Presheaf.germ_stalkSpecializes_assoc, germ_stalkMap]

/-- **The pullback of sections extends to generic stalks only for dominant morphisms.** A morphism
`f : X ⟶ Y` of irreducible schemes is dominant exactly when some homomorphism `φ : K(Y) ⟶ K(X)` of
generic stalks (function fields when `X` and `Y` are integral) sends the germ of every section `s`
of `𝒪_Y` over an open `U` to the germ of its pullback `f^* s` over `f⁻¹ U`, whenever both opens
are nonempty. For a dominant `f` the pullback of rational functions `f^*` is such a `φ`
(`germToFunctionField_functionFieldMap`). Conversely, such a `φ` describes the action of `f` on
the generic point, so `f` is dominant by `isDominant_of_SpecMap_fromSpecStalk`. -/
theorem isDominant_iff_exists_germToFunctionField_comp_eq (f : X ⟶ Y) :
    IsDominant f ↔ ∃ φ : Y.functionField ⟶ X.functionField,
      ∀ (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)],
        Y.germToFunctionField U ≫ φ = f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
  refine ⟨fun _ ↦ ⟨f.functionFieldMap, fun U _ _ ↦ f.germToFunctionField_functionFieldMap U⟩,
    fun ⟨φ, hφ⟩ ↦ f.isDominant_of_SpecMap_fromSpecStalk φ ?_⟩
  -- `φ` is the stalk map at the generic point of `X`, after specializing to its image
  have h : Y.presheaf.stalkSpecializes (genericPoint_specializes (f (genericPoint X))) ≫ φ =
      f.stalkMap (genericPoint X) := by
    refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint X, hU⟩⟩
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, germ_stalkMap]
    exact hφ U
  rw [← SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes (f (genericPoint X))),
    ← Spec.map_comp_assoc, h, SpecMap_stalkMap_fromSpecStalk]

/-- Pulling a section back to a smaller nonempty open and then taking its germ in the generic
stalk agrees with taking its germ first and pulling back along the dominant morphism. This is
not a simp lemma: `simp` derives it from `Scheme.Hom.appLE_germ` in
`TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic`, `germ_stalkMap` and
`germToFunctionField_functionFieldMap`. -/
@[reassoc]
theorem appLE_germToFunctionField (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) (V : X.Opens) [Nonempty U] [Nonempty V] (e : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V e ≫ X.germToFunctionField V =
      Y.germToFunctionField U ≫ f.functionFieldMap := by
  simp [Scheme.germToFunctionField, Scheme.Hom.appLE]

/-- Mapping a section through a target stalk and then pulling it into the source generic stalk
agrees with taking the germ at the generic point of its pullback to a smaller nonempty open. -/
theorem functionFieldMap_comp_algebraMap_comp_germ (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) (V : X.Opens) [Nonempty V] (e : V ≤ f ⁻¹ᵁ U)
    {y : Y} (hy : y ∈ U) :
    f.functionFieldMap.hom.comp
        ((algebraMap (Y.presheaf.stalk y) Y.functionField).comp
          (Y.presheaf.germ U y hy).hom) =
      (X.germToFunctionField V).hom.comp (f.appLE U V e).hom := by
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  ext a
  simp only [RingHom.comp_apply]
  rw [Scheme.algebraMap_germ_eq_germToFunctionField]
  exact congrArg (fun g : Γ(Y, U) ⟶ X.functionField ↦ g a)
    (f.appLE_germToFunctionField U V e).symm

/-- The pullback of rational functions `f^*` along a dominant morphism `f : X ⟶ Y` of irreducible
schemes is compatible with the maps of stalks: at a point `x` of `X`, it sends the image in `K(Y)`
of an element `a` of `𝒪_{Y,f x}` to the image in `K(X)` of its pullback `f^* a ∈ 𝒪_{X,x}`. -/
theorem functionFieldMap_algebraMap_stalk (f : X ⟶ Y) [IsDominant f] (x : X)
    (a : Y.presheaf.stalk (f x)) :
    f.functionFieldMap.hom (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  simp [RingHom.algebraMap_toAlgebra, functionFieldMap,
    f.stalkSpecializes_stalkMap_apply _ _ ((genericPoint_spec X).specializes trivial)]

omit [IrreducibleSpace Y] in
/-- For a dominant morphism `f : X ⟶ Y` from an irreducible scheme to an integral scheme, the
pullback of sections `f.appLE U V e : Γ(Y, U) ⟶ Γ(X, V)` is injective as soon as `V` is nonempty:
`Γ(Y, U)` embeds into the function field `K(Y)`, and `f^* : K(Y) ⟶ K(X)` is a homomorphism from a
field to a nonzero ring. -/
theorem appLE_injective_of_isDominant [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) (V : X.Opens) [Nonempty V] (e : V ≤ f ⁻¹ᵁ U) :
    Function.Injective (f.appLE U V e) := by
  have : Nonempty U := ⟨⟨_, e (Classical.arbitrary V).property⟩⟩
  refine .of_comp (f := X.germToFunctionField V) ?_
  have h := congrArg (fun g : Γ(Y, U) ⟶ X.functionField ↦ (g : Γ(Y, U) → X.functionField))
    (f.appLE_germToFunctionField U V e)
  simp only [ConcreteCategory.coe_comp] at h
  rw [h]
  exact f.functionFieldMap.hom.injective.comp (Y.germToFunctionField_injective U)

/-- The pullback of rational functions along the identity is the identity. -/
@[simp]
theorem functionFieldMap_id : functionFieldMap (𝟙 X) = 𝟙 X.functionField := by
  rw [eq_comm, eq_functionFieldMap_iff, Spec.map_id, Category.id_comp, Category.comp_id]

/-- The pullback of rational functions along a composite of dominant morphisms of irreducible
schemes is the composite of the pullbacks, in the opposite order. -/
@[simp]
theorem functionFieldMap_comp [IrreducibleSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f]
    [IsDominant g] :
    (f ≫ g).functionFieldMap = g.functionFieldMap ≫ f.functionFieldMap := by
  rw [eq_comm, eq_functionFieldMap_iff, Spec.map_comp_assoc,
    SpecMap_functionFieldMap_fromSpecStalk, SpecMap_functionFieldMap_fromSpecStalk_assoc]

/-- **A commuting square of dominant morphisms gives scalar towers of generic stalks.** If the
dominant morphisms `πX : X' ⟶ X`, `f : X ⟶ Y`, `f' : X' ⟶ Y'` and `πY : Y' ⟶ Y` of irreducible
schemes satisfy `πY ∘ f' = f ∘ πX`, then `f'^* ∘ πY^* = πX^* ∘ f^*`, so that, with the algebra
structures given by the pullbacks of rational functions, the generic stalks form the scalar towers
`K(Y) → K(X) → K(X')` and `K(Y) → K(Y') → K(X')`. -/
theorem isScalarTower_functionField_of_comp_eq {X' Y' : Scheme.{u}} [IrreducibleSpace X']
    [IrreducibleSpace Y'] {πX : X' ⟶ X} {πY : Y' ⟶ Y} {f : X ⟶ Y} {f' : X' ⟶ Y'} [IsDominant f]
    [IsDominant f'] [IsDominant πX] [IsDominant πY] (w : πX ≫ f = f' ≫ πY) :
    letI := f.functionFieldMap.hom.toAlgebra
    letI := πY.functionFieldMap.hom.toAlgebra
    letI := f'.functionFieldMap.hom.toAlgebra
    letI := πX.functionFieldMap.hom.toAlgebra
    letI := (πX ≫ f).functionFieldMap.hom.toAlgebra
    IsScalarTower Y.functionField X.functionField X'.functionField ∧
      IsScalarTower Y.functionField Y'.functionField X'.functionField := by
  algebraize [f.functionFieldMap.hom, πY.functionFieldMap.hom, f'.functionFieldMap.hom,
    πX.functionFieldMap.hom, (πX ≫ f).functionFieldMap.hom]
  have h : (πX ≫ f).functionFieldMap = (f' ≫ πY).functionFieldMap := by simp only [w]
  exact ⟨.of_algebraMap_eq fun a ↦ by
      simp [RingHom.algebraMap_toAlgebra, functionFieldMap_comp],
    .of_algebraMap_eq fun a ↦ by
      simpa [RingHom.algebraMap_toAlgebra, functionFieldMap_comp] using congr($h a)⟩

/-- The pullback of rational functions along a dominant morphism of irreducible schemes is an
isomorphism exactly when the stalk map at the generic point of the source is. -/
theorem isIso_functionFieldMap_iff_isIso_stalkMap (f : X ⟶ Y) [IsDominant f] :
    IsIso f.functionFieldMap ↔ IsIso (f.stalkMap (genericPoint X)) := by
  rw [← f.stalkCongr_hom_stalkMap_genericPoint, isIso_comp_left_iff]

/-- When the pullback of rational functions `f^* : K(Y) ⟶ K(X)` along a dominant morphism of
irreducible schemes is an isomorphism, for instance for a modification, `K(X)` is algebraic over
`K(Y)` along `f^*`. -/
theorem isAlgebraic_functionField_of_isIso (f : X ⟶ Y) [IsDominant f]
    [IsIso f.functionFieldMap] :
    letI := f.functionFieldMap.hom.toAlgebra
    Algebra.IsAlgebraic Y.functionField X.functionField :=
  letI := f.functionFieldMap.hom.toAlgebra
  (Algebra.isIntegral_of_surjective
    (ConcreteCategory.bijective_of_isIso f.functionFieldMap).2).isAlgebraic

/-- **The degree of a dominant morphism is its residue degree at the generic point.** For a
dominant morphism `f : X ⟶ Y` of integral schemes, `[K(X) : f^* K(Y)]` is the residue degree
`[κ(η_X) : κ(f η_X)]`, both being zero when the extension is infinite: at the generic points the
stalks are the function fields, which are their own residue fields. -/
theorem finrank_fieldRange_functionFieldMap_eq_residueDegree {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    Module.finrank f.functionFieldMap.hom.fieldRange X.functionField =
      f.residueDegree (genericPoint X) := by
  have hy := f.genericPoint_eq_of_isDominant
  -- The residue maps at the generic points are isomorphisms, since the stalks there are fields.
  let ρX : X.functionField ≃+* X.residueField (genericPoint X) :=
    RingEquiv.ofBijective (X.residue (genericPoint X)).hom
      ⟨RingHom.injective _, X.residue_surjective _⟩
  let ρY : Y.functionField ≃+* Y.residueField (f (genericPoint X)) :=
    (RingEquiv.ofBijective (Y.residue (genericPoint Y)).hom
      ⟨RingHom.injective _, Y.residue_surjective _⟩).trans
      (Y.residueFieldCongr hy.symm).commRingCatIsoToRingEquiv
  -- Under them, the residue-field map of `f` at the generic point becomes `f^*`.
  have hsq : Y.residue (genericPoint Y) ≫ (Y.residueFieldCongr hy.symm).hom ≫
      f.residueFieldMap (genericPoint X) = f.functionFieldMap ≫ X.residue (genericPoint X) := by
    rw [Scheme.residue_residueFieldCongr_assoc, Scheme.residue_residueFieldMap, functionFieldMap,
      TopCat.Presheaf.stalkCongr_hom, Category.assoc]
  let := (f.residueFieldMap (genericPoint X)).hom.toAlgebra
  refine (Algebra.finrank_eq_of_equiv_equiv
    (ρY.symm.trans f.functionFieldMap.hom.rangeRestrictFieldEquiv) ρX.symm ?_).symm
  ext c
  obtain ⟨a, rfl⟩ := ρY.surjective c
  apply ρX.injective
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply,
    RingHom.algebraMap_toAlgebra]
  have := congr($hsq a)
  simp only [CommRingCat.comp_apply] at this
  -- The inclusion of `f^* K(Y)` is the coercion, and the range restriction of `f^*` is `f^*`.
  rw [Subfield.algebraMap_ofSubfield, Subfield.subtype_apply,
    RingHom.rangeRestrictFieldEquiv_apply_coe]
  -- By definition, `ρX` applies the residue map of `X`, and `ρY` that of `Y` followed by the
  -- congruence isomorphism.
  change X.residue _ (f.functionFieldMap a) =
    f.residueFieldMap _ ((Y.residueFieldCongr hy.symm).hom (Y.residue _ a))
  exact this.symm

/-- The pullback of rational functions along a dominant morphism of irreducible schemes whose stalk
map at the generic point is an isomorphism, for instance a dominant open immersion, is an
isomorphism. -/
instance isIso_functionFieldMap (f : X ⟶ Y) [IsDominant f] [IsIso (f.stalkMap (genericPoint X))] :
    IsIso f.functionFieldMap := by
  rw [functionFieldMap,
    ← TopCat.Presheaf.stalkCongr_inv _ (Inseparable.of_eq f.genericPoint_eq_of_isDominant)]
  infer_instance

/-- If a dominant morphism `f : X ⟶ Y` of irreducible schemes restricts to an open immersion over
a nonempty open `U ⊆ Y`, then its pullback of rational functions is an isomorphism. -/
theorem isIso_functionFieldMap_of_isOpenImmersion_morphismRestrict (f : X ⟶ Y) [IsDominant f]
    (U : Y.Opens) [Nonempty U] [IsOpenImmersion (f ∣_ U)] : IsIso f.functionFieldMap := by
  have hx : genericPoint X ∈ f ⁻¹ᵁ U :=
    ((genericPoint_spec X).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr
      ⟨_, trivial, (Classical.arbitrary (f ⁻¹ᵁ U)).property⟩
  have hU := fun y ↦ (inferInstance : IsIso ((f ∣_ U).stalkMap y))
  have : IsIso (f.stalkMap (genericPoint X)) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (morphismRestrictStalkMap f U ⟨_, hx⟩)).mp (hU _)
  infer_instance

/-- The pullback of rational functions along a composite of dominant morphisms of irreducible
schemes is an isomorphism when both pullbacks are. -/
instance isIso_functionFieldMap_comp [IrreducibleSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f]
    [IsDominant g] [IsIso f.functionFieldMap] [IsIso g.functionFieldMap] :
    IsIso (f ≫ g).functionFieldMap := by
  rw [functionFieldMap_comp]
  infer_instance

/-- The ring isomorphism `K(Y) ≃+* K(X)` of generic stalks (function fields when `X` and `Y` are
integral) given by the pullback of rational functions along a dominant morphism `f : X ⟶ Y` of
irreducible schemes, when that pullback is an isomorphism: for instance when `f` is a
modification, or an open immersion. -/
noncomputable def functionFieldEquiv (f : X ⟶ Y) [IsDominant f] [IsIso f.functionFieldMap] :
    Y.functionField ≃+* X.functionField :=
  (asIso f.functionFieldMap).commRingCatIsoToRingEquiv

/-- `f.functionFieldEquiv` is the pullback of rational functions along `f`. -/
@[simp]
theorem functionFieldEquiv_toRingHom (f : X ⟶ Y) [IsDominant f] [IsIso f.functionFieldMap] :
    (f.functionFieldEquiv : Y.functionField →+* X.functionField) = f.functionFieldMap.hom :=
  (rfl)

/-- The inverse of `f.functionFieldEquiv` is the inverse of the pullback of rational functions. -/
@[simp]
theorem functionFieldEquiv_symm_toRingHom (f : X ⟶ Y) [IsDominant f] [IsIso f.functionFieldMap] :
    (f.functionFieldEquiv.symm : X.functionField →+* Y.functionField) =
      (inv f.functionFieldMap).hom :=
  (rfl)

/-- `f.functionFieldEquiv` applies the pullback of rational functions along `f`. -/
@[simp]
theorem functionFieldEquiv_apply (f : X ⟶ Y) [IsDominant f] [IsIso f.functionFieldMap]
    (a : Y.functionField) : f.functionFieldEquiv a = f.functionFieldMap.hom a :=
  (rfl)

/-- The inverse of `f.functionFieldEquiv` applies the inverse of the pullback. -/
@[simp]
theorem functionFieldEquiv_symm_apply (f : X ⟶ Y) [IsDominant f] [IsIso f.functionFieldMap]
    (a : X.functionField) : f.functionFieldEquiv.symm a = (inv f.functionFieldMap).hom a :=
  (rfl)

/-- The isomorphism of generic stalks induced by the identity is the identity. -/
@[simp]
theorem functionFieldEquiv_id : (𝟙 X : X ⟶ X).functionFieldEquiv = RingEquiv.refl _ :=
  RingEquiv.ext fun a ↦ by simp

/-- The isomorphism of generic stalks induced by a composite is the composite of the
isomorphisms, in the opposite order. -/
@[simp]
theorem functionFieldEquiv_comp [IrreducibleSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f]
    [IsDominant g] [IsIso f.functionFieldMap] [IsIso g.functionFieldMap] :
    (f ≫ g).functionFieldEquiv = g.functionFieldEquiv.trans f.functionFieldEquiv :=
  RingEquiv.ext fun a ↦ by simp

open AlgebraicGeometry.Scheme (fromSpecFunctionField fromSpecFunctionField_def)

/-- The morphism `Spec K(X) ⟶ Y` induced by a dominant `p : Y ⟶ X` that is an
isomorphism on generic stalks. -/
noncomputable def fromBaseFunctionField (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] : Spec X.functionField ⟶ Y :=
  Spec.map (inv p.functionFieldMap) ≫ fromSpecFunctionField Y

theorem fromBaseFunctionField_congr {p q : Y ⟶ X} [IsDominant p] [IsDominant q]
    [IsIso p.functionFieldMap] [IsIso q.functionFieldMap] (h : p = q) :
    p.fromBaseFunctionField = q.fromBaseFunctionField := by subst q; rfl

/-- The generic-point map from the base is obtained using the inverse pullback on generic stalks. -/
theorem fromBaseFunctionField_def (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] :
    p.fromBaseFunctionField = Spec.map (inv p.functionFieldMap) ≫
      fromSpecFunctionField Y := (rfl)

/-- Composing the generic lift with `p` gives the generic point of `X`. -/
@[reassoc (attr := simp)]
theorem fromBaseFunctionField_comp (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] :
    fromBaseFunctionField p ≫ p = fromSpecFunctionField X := by
  simp only [Category.assoc, fromBaseFunctionField, fromSpecFunctionField_def,
    ← Spec.map_comp_assoc,
    ← p.SpecMap_functionFieldMap_fromSpecStalk, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

/-- Composing the generic lift for `q ≫ p` with `q` gives the lift for `p`. -/
@[reassoc (attr := simp)]
theorem fromBaseFunctionField_comp_comp [IrreducibleSpace Z]
    (q : Z ⟶ Y) (p : Y ⟶ X) [IsDominant q] [IsDominant p]
    [IsIso q.functionFieldMap] [IsIso p.functionFieldMap] :
    fromBaseFunctionField (q ≫ p) ≫ q = fromBaseFunctionField p := by
  simp only [Category.assoc, fromBaseFunctionField, fromSpecFunctionField_def,
    ← Spec.map_comp_assoc,
    ← q.SpecMap_functionFieldMap_fromSpecStalk, functionFieldMap_comp, IsIso.inv_comp,
    IsIso.hom_inv_id_assoc]

@[simp]
theorem fromBaseFunctionField_id : (𝟙 X : X ⟶ X).fromBaseFunctionField =
    fromSpecFunctionField X := by
  simpa only [Category.comp_id] using fromBaseFunctionField_comp (𝟙 X : X ⟶ X)

/-- Along a morphism `l : Spec R ⟶ X` from the spectrum of a local ring `R` compatible with
`φ : R →+* K(Y)` and the generic-point pullback `Spec K(Y) ⟶ X` of a dominant morphism
`f : X ⟶ Y` inducing an isomorphism on generic stalks, the stalk map `𝒪_{X,x} ⟶ R` at the
image `x` of the closed point followed by `φ` agrees with `𝒪_{X,x} ⟶ K(X) ≃ K(Y)`. -/
theorem stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq (f : X ⟶ Y) [IsDominant f]
    [IsIso f.functionFieldMap] {R : Type u} [CommRing R] [IsLocalRing R]
    (φ : R →+* Y.functionField) (l : Spec (.of R) ⟶ X)
    (hl : Spec.map (CommRingCat.ofHom φ) ≫ l = f.fromBaseFunctionField) :
    Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom φ =
      CommRingCat.ofHom (algebraMap
        (X.presheaf.stalk (l (IsLocalRing.closedPoint (CommRingCat.of R))))
        X.functionField) ≫ inv f.functionFieldMap := by
  let x : X := l (IsLocalRing.closedPoint (CommRingCat.of R))
  refine Spec.map_injective ?_
  rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl, fromBaseFunctionField_def,
    fromSpecFunctionField_def,
    ← X.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x),
    ← Spec.map_comp_assoc]
  -- The stalk algebra at x is defined by specialization from x to the generic point.
  congr 2

/-- Evaluation of the closed-point stalk map in the base generic stalk. -/
theorem stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq_apply (f : X ⟶ Y) [IsDominant f]
    [IsIso f.functionFieldMap] {R : Type u} [CommRing R] [IsLocalRing R]
    (φ : R →+* Y.functionField) (l : Spec (.of R) ⟶ X)
    (hl : Spec.map (CommRingCat.ofHom φ) ≫ l = f.fromBaseFunctionField)
    (a : X.presheaf.stalk (l (IsLocalRing.closedPoint (CommRingCat.of R)))) :
    φ (Scheme.stalkClosedPointTo l a) =
      inv f.functionFieldMap (algebraMap _ X.functionField a) :=
  by simpa using
    ConcreteCategory.congr_hom (f.stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq φ l hl) a

/-- Along a morphism `l : Spec R ⟶ X` from the spectrum of a local ring `R` compatible with
`φ : R →+* K(Y)` and the generic-point pullback `Spec K(Y) ⟶ X` of a dominant morphism
`f : X ⟶ Y` inducing an isomorphism on generic stalks, the image of the stalk at
`l (closedPoint R)` inside `K(Y)` lies in `φ.range`. -/
theorem functionFieldEquiv_symm_algebraMap_stalk_mem_range_of_specMap_comp_eq (f : X ⟶ Y)
    [IsDominant f] [IsIso f.functionFieldMap] {R : Type u} [CommRing R] [IsLocalRing R]
    (φ : R →+* Y.functionField) (l : Spec (.of R) ⟶ X)
    (hl : Spec.map (CommRingCat.ofHom φ) ≫ l = f.fromBaseFunctionField)
    (a : X.presheaf.stalk (l (IsLocalRing.closedPoint (CommRingCat.of R)))) :
    f.functionFieldEquiv.symm
        (algebraMap (X.presheaf.stalk (l (IsLocalRing.closedPoint (CommRingCat.of R))))
          X.functionField a) ∈
      φ.range :=
  ⟨Scheme.stalkClosedPointTo l a, by
    rw [f.functionFieldEquiv_symm_apply]
    exact f.stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq_apply φ l hl a⟩

/-- **A dominant morphism into a separated scheme is determined by its pullback of rational
functions**: two dominant `S`-morphisms from a reduced irreducible scheme to an irreducible
`S`-scheme separated over `S` with the same pullback `K(Y) ⟶ K(X)` are equal. -/
theorem ext_of_functionFieldMap_eq (S : Scheme.{u}) [X.Over S] [Y.Over S] [IsReduced X]
    [IsSeparated (Y ↘ S)] {f g : X ⟶ Y} [f.IsOver S] [g.IsOver S] [IsDominant f] [IsDominant g]
    (h : f.functionFieldMap = g.functionFieldMap) : f = g := by
  refine ext_of_isDominant_of_isSeparated' S (X.fromSpecStalk (genericPoint X)) ?_
  rw [← SpecMap_functionFieldMap_fromSpecStalk, ← SpecMap_functionFieldMap_fromSpecStalk, h]

end Scheme.Hom

/-- An open immersion between irreducible schemes induces an isomorphism on generic stalks
(function fields when the schemes are integral). -/
instance isIso_functionFieldMap_of_isOpenImmersion (j : X ⟶ Y) [IsOpenImmersion j] :
    IsIso j.functionFieldMap := by
  rw [Scheme.Hom.functionFieldMap]
  have hIso : ∀ {x y : Y} (h : x = y),
      IsIso (Y.presheaf.stalkSpecializes (specializes_of_eq h)) := by
    rintro x _ rfl
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    infer_instance
  have := hIso j.genericPoint_eq_of_isDominant
  infer_instance

end AlgebraicGeometry
