/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Noetherian.ULift
public import TauCeti.Topology.NoetherianSpace.ConnectedComponents
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
import TauCeti.Topology.Irreducible
import TauCeti.Topology.Sober

import TauCeti.Topology.Spectral.Prespectral

/-!
# Noetherianity under finite-type morphisms and fibres

A scheme of finite type over a Noetherian scheme is Noetherian (`isNoetherian_of_finiteType`); in
particular, open subschemes (`isNoetherian_of_isOpenImmersion`) and proper schemes over a field are
Noetherian, supplying the finiteness hypothesis in divisor and line-bundle arguments without
requiring a separate instance from the caller.

A scheme may be locally Noetherian only on an open. The affine opens contained in it have Noetherian
rings of functions (`AlgebraicGeometry.IsAffineOpen.isNoetherianRing_of_le`).

The fibre `X ×_S Spec κ(s)` of any morphism `f : X ⟶ S` with `X` locally Noetherian is locally
Noetherian (`AlgebraicGeometry.Scheme.Hom.isLocallyNoetherian_fiber`), with no finiteness
hypothesis on `f`: over affine opens `Spec B ⟶ Spec R` it is `Spec (κ(p) ⊗[R] B)`, and
`κ(p) ⊗[R] B` is a quotient of a localization of `B`.

The underlying space of a locally Noetherian scheme is locally connected, since it is covered by
the Noetherian spaces of its affine opens. In particular its connected components are open. For
the same reason its irreducible components form a locally finite family
(`AlgebraicGeometry.Scheme.locallyFinite_closure_genericPoints`), so every point has an open
neighbourhood whose generic points all specialize to it
(`AlgebraicGeometry.Scheme.exists_opens_forall_genericPoints_specializes`), and every irreducible
component of a locally Noetherian scheme has nonempty interior.
Hence a dense open of a locally Noetherian scheme contains the generic point of every irreducible
component (`AlgebraicGeometry.Scheme.Opens.genericPoints_subset_of_dense`), so the points outside it
have codimension at least one
(`AlgebraicGeometry.Scheme.Opens.one_le_coheight_of_notMem`), a nowhere dense
subset contains none of these generic points
(`AlgebraicGeometry.Scheme.disjoint_genericPoints_of_isNowhereDense`), and a
dense open meets every
irreducible component in a dense subset
(`AlgebraicGeometry.Scheme.Opens.closure_inter_eq_of_dense`).

On a locally Noetherian scheme every proper specialization of a locally closed point is closed
(`AlgebraicGeometry.Scheme.isClosed_specialization_of_isClosed_in_open`), and every point
specializes to a closed point
(`AlgebraicGeometry.Scheme.exists_specializes_closedPoint`).
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- The terminal scheme is locally Noetherian since it is the spectrum of the integers. -/
instance isLocallyNoetherian_terminal : IsLocallyNoetherian (Limits.terminal Scheme.{u}) := by
  let t : Spec (.of (ULift.{u} ℤ)) ⟶ Limits.terminal Scheme.{u} := Limits.terminal.from _
  have : IsIso t := Limits.isIso_of_isTerminal specULiftZIsTerminal Limits.terminalIsTerminal t
  exact isLocallyNoetherian_of_isOpenImmersion (inv t)

/-- The ring of functions on an affine open contained in a locally Noetherian open of a scheme is
Noetherian. The scheme need not be locally Noetherian elsewhere. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.isNoetherianRing_of_le {X : Scheme.{u}}
    {U V : X.Opens} [IsLocallyNoetherian U] (hV : IsAffineOpen V) (hVU : V ≤ U) :
    IsNoetherianRing Γ(X, V) :=
  isLocallyNoetherian_Spec.mp
    (isLocallyNoetherian_of_isOpenImmersion (hV.isoSpec.inv ≫ X.homOfLE hVU))

/-- A scheme of finite type over a Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_finiteType {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsNoetherian Y] : IsNoetherian X where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f

/-- A quasi-compact subset of a locally Noetherian scheme is a Noetherian topological space. -/
theorem noetherianSpace_of_isCompact {X : Scheme.{u}} [IsLocallyNoetherian X]
    {Z : Set X} (hZ : IsCompact Z) : TopologicalSpace.NoetherianSpace Z := by
  obtain ⟨W, hZW, hc⟩ := hZ.exists_isCompact_open_superset
  let U : X.Opens := W
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion U.ι
  let : IsNoetherian U := {}
  -- The carrier of the open subscheme is the subtype of points in its underlying open set.
  let : TopologicalSpace.NoetherianSpace (W : Set X) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace U)
  exact (Topology.IsEmbedding.inclusion hZW).isInducing.noetherianSpace

/-- The source of an open immersion into a Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    [IsNoetherian X] : IsNoetherian U :=
  isNoetherian_of_finiteType j

/-- The underlying space of a locally Noetherian scheme is locally connected: every point has
arbitrarily small affine open neighbourhoods, whose underlying spaces are Noetherian and hence
locally connected. -/
instance locallyConnectedSpace_of_isLocallyNoetherian (X : Scheme.{u}) [IsLocallyNoetherian X] :
    LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (x := x)
    (U := ⟨interior U, isOpen_interior⟩) (mem_interior_iff_mem_nhds.mpr hU)
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : TopologicalSpace.NoetherianSpace (W : Set X) := noetherianSpace_of_isAffineOpen W hW
  refine ⟨(↑) '' connectedComponent (⟨x, hxW⟩ : W), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact interior_subset (hWU y.property)
  · exact W.isOpen.isOpenMap_subtypeVal _ isOpen_connectedComponent
  · exact ⟨_, mem_connectedComponent, rfl⟩
  · exact isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn

/-- Every irreducible component of a locally Noetherian scheme has nonempty interior: it meets an
affine open, which is a Noetherian space and so has finitely many irreducible components. -/
theorem nonempty_interior_of_mem_irreducibleComponents {X : Scheme.{u}} [IsLocallyNoetherian X]
    {C : Set X} (hC : C ∈ irreducibleComponents X) : (interior C).Nonempty := by
  obtain ⟨x, hx⟩ := hC.1.nonempty
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : TopologicalSpace.NoetherianSpace (W : Set X) := noetherianSpace_of_isAffineOpen W hW
  exact W.isOpen.nonempty_interior_of_mem_irreducibleComponents
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents hC ⟨x, hx, hxW⟩

end TauCeti.AlgebraicGeometry

open Limits

namespace AlgebraicGeometry.Scheme

universe u

open TopologicalSpace in
/-- On a locally Noetherian scheme, every proper specialization of a point closed in an open
neighbourhood is closed. -/
theorem isClosed_specialization_of_isClosed_in_open {X : Scheme.{u}} [IsLocallyNoetherian X]
    {U : X.Opens} (y : U) (hy : IsClosed ({y} : Set U)) {z : X}
    (hyz : (y : X) ⤳ z) (hzy : z ≠ y) : IsClosed ({z} : Set X) := by
  refine closure_subset_iff_isClosed.mp fun t ht ↦ Set.mem_singleton_iff.mpr ?_
  have hzt := specializes_iff_mem_closure.mpr ht
  let f := X.fromSpecStalk t
  have hrange : Set.range f = {a | a ⤳ t} := range_fromSpecStalk
  obtain ⟨p, hp⟩ := hrange.symm.subset (hyz.trans hzt)
  obtain ⟨q, hq⟩ := hrange.symm.subset hzt
  have hpU : p ∈ f ⁻¹' (U : Set X) := by
    rw [Set.mem_preimage, hp]
    exact y.property
  -- The carrier of the spectrum scheme is the prime spectrum, with the prime-ideal order.
  change PrimeSpectrum (X.presheaf.stalk t) at p q
  have hpq : p < q := lt_of_le_of_ne
    ((PrimeSpectrum.le_iff_specializes _ _).mpr
      (f.isEmbedding.isInducing.specializes_iff.mp (by simpa only [hp, hq] using hyz)))
    (fun e ↦ hzy (hq.symm.trans ((congrArg f e).symm.trans hp)))
  obtain ⟨_, ⟨a, rfl⟩, hpa, ha⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU
      (U.isOpen.preimage f.continuous)
  -- Every prime strictly above p lies outside the basic open, since y is closed in U.
  have hdim := Ideal.krullDimLE_one_quotient_of_forall_lt_mem
    ((PrimeSpectrum.mem_basicOpen a p).mp hpa) fun Q hQ hpQ ↦ by
      by_contra haQ
      let r : PrimeSpectrum (X.presheaf.stalk t) := ⟨Q, hQ⟩
      have hrU : f r ∈ U := ha ((PrimeSpectrum.mem_basicOpen a r).mpr haQ)
      have hyr : y ⤳ (⟨f r, hrU⟩ : U) := (subtype_specializes_iff _ _).mpr (by
        simpa only [hp] using ((PrimeSpectrum.le_iff_specializes p r).mp hpQ.le).map f.continuous)
      have heq : (⟨f r, hrU⟩ : U) = y := hyr.mem_closed hy rfl
      exact hpQ.ne (congrArg PrimeSpectrum.asIdeal
        (f.isEmbedding.injective (hp.trans (congrArg Subtype.val heq).symm)))
  have hqmax : q.asIdeal.IsMaximal :=
    Ideal.isMaximal_of_lt_of_krullDimLE_one (q := p.asIdeal) hpq
  have hqclosed : q = IsLocalRing.closedPoint (X.presheaf.stalk t) :=
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hqmax)
  rw [← hq, hqclosed, fromSpecStalk_closedPoint]

open TopologicalSpace in
/-- Every point of a locally Noetherian scheme specializes to a closed point (Stacks 02IL). -/
@[stacks 02IL]
theorem exists_specializes_closedPoint {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X) :
    ∃ y : X, x ⤳ y ∧ IsClosed ({y} : Set X) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  let xU : U := ⟨x, hxU⟩
  obtain ⟨y, hxy, hy⟩ := isClosed_closure.exists_closed_singleton
    (⟨xU, subset_closure (Set.mem_singleton xU)⟩ : (closure ({xU} : Set U)).Nonempty)
  have hxy' : x ⤳ y.val :=
    (specializes_iff_mem_closure.mpr hxy).map continuous_subtypeVal
  by_cases hyX : IsClosed ({y.val} : Set X)
  · exact ⟨y.val, hxy', hyX⟩
  obtain ⟨z, hyz, hzy⟩ := Set.not_subset.mp (mt closure_subset_iff_isClosed.mp hyX)
  have hyz' := specializes_iff_mem_closure.mpr hyz
  exact ⟨z, hxy'.trans hyz',
    isClosed_specialization_of_isClosed_in_open y hy hyz' (Set.mem_singleton_iff.not.mp hzy)⟩

/-- A scheme locally of finite type over the terminal scheme is locally Noetherian. -/
instance isLocallyNoetherian_of_locallyOfFiniteType_terminal (X : Scheme.{u})
    [LocallyOfFiniteType (terminal.from X)] : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian (terminal.from X)

/-- In a locally Noetherian scheme, a dense open contains the generic point of every irreducible
component. -/
theorem Opens.genericPoints_subset_of_dense {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (hU : Dense (U : Set X)) : genericPoints X ⊆ U :=
  hU.genericPoints_subset_of_nonempty_interior
    (fun _ hx ↦ TauCeti.AlgebraicGeometry.nonempty_interior_of_mem_irreducibleComponents
      (TauCeti.bijOn_closure_singleton_genericPoints.mapsTo hx))
    U.isOpen.stableUnderGeneralization

/-- In a locally Noetherian scheme, a point outside a dense open has codimension at least one. -/
theorem Opens.one_le_coheight_of_notMem {X : Scheme.{u}} [IsLocallyNoetherian X]
    {U : X.Opens} (hU : Dense (U : Set X)) {x : X} (hx : x ∉ U) : 1 ≤ Order.coheight x :=
  Order.one_le_iff_pos.mpr <| Order.coheight_pos.mpr fun hmax ↦
    hx (U.genericPoints_subset_of_dense hU (TauCeti.isMax_iff_mem_genericPoints.mp hmax))

open TopologicalSpace in
/-- The irreducible components of a locally Noetherian scheme, the closures of its generic points,
form a locally finite family: an affine open neighbourhood of a point is a Noetherian space, which
meets only finitely many of them. -/
theorem locallyFinite_closure_genericPoints {X : Scheme.{u}} [IsLocallyNoetherian X] :
    LocallyFinite fun ξ : genericPoints X ↦ closure {ξ.val} := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have hfin : (genericPoints U).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  refine ⟨U, U.isOpen.mem_nhds hxU,
    ((hfin.image Subtype.val).preimage Subtype.val_injective.injOn).subset ?_⟩
  -- The closure of `ξ` meets the open `U` only if `ξ ∈ U`, and then `ξ` is generic in `U`.
  rintro ⟨ξ, hξ⟩ ⟨y, hy, hyU⟩
  have hξU : ξ ∈ U := (specializes_iff_mem_closure.mpr hy).mem_open U.isOpen hyU
  exact ⟨⟨ξ, hξU⟩, (U.isOpen.isOpenEmbedding_subtypeVal.mem_genericPoints_iff _).mp hξ, rfl⟩

/-- A point `x` of a locally Noetherian scheme has an open neighbourhood in which every generic
point of a component of the scheme specializes to `x`. -/
theorem exists_opens_forall_genericPoints_specializes {X : Scheme.{u}} [IsLocallyNoetherian X]
    (x : X) : ∃ W : X.Opens, x ∈ W ∧ ∀ ξ ∈ genericPoints X, ξ ∈ W → ξ ⤳ x := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp <|
    (locallyFinite_closure_genericPoints (X := X)).eventually_subset (fun _ ↦ isClosed_closure) x
  exact ⟨⟨W, hWo⟩, hxW, fun ξ hξ hξW ↦ specializes_iff_mem_closure.mpr <|
    hW ξ hξW (show (⟨ξ, hξ⟩ : genericPoints X) ∈ _ from subset_closure rfl)⟩

/-- In a locally Noetherian scheme, a nowhere dense subset contains no generic point of an
irreducible component, since the closures of these generic points have nonempty interior. -/
theorem disjoint_genericPoints_of_isNowhereDense {X : Scheme.{u}} [IsLocallyNoetherian X]
    {Z : Set X} (hZ : IsNowhereDense Z) : Disjoint Z (genericPoints X) :=
  hZ.disjoint_genericPoints fun _ hx ↦
    TauCeti.AlgebraicGeometry.nonempty_interior_of_mem_irreducibleComponents
      (TauCeti.bijOn_closure_singleton_genericPoints.mapsTo hx)

/-- In a locally Noetherian scheme, a dense open `U` meets every irreducible component `C` in a
dense subset of `C`. -/
theorem Opens.closure_inter_eq_of_dense {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (hU : Dense (U : Set X)) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    closure ((U : Set X) ∩ C) = C := by
  let C' : irreducibleComponents X := ⟨C, hC⟩
  let η := genericPoints.ofComponent C'
  have hηU : (η : X) ∈ U := U.genericPoints_subset_of_dense hU η.property
  refine subset_antisymm ((closure_mono Set.inter_subset_right).trans
    (isClosed_of_mem_irreducibleComponents C hC).closure_subset) ?_
  exact Set.inter_comm C U ▸ subset_closure_inter_of_isPreirreducible_of_isOpen hC.1.2 U.isOpen
    ⟨η, (genericPoints.isGenericPoint_ofComponent C').mem, hηU⟩

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The fibre of a morphism `f : X ⟶ S` over the residue field of a point of `S` is locally
Noetherian whenever `X` is. -/
instance isLocallyNoetherian_fiber {X S : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ S)
    (s : S) : IsLocallyNoetherian (f.fiber s) := by
  change id (IsLocallyNoetherian (f.fiber s)) -- avoid wlog hypotheses confusing the synthesizer
  wlog hS : ∃ R, S = Spec R generalizing X S with H
  · -- Over an affine open `j : Spec R ⟶ S` through `s`, the fibre of `f` is the fibre of its base
    -- change `pullback f j ⟶ Spec R`, whose source is open in `X`.
    obtain ⟨i, t, rfl⟩ := S.affineCover.exists_eq s
    let j := S.affineCover.f i
    have : IsLocallyNoetherian (pullback f j) :=
      isLocallyNoetherian_of_isOpenImmersion (pullback.fst f j)
    have hF : IsLocallyNoetherian ((pullback.snd f j).fiber t) := H (pullback.snd f j) t ⟨_, rfl⟩
    have key {A B : Scheme.{u}} {e : A ⟶ B} (_ : IsIso e) (_ : IsLocallyNoetherian A) :
        IsLocallyNoetherian B :=
      isLocallyNoetherian_of_isOpenImmersion (inv e)
    exact key (isPullback_fiberToSpecResidueField_of_isPullback
      (IsPullback.of_hasPullback f j) t).isIso_fst_of_isIso hF
  wlog hX : ∃ B, X = Spec B generalizing X with H
  · -- The fibre is covered by the fibres of the restrictions of `f` to an affine cover of `X`.
    refine (isLocallyNoetherian_iff_openCover
      (Pullback.openCoverOfLeft X.affineCover f _)).mpr fun i : X.affineCover.I₀ ↦ ?_
    exact H (X.affineCover.f i ≫ f) ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hS
  obtain ⟨B, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have : IsNoetherianRing B := by simpa using ‹IsLocallyNoetherian (Spec B)›
  algebraize [φ.hom]
  have := s.isPrime
  -- The fibre of `Spec B ⟶ Spec R` over `p` is `Spec (κ(p) ⊗[R] B)`.
  exact isLocallyNoetherian_of_isOpenImmersion (Y := Spec (.of (s.asIdeal.Fiber B)))
    (Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R B s)).hom

end AlgebraicGeometry.Scheme.Hom
