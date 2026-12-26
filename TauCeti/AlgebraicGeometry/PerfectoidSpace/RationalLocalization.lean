/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.PresentationIndependence
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
import TauCeti.AlgebraicGeometry.PerfectoidSpace.SpaTilt
import TauCeti.RingTheory.Perfectoid.RationalLocalization.Basic
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom

/-!
# Rational localizations of perfectoid Tate rings

Every completed rational localization `B⟨T / s⟩` of a perfectoid Tate ring `B` is a perfectoid Tate
ring. No perfectoid base field is assumed, and `p` may be zero, invertible or neither in `B`. In
particular `B` is stably uniform, hence sheafy.

The rational subset `R(T / s)` can be presented by sharps, for which the result is
`TauCeti.Huber.PairOfDefinition.isPerfectoidTateRing_completion_locTopology_image_coeff_zero`, and
the completed localization depends only on the rational subset.

## Main results

* `TauCeti.Huber.PairOfDefinition.isPerfectoidTateRing_completion_locTopology_of_isOpen_span`:
  `B⟨T / s⟩` is a perfectoid Tate ring, for a finite set `T` generating an open ideal of a
  perfectoid Tate ring `B`.
* `TauCeti.Perfectoid.IsPerfectoidTateRing.isStablyUniform`: a perfectoid Tate ring is stably
  uniform.
* `TauCeti.Perfectoid.IsPerfectoidTateRing.isSheafyRing`: a perfectoid Tate ring is sheafy.

## References

* P. Scholze, *Perfectoid spaces*, Theorem 6.3.
* K. Buzzard, A. Verberkmoes, *Stably uniform affinoids are sheafy*, Theorem 7.
* P. Scholze, *Étale cohomology of diamonds*, Theorem 3.18.
* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*, Theorem 3.3.18.
-/

public section

open TauCeti.Huber TauCeti.Perfectoid TauCeti.PerfectoidSpace TauCeti.ValuationSpectrum
  UniformSpace

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]

/-- **Every rational localization of a perfectoid Tate ring is perfectoid** (Scholze, *Perfectoid
spaces*, Theorem 6.3; *Étale cohomology of diamonds*, Theorem 3.18): if the finite set `T` generates
an open ideal of a perfectoid Tate ring `B`, then `B⟨T / s⟩` is a perfectoid Tate ring. -/
theorem TauCeti.Huber.PairOfDefinition.isPerfectoidTateRing_completion_locTopology_of_isOpen_span
    [IsPerfectoidTateRing p B] (P : PairOfDefinition B) (T : Finset B) (s : B)
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) (hT : IsOpen (Ideal.span (T : Set B) : Set B)) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    letI := P.isTateRing_completion_locTopology_of_isTateRing T s S hden
    IsPerfectoidTateRing p (Completion S) := by
  classical
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T s S hden
  have _ := IsPerfectoidTateRing.isUniform p (R := B)
  have _ : Fact (IsTopologicallyNilpotent (p : B)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  have _ := RingHom.isTateRing_uniformTilt (p := p) (RingHom.id B) continuous_id
  let P₀ := Pair.powerBounded B
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  -- present the rational subset by sharps
  obtain ⟨T', g, N, -, -, -, hR⟩ :=
    exists_spaTilt_preimage_rationalSubset_eq P₀ hϖ s hT
  rw [spaTilt_preimage_rationalSubset] at hR
  set U := insert (ϖ ^ N) T'
  have hUu : ∃ f ∈ U, IsUnit f := ⟨_, Finset.mem_insert_self _ _, hϖ.isUnit.pow N⟩
  have hUspan : Ideal.span (U : Set (uniformTilt p B)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_insert_self _ _)) (hϖ.isUnit.pow N)
  let S' := Localization.Away (uniformTilt.coeff p B 0 g)
  have hden' : P.HasDenominatorPower (U.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S' :=
    P.hasDenominatorPower_of_isOpen_span _ _ _
      (Finset.isOpen_span_image_uniformTilt_coeff_zero_of_exists_isUnit U hUu)
  have hRe : rationalSubset P₀.plus (U.image (uniformTilt.coeff p B 0))
      (uniformTilt.coeff p B 0 g) =
      rationalSubset P₀.plus T s := by
    have h := Subtype.preimage_coe_eq_preimage_coe_iff.mp hR
    rwa [Set.inter_eq_right.mpr (rationalSubset_subset_spa _ _ _),
      Set.inter_eq_right.mpr (rationalSubset_subset_spa _ _ _)] at h
  let _ := P.locUniformSpace _ _ S' hden'
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S' hden'
  have _ := P.isTopologicalRing_locUniformSpace _ _ S' hden'
  have _ := P.isTateRing_completion_locTopology_of_isTateRing _ _ S' hden'
  have h := P.isPerfectoidTateRing_completion_locTopology_image_coeff_zero (p := p) S' hden'
    hUspan
  have hpl : ∀ ⦃a⦄, a ∈ P₀.plus → IsPowerBounded a := fun _ ha ↦
    P₀.isRingOfIntegralElements.isPowerBounded_of_mem ha
  exact .of_ringEquiv (presentationRingEquivOfEq P P₀.plus hpl _ _ S' hden' T s S hden hRe)
    (continuous_presentationRingEquivOfEq P P₀.plus hpl _ _ S' hden' T s S hden hRe)
    (continuous_presentationRingEquivOfEq_symm P P₀.plus hpl _ _ S' hden' T s S hden hRe)

variable (p) in
/-- **A perfectoid Tate ring is stably uniform**: all its rational localizations are uniform. -/
theorem TauCeti.Perfectoid.IsPerfectoidTateRing.isStablyUniform [IsPerfectoidTateRing p B] :
    IsStablyUniform B where
  isUniform_rationalLocalization P T s hT := by
    let hden := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) hT
    let _ := P.locUniformSpace T s (Localization.Away s) hden
    have _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
    have _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
    have _ := P.isTateRing_completion_locTopology_of_isTateRing T s (Localization.Away s) hden
    have _ := P.isPerfectoidTateRing_completion_locTopology_of_isOpen_span (p := p) T s
      (Localization.Away s) hden hT
    exact IsPerfectoidTateRing.isUniform p

variable (p) in
/-- **A perfectoid Tate ring is sheafy** (Scholze, *Perfectoid spaces*, Theorem 6.3), by the
stable uniformity criterion of Buzzard and Verberkmoes. -/
theorem TauCeti.Perfectoid.IsPerfectoidTateRing.isSheafyRing [IsPerfectoidTateRing p B] :
    IsSheafyRing B :=
  have := IsPerfectoidTateRing.isStablyUniform p (B := B)
  isSheafyRing_of_isStablyUniform
