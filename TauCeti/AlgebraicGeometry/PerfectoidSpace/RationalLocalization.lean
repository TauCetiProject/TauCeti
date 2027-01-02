/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Perfectoid.Sousperfectoid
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

Stable uniformity descends along linear retractions, so a sousperfectoid ring is stably uniform and
sheafy as well.

## Main results

* `TauCeti.Huber.PairOfDefinition.isPerfectoidTateRing_completion_locTopology`:
  `B⟨T / s⟩` is a perfectoid Tate ring, under the denominator-power hypothesis.
* `TauCeti.Perfectoid.IsPerfectoidTateRing.isStablyUniform`: a perfectoid Tate ring is stably
  uniform.
* `TauCeti.Perfectoid.IsPerfectoidTateRing.isSheafyRing`: a perfectoid Tate ring is sheafy.
* `TauCeti.Huber.IsSousperfectoid.isStablyUniform`, `TauCeti.Huber.IsSousperfectoid.isSheafyRing`:
  a sousperfectoid ring is stably uniform and sheafy.

## References

* P. Scholze, *Perfectoid spaces*, Theorem 6.3.
* K. Buzzard, A. Verberkmoes, *Stably uniform affinoids are sheafy*, Theorem 7.
* P. Scholze, *Étale cohomology of diamonds*, Theorem 3.18.
* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*, Theorem 3.3.18.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Section 6.3, for
  sousperfectoid rings.
* D. Hansen, K. S. Kedlaya, *Sheafiness criteria for Huber rings*, Section 7.
-/

public section

open TauCeti.Huber TauCeti.Perfectoid TauCeti.PerfectoidSpace TauCeti.ValuationSpectrum
  UniformSpace

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]

/-- Compare the completed localization with a presentation by sharps. The uniformity on
the localization is a variable so that a different presentation can supply it. -/
private theorem isPerfectoidTateRing_completion_of_isOpen_span
    [IsPerfectoidTateRing p B] (P : PairOfDefinition B) (V : Finset B) (s : B)
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away s S]
    (hdenV : P.HasDenominatorPower V s S) (hT : IsOpen (Ideal.span (V : Set B) : Set B))
    [uS : UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing (Completion S)]
    (hS : uS = P.locUniformSpace V s S hdenV) : IsPerfectoidTateRing p (Completion S) := by
  classical
  subst hS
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
  let S' := Localization.Away (uniformTilt.coeff p B 0 g)
  have hden' : P.HasDenominatorPower (U.image (uniformTilt.coeff p B 0) : Finset B)
      (uniformTilt.coeff p B 0 g) S' :=
    P.hasDenominatorPower_of_isOpen_span _ _ _
      (Finset.isOpen_span_image_uniformTilt_coeff_zero_of_exists_isUnit U hUu)
  have hRe : rationalSubset P₀.plus (U.image (uniformTilt.coeff p B 0))
      (uniformTilt.coeff p B 0 g) =
      rationalSubset P₀.plus V s := by
    have h := Subtype.preimage_coe_eq_preimage_coe_iff.mp hR
    rwa [Set.inter_eq_right.mpr (rationalSubset_subset_spa _ _ _),
      Set.inter_eq_right.mpr (rationalSubset_subset_spa _ _ _)] at h
  let _ := P.locUniformSpace _ _ S' hden'
  have _ := P.isUniformAddGroup_locUniformSpace _ _ S' hden'
  have _ := P.isTopologicalRing_locUniformSpace _ _ S' hden'
  have _ := P.isTateRing_completion_locTopology_of_isTateRing _ _ S' hden'
  have h := P.isPerfectoidTateRing_completion_locTopology_image_coeff_zero (p := p) S' hden'
  have hpl : ∀ ⦃a⦄, a ∈ P₀.plus → IsPowerBounded a := fun _ ha ↦
    P₀.isRingOfIntegralElements.isPowerBounded_of_mem ha
  exact .of_ringEquiv (presentationRingEquivOfEq P P₀.plus hpl _ _ S' hden' V s S hdenV hRe)
    (continuous_presentationRingEquivOfEq P P₀.plus hpl _ _ S' hden' V s S hdenV hRe)
    (continuous_presentationRingEquivOfEq_symm P P₀.plus hpl _ _ S' hden' V s S hdenV hRe)

/-- **Every rational localization of a perfectoid Tate ring is perfectoid** (Scholze, *Perfectoid
spaces*, Theorem 6.3; *Étale cohomology of diamonds*, Theorem 3.18): if the denominator-power
hypothesis holds, then `B⟨T / s⟩` is a perfectoid Tate ring. -/
theorem TauCeti.Huber.PairOfDefinition.isPerfectoidTateRing_completion_locTopology
    [IsPerfectoidTateRing p B] (P : PairOfDefinition B) (T : Finset B) (s : B)
    (S : Type*) [CommRing S] [Algebra B S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) :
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
  -- Adjoin a unit whose fraction already belongs to the ring of definition.
  obtain ⟨u, hu⟩ := hden.exists_unit_divBy_mem_locSubring
  let V := insert (u : B) T
  have hV : Ideal.span (V : Set B) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Finset.mem_insert_self _ _)) u.isUnit
  have hT : IsOpen (Ideal.span (V : Set B) : Set B) := by rw [hV]; exact isOpen_univ
  have hdenV : P.HasDenominatorPower V s S := hden.mono (Finset.subset_insert _ _)
  have hsub : P.locSubring V s S = P.locSubring T s S := by
    rw [Finset.coe_insert]
    exact P.locSubring_insert_eq_of_divBy_mem s S hu
  exact isPerfectoidTateRing_completion_of_isOpen_span P V s S hdenV hT
    (P.locUniformSpace_congr T V s s S hden hdenV hsub).symm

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
    have _ := P.isPerfectoidTateRing_completion_locTopology (p := p) T s
      (Localization.Away s) hden
    exact IsPerfectoidTateRing.isUniform p

variable (p) in
/-- **A perfectoid Tate ring is sheafy** (Scholze, *Perfectoid spaces*, Theorem 6.3), by the
stable uniformity criterion of Buzzard and Verberkmoes. -/
theorem TauCeti.Perfectoid.IsPerfectoidTateRing.isSheafyRing [IsPerfectoidTateRing p B] :
    IsSheafyRing B :=
  have := IsPerfectoidTateRing.isStablyUniform p (B := B)
  isSheafyRing_of_isStablyUniform

namespace TauCeti.Huber.IsSousperfectoid

universe u

variable (p) {R : Type u} [CommRing R]

/-- **Sousperfectoid rings are stably uniform** (Scholze–Weinstein, Section 6.3): stable
uniformity descends from a perfectoid frame along its retraction. -/
theorem isStablyUniform [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [IsSousperfectoid p R] : IsStablyUniform R := by
  obtain ⟨F⟩ := nonempty_perfectoidFrame (p := p) (R := R)
  have := IsPerfectoidTateRing.isStablyUniform p (B := F.Rt)
  exact .of_leftInverse F.ι F.continuous_ι F.σ F.continuous_σ F.σ_mul F.σ_ι

/-- **Sousperfectoid rings are sheafy** (Scholze–Weinstein, Section 6.3), by the stable
uniformity criterion of Buzzard and Verberkmoes. -/
theorem isSheafyRing [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsHuberRing R]
    [IsSousperfectoid p R] : IsSheafyRing R := by
  have := isTateRing (p := p) (R := R)
  have := isStablyUniform p (R := R)
  exact isSheafyRing_of_isStablyUniform

end TauCeti.Huber.IsSousperfectoid
