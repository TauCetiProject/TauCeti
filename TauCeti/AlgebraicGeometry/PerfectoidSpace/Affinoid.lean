/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Analytic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate
public import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom.Basic
import TauCeti.AlgebraicGeometry.PerfectoidSpace.RationalLocalization

/-!
# Affinoid perfectoid spaces

A pre-adic space is *affinoid perfectoid* if it is isomorphic, in `𝒱^pre`, to the adic spectrum
`Spa(A, A⁺)` (with its presentation-limit structure presheaf) of a Huber pair `(A, A⁺)` in which
`A` is a complete Hausdorff perfectoid Tate ring. No perfectoid base field is fixed, `p` may be
zero, invertible or neither in `A`, and the zero ring is allowed, so the empty adic space is
affinoid perfectoid. The predicate asks for a presentation by a perfectoid ring. It is not defined
as being affinoid and a perfectoid space: an affinoid perfectoid space has both properties, and the
converse is not asserted here.

The predicate is the isomorphism closure of the property of being such a spectrum, as for
`TauCeti.PreAdicSpace.isAffinoid`, so it is closed under isomorphisms by construction. An affinoid
perfectoid space is a Tate affinoid, hence affinoid with every point analytic, and it is an adic
space because perfectoid Tate rings are sheafy
(`TauCeti.Perfectoid.IsPerfectoidTateRing.isSheafyRing`). The global sections of `Spa(A, A⁺)` are
`A` as a topological ring, so an isomorphism of spectra of complete Hausdorff pairs identifies
their coefficient rings; hence the spectrum of a complete Hausdorff Tate pair is affinoid
perfectoid exactly when its ring is perfectoid. Rational subsets of `Spa(A, A⁺)` for perfectoid
`A` are affinoid perfectoid, because completed rational localisations of perfectoid Tate rings are
perfectoid, so the affinoid perfectoid opens of an affinoid perfectoid space form a basis of its
topology.

## Main definitions

* `TauCeti.PerfectoidSpace.isAffinoidPerfectoidModel`: the spectra `Spa(A, A⁺)` of Huber pairs on
  complete Hausdorff perfectoid Tate rings.
* `TauCeti.PerfectoidSpace.isAffinoidPerfectoid`: its isomorphism closure, the affinoid perfectoid
  pre-adic spaces.
* `TauCeti.PreAdicSpace.affinoidPerfectoidOpens`: the opens of a pre-adic space on which it is
  affinoid perfectoid.

## Main results

* `TauCeti.PerfectoidSpace.isAffinoidPerfectoid_presentationLimitPreAdicSpace`: `Spa(A, A⁺)` of a
  perfectoid Tate pair is affinoid perfectoid.
* `TauCeti.PerfectoidSpace.isAffinoidPerfectoid_le_isTateAffinoid`,
  `TauCeti.PerfectoidSpace.isAffinoidPerfectoid_le_isAffinoid`,
  `TauCeti.PerfectoidSpace.isAffinoidPerfectoid_le_isAdic`: affinoid perfectoid spaces are
  Tate affinoid adic spaces.
* `TauCeti.PreAdicSpace.affinoidPerfectoidOpens_subset_tateAffinoidOpens`,
  `TauCeti.PreAdicSpace.affinoidPerfectoidOpens_subset_affinoidOpens`: affinoid perfectoid opens
  are Tate affinoid opens, hence affinoid opens.
* `TauCeti.PerfectoidSpace.isAffinoidPerfectoid.analyticPoints_eq_univ`: every point of an
  affinoid perfectoid space is analytic.
* `TauCeti.PerfectoidSpace.isPerfectoidTateRing_of_isAffinoidPerfectoid`: if the spectrum of a
  complete Hausdorff Tate pair is affinoid perfectoid, its ring is perfectoid.
* `TauCeti.PerfectoidSpace.isAffinoidPerfectoid_ofPair_iff`: the adic spectrum
  `TauCeti.AdicSpace.ofPair` of a sheafy complete Hausdorff Tate pair is affinoid perfectoid exactly
  when its ring is perfectoid.
* `TauCeti.PerfectoidSpace.spaBasicOpen_mem_affinoidPerfectoidOpens`: rational subsets of
  `Spa(A, A⁺)` for perfectoid `A` are affinoid perfectoid.
* `TauCeti.PerfectoidSpace.isAffinoidPerfectoid.isBasis_affinoidPerfectoidOpens`: the affinoid
  perfectoid opens of an affinoid perfectoid space form a basis of its topology.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, Theorem 6.3.
* P. Scholze, *Étale cohomology of diamonds*, Definition 3.19.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 7, Definition 7.1.2
  and Remark 7.1.3.
* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Remark and Definition 8.10 and Proposition 8.25.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.PerfectoidSpace

open Huber Perfectoid PreAdicSpace ValuationSpectrum

universe u

variable (p : ℕ)

/-- The adic spectra `Spa(A, A⁺)` of Huber pairs on complete Hausdorff perfectoid Tate rings,
with their presentation-limit structure presheaves, as an object property of `𝒱^pre`. The
affinoid perfectoid spaces are the objects isomorphic to one of these. The pair of definition is
required to lie in the plus ring, as in the construction of `presentationLimitPreAdicSpace`. -/
def isAffinoidPerfectoidModel : ObjectProperty PreAdicSpace.{u} := fun X ↦
  ∃ (A : Type u) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
    (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A)
    (_ : IsPerfectoidTateRing p A) (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus),
    X = presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP

/-- A pre-adic space is *affinoid perfectoid* if it is isomorphic in `𝒱^pre` to the adic spectrum
`Spa(A, A⁺)` of a Huber pair on a complete Hausdorff perfectoid Tate ring `A`.

The definition is reducible so that the instances of `ObjectProperty.isoClosure`, in particular
closure under isomorphisms, apply to it. -/
abbrev isAffinoidPerfectoid : ObjectProperty PreAdicSpace.{u} :=
  (isAffinoidPerfectoidModel p).isoClosure

end TauCeti.PerfectoidSpace

namespace TauCeti.PreAdicSpace

universe u

/-- The *affinoid perfectoid opens* of a pre-adic space `X`: the opens `U` such that `X`
restricted to `U` is affinoid perfectoid. -/
abbrev affinoidPerfectoidOpens (p : ℕ) (X : PreAdicSpace.{u}) : Set (Opens X) :=
  X.propOpens (PerfectoidSpace.isAffinoidPerfectoid p)

end TauCeti.PreAdicSpace

namespace TauCeti.PerfectoidSpace

open Huber Perfectoid PreAdicSpace ValuationSpectrum

universe u

variable (p : ℕ)

/-- Characterisation of an affinoid perfectoid space by a perfectoid presentation and an
isomorphism in `𝒱^pre`. -/
theorem isAffinoidPerfectoid_iff (X : PreAdicSpace.{u}) : isAffinoidPerfectoid p X ↔
    ∃ (A : Type u) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A)
      (_ : IsPerfectoidTateRing p A) (S : Pair A) (P : PairOfDefinition A)
      (hP : P.ringOfDefinition ≤ S.plus),
      Nonempty (X ≅ presentationLimitPreAdicSpace P S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hP) := by
  rw [isAffinoidPerfectoid, ObjectProperty.prop_isoClosure_iff]
  constructor
  · rintro ⟨Y, ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, S, P, hP, hY⟩, ⟨e⟩⟩
    exact ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, S, P, hP, ⟨e.trans (eqToIso hY)⟩⟩
  · rintro ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, S, P, hP, ⟨e⟩⟩
    exact ⟨_, ⟨A, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, S, P, hP, rfl⟩, ⟨e⟩⟩

/-- **The adic spectrum of a perfectoid Tate pair is affinoid perfectoid.** -/
theorem isAffinoidPerfectoid_presentationLimitPreAdicSpace {A : Type u} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) :
    isAffinoidPerfectoid p
      (presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
        hP) :=
  ObjectProperty.le_isoClosure _ _
    ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, S, P, hP, rfl⟩

/-- **Affinoid perfectoid spaces are Tate affinoids**, since perfectoid Tate rings are Tate
rings. -/
theorem isAffinoidPerfectoid_le_isTateAffinoid :
    isAffinoidPerfectoid.{u} p ≤ isTateAffinoid := by
  rw [isAffinoidPerfectoid, ObjectProperty.isoClosure_le_iff]
  rintro _ ⟨A, _, _, _, _, _, _, _, _, S, P, hP, rfl⟩
  exact isTateAffinoid_presentationLimitPreAdicSpace S P hP

/-- **Affinoid perfectoid spaces are affinoid.** -/
theorem isAffinoidPerfectoid_le_isAffinoid : isAffinoidPerfectoid.{u} p ≤ isAffinoid :=
  fun X hX ↦ (isAffinoidPerfectoid_le_isTateAffinoid p X hX).isAffinoid

/-- **Affinoid perfectoid spaces are adic spaces**: perfectoid Tate rings are sheafy. -/
theorem isAffinoidPerfectoid_le_isAdic [Fact p.Prime] : isAffinoidPerfectoid.{u} p ≤ isAdic := by
  rw [isAffinoidPerfectoid, ObjectProperty.isoClosure_le_iff]
  rintro _ ⟨A, _, _, _, _, _, _, _, _, S, P, hP, rfl⟩
  exact isAdic_presentationLimitPreAdicSpace_of_isSheafyRing P S.isRingOfIntegralElements hP
    (IsPerfectoidTateRing.isSheafyRing p)

variable {p} in
/-- **Every point of an affinoid perfectoid space is analytic**, since it is a Tate affinoid. -/
theorem isAffinoidPerfectoid.analyticPoints_eq_univ {X : PreAdicSpace.{u}}
    (hX : isAffinoidPerfectoid p X) : X.analyticPoints = Set.univ :=
  (isAffinoidPerfectoid_le_isTateAffinoid p X hX).analyticPoints_eq_univ

/-- **The ring of an affinoid perfectoid spectrum is perfectoid.** If the adic spectrum
`Spa(A, A⁺)` of a complete Hausdorff Tate ring `A` is affinoid perfectoid, then `A` is a perfectoid
Tate ring: an isomorphism `Spa(A, A⁺) ≅ Spa(B, B⁺)` induces an isomorphism of topological rings on
global sections, which are `A` and `B`. No sheafiness is assumed. -/
theorem isPerfectoidTateRing_of_isAffinoidPerfectoid {A : Type u} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    (P : PairOfDefinition A) (Aplus : Subring A) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus)
    (h : isAffinoidPerfectoid p (presentationLimitPreAdicSpace P Aplus hAplus hP)) :
    IsPerfectoidTateRing p A := by
  obtain ⟨B, _, _, _, _, _, _, _, _, S, Q, hQ, ⟨e⟩⟩ := (isAffinoidPerfectoid_iff p _).mp h
  exact IsPerfectoidTateRing.of_ringEquiv (p := p)
    (presentationLimitRingEquivOfIso Q S.plus _ hQ P Aplus hAplus hP e)
    (continuous_presentationLimitRingEquivOfIso ..)
    (continuous_presentationLimitRingEquivOfIso_symm ..)

/-- **The spectrum of a complete Hausdorff Tate pair is affinoid perfectoid exactly when its ring
is perfectoid.** -/
@[simp]
theorem isAffinoidPerfectoid_presentationLimitPreAdicSpace_iff {A : Type u} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus) :
    isAffinoidPerfectoid p
        (presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
          hP) ↔
      IsPerfectoidTateRing p A :=
  ⟨isPerfectoidTateRing_of_isAffinoidPerfectoid p P S.plus _ hP,
    fun _ ↦ isAffinoidPerfectoid_presentationLimitPreAdicSpace p S P hP⟩

/-- **The adic spectrum `AdicSpace.ofPair` of a sheafy complete Hausdorff Tate pair is affinoid
perfectoid exactly when its ring is perfectoid.** -/
@[simp]
theorem isAffinoidPerfectoid_ofPair_iff {A : Type u} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    (S : Pair A) (hS : IsSheafyForEveryPresentation S.plus) :
    isAffinoidPerfectoid p (AdicSpace.ofPair S hS).obj ↔ IsPerfectoidTateRing p A := by
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  exact (ObjectProperty.prop_iff_of_iso (isAffinoidPerfectoid p)
    ((ObjectProperty.ι _).mapIso (AdicSpace.ofPairIsoOfPresentation S hS P hP))).trans
    (isAffinoidPerfectoid_presentationLimitPreAdicSpace_iff p S P hP)

/-- **Rational subsets of an affinoid perfectoid spectrum are affinoid perfectoid.** For a
perfectoid Tate pair `(A, A⁺)` and `T` spanning an open ideal, the restriction of `Spa(A, A⁺)` to
the rational subset `R(T / s)` is `Spa(A⟨T / s⟩, A_U⁺)`, and the completed rational localisation
`A⟨T / s⟩` is perfectoid. -/
theorem spaBasicOpen_mem_affinoidPerfectoidOpens [Fact p.Prime] {A : Type u} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) {T : Finset A} {s : A}
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    spaBasicOpen S.plus T s ∈
      (presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem
        hP).affinoidPerfectoidOpens p := by
  refine spaBasicOpen_mem_propOpens P S.plus _ hP (isAffinoidPerfectoid p) hT ?_
  intro _ _ _
  have := P.isTateRing_completion_locTopology_of_isTateRing T s (Localization.Away s)
    (P.hasDenominatorPower_of_isOpen_span T s _ hT)
  have := P.isPerfectoidTateRing_completion_locTopology (p := p) T s (Localization.Away s)
    (P.hasDenominatorPower_of_isOpen_span T s _ hT)
  exact isAffinoidPerfectoid_presentationLimitPreAdicSpace p _ _ _

variable {p} in
/-- **The affinoid perfectoid opens of an affinoid perfectoid space form a basis of its
topology**, since the rational subsets of `Spa(A, A⁺)` do. -/
theorem isAffinoidPerfectoid.isBasis_affinoidPerfectoidOpens [Fact p.Prime]
    {X : PreAdicSpace.{u}} (hX : isAffinoidPerfectoid p X) :
    Opens.IsBasis (X.affinoidPerfectoidOpens p) := by
  obtain ⟨A, _, _, _, _, _, _, _, _, S, P, hP, ⟨e⟩⟩ := (isAffinoidPerfectoid_iff p X).mp hX
  exact isBasis_propOpens_of_iso _ e (isBasis_propOpens_presentationLimitPreAdicSpace P S.plus _ hP
    _ fun hT ↦ spaBasicOpen_mem_affinoidPerfectoidOpens p S P hP hT)

end TauCeti.PerfectoidSpace

namespace TauCeti.PreAdicSpace

universe u

variable (p : ℕ) {X : PreAdicSpace.{u}}

/-- Affinoid perfectoid opens are Tate affinoid opens. -/
theorem affinoidPerfectoidOpens_subset_tateAffinoidOpens :
    X.affinoidPerfectoidOpens p ⊆ X.tateAffinoidOpens :=
  fun _ hU ↦ (mem_propOpens_iff _).mpr
    (PerfectoidSpace.isAffinoidPerfectoid_le_isTateAffinoid p _ ((mem_propOpens_iff _).mp hU))

/-- Affinoid perfectoid opens are affinoid opens. -/
theorem affinoidPerfectoidOpens_subset_affinoidOpens :
    X.affinoidPerfectoidOpens p ⊆ X.affinoidOpens :=
  (affinoidPerfectoidOpens_subset_tateAffinoidOpens p).trans
    tateAffinoidOpens_subset_affinoidOpens

end TauCeti.PreAdicSpace
