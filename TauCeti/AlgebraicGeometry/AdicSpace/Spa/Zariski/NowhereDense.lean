/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Zariski.Basic

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
import TauCeti.RingTheory.Huber.LocalizationTopology.Laurent.Flat
import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
import TauCeti.RingTheory.Huber.LocalizationTopology.WeightedEvaluation
import TauCeti.RingTheory.Huber.Restricted.Noetherian
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Complete
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite

/-!
# Nowhere dense zero loci in rigid affinoids

`TauCeti.ValuationSpectrum.isNowhereDense_spaZeroLocus_iff` characterizes the nowhere dense
zero loci of a rigid affinoid by avoidance of the minimal primes of its coordinate ring.
Thus, to prove that a zero locus is nowhere dense in the adic topology, it suffices to check
that the corresponding zero locus in the prime spectrum misses the generic point of each
irreducible component.
`TauCeti.ValuationSpectrum.exists_le_minimalPrime_of_nonempty_interior_spaZeroLocus` extracts a
minimal prime containing the defining ideal when the zero locus has nonempty interior.

The main inputs are `Huber.PairOfDefinition.flat_toCompletionLoc`,
`Ideal.under_mem_minimalPrimes` and `spaVanishingIdeal_spaZeroLocus`.

See B. Conrad, *Irreducible components of rigid spaces*, §2.1.
-/

public section

namespace TauCeti.ValuationSpectrum

open Set Topology Huber
open Huber.PairOfDefinition

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [Algebra K A]

/-- If the zero locus of an ideal in `Spa(A, A⁺)` has nonempty adic interior,
the ideal is contained in a minimal prime of the coordinate ring, provided `A` is affinoid
and `A⁺` is an open subring of power-bounded elements.
See B. Conrad, *Irreducible components of rigid spaces*, §2.1. -/
theorem exists_le_minimalPrime_of_nonempty_interior_spaZeroLocus
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {Aplus : Subring A}
    (hopen : IsOpen (Aplus : Set A)) (hpb : Aplus ≤ powerBoundedSubring A) {I : Ideal A}
    (h : (interior (spaZeroLocus Aplus I)).Nonempty) :
    ∃ p ∈ minimalPrimes A, I ≤ p := by
  have : IsTateRing A := hA.isTateRing
  let := IsTopologicalAddGroup.rightUniformSpace A
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace A := hA.completeSpace
  have : T2Space A := hA.t2Space
  have : IsStronglyNoetherian A := hA.isStronglyNoetherian
  obtain ⟨x, hx⟩ := h
  obtain ⟨V, hV, hxV, hVsub⟩ :=
    (isTopologicalBasis_spaRationalFamily Aplus).exists_subset_of_mem_open hx isOpen_interior
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hV
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le hopen
  have hd := P.hasDenominatorPower_of_isOpen_span (T : Set A) s (Localization.Away s) hT
  let B := ratLoc P T s hd
  have hf : algebraMap A B = P.toCompletionLoc T s (Localization.Away s) hd :=
    algebraMap_ratLoc P T s hd
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp
    (hf.symm ▸ P.flat_toCompletionLoc T s (Localization.Away s) hd)
  let algKB : Algebra K B := ((algebraMap A B).comp (algebraMap K A)).toAlgebra
  have hspan := Ideal.isOpen_of_isOpen_subideal
    (Ideal.span_mono (subset_insert s (T : Set A))) hT
  have hB : IsTopologicallyFiniteType (algebraMap K B) :=
    (hf.symm ▸ P.isTopologicallyFiniteType_toCompletionLoc T s (Localization.Away s) hd
      hspan).comp hA
  have : @ContinuousSMul K B algKB.toSMul _ _ :=
    continuousSMul_of_algebraMap _ _ hB.continuous
  let Bplus := completedPlusSubring P Aplus T s (Localization.Away s) hd
  let e := spaCompletedLocalizationHomeomorph P Aplus hP T s (Localization.Away s) hd
  have hBplus : Bplus ≤ powerBoundedSubring B :=
    completedPlusSubring_le_powerBoundedSubring P Aplus
      (fun {_} ha ↦ mem_powerBoundedSubring.mp (hpb ha)) T s (Localization.Away s) hd
  have hpull : (Subtype.val ∘ e) ⁻¹' spaZeroLocus Aplus I =
      spaZeroLocus Bplus (I.map (algebraMap A B)) := by
    rw [val_comp_spaCompletedLocalizationHomeomorph P Aplus hP T s (Localization.Away s) hd, hf]
    have hpre := spaComap_preimage_spaZeroLocus Aplus _ (P.continuous_toCompletionLoc T s _ hd)
      Bplus (fun _ ha ↦ P.toCompletionLoc_mem_completedPlusSubring Aplus T s _ hd ha) I
    rw [← hpre]
    congr 1
    funext z
    exact Subtype.ext ((spaComapLoc_val P Aplus T s _ hd z).trans (spaComap_val _ _ _ _ _ z).symm)
  -- Vanishing on the rational open forces the extended ideal into the nilradical.
  have hmap : I.map (algebraMap A B) ≤ (⊥ : Ideal B).radical := by
    apply (spaZeroLocus_subset_spaZeroLocus_iff hB ⊥ _).mp
    intro y _
    let z : spa Bplus := ⟨y.val, spa_antitone hBplus y.property⟩
    have hz : z ∈ (Subtype.val ∘ e) ⁻¹' spaZeroLocus Aplus I := by
      exact mem_preimage.mpr (interior_subset (hVsub (e z).property))
    rw [hpull] at hz
    exact (mem_spaZeroLocus _).mpr ((mem_spaZeroLocus Bplus).mp hz)
  obtain ⟨q, hq, _⟩ := Ideal.exists_minimalPrimes_le (J := (e.symm ⟨x, hxV⟩).val.supp) bot_le
  refine ⟨q.under A, Ideal.under_mem_minimalPrimes hq, ?_⟩
  exact Ideal.map_le_iff_le_comap.mp (hmap.trans (hq.1.1.radical_le_iff.mpr bot_le))

/-- For an affinoid algebra `A` and an open subring `A⁺` of power-bounded elements,
the zero locus of an ideal in `Spa(A, A⁺)` is nowhere dense in the adic topology
if and only if the ideal is contained in no minimal prime of `A`.
See B. Conrad, *Irreducible components of rigid spaces*, §2.1. -/
theorem isNowhereDense_spaZeroLocus_iff
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {Aplus : Subring A}
    (hopen : IsOpen (Aplus : Set A)) (hpb : Aplus ≤ powerBoundedSubring A) {I : Ideal A} :
    IsNowhereDense (spaZeroLocus Aplus I) ↔
      ∀ p ∈ minimalPrimes A, ¬ I ≤ p := by
  classical
  have : ContinuousSMul K A := continuousSMul_of_algebraMap _ _ hA.continuous
  have : IsNoetherianRing A := hA.isNoetherianRing
  have hclosed : @IsClosed _ (spaZariskiTopology Aplus) (spaZeroLocus Aplus I) :=
    (isClosed_spaZariskiTopology_iff _).mpr ⟨I, rfl⟩
  rw [(hclosed.mono (le_spaZariskiTopology _)).isNowhereDense_iff]
  refine ⟨?_, fun h ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · intro h p hp hIp
    obtain ⟨g, hgp, hg⟩ :=
      Ideal.exists_notMem_forall_le_of_mem_minimalPrimes ⊥
        (minimalPrimes.finite_of_isNoetherianRing A) hp
    let U := {x : spa Aplus | g ∉ x.val.supp}
    have hU : IsOpen U := isOpen_setOf_notMem_supp _ _
    have hsub : U ⊆ spaZeroLocus Aplus I :=
      fun x hx ↦ (mem_spaZeroLocus _).mpr (hIp.trans (hg _ inferInstance bot_le hx))
    have hUempty : U = ∅ := eq_empty_of_subset_empty (h ▸ interior_maximal hsub hU)
    have hgzero : g ∈ spaVanishingIdeal (powerBoundedSubring A) univ :=
      (mem_spaVanishingIdeal _).mpr fun x _ ↦ by
        let z : spa Aplus := ⟨x.val, spa_antitone hpb x.property⟩
        exact not_not.mp fun (hz : z ∈ U) ↦ notMem_empty z (hUempty ▸ hz)
    rw [← spaZeroLocus_bot, spaVanishingIdeal_spaZeroLocus hA] at hgzero
    exact hgp (hp.1.1.radical_le_iff.mpr bot_le hgzero)
  · obtain ⟨p, hp, hIp⟩ :=
      exists_le_minimalPrime_of_nonempty_interior_spaZeroLocus hA hopen hpb ⟨x, hx⟩
    exact h p hp hIp

end TauCeti.ValuationSpectrum
