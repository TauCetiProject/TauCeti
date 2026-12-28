/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Zariski.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Zariski.LocalDimension

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
import TauCeti.RingTheory.Affinoid.MaximalSpectrum
import TauCeti.RingTheory.Huber.LocalizationTopology.Laurent.Flat
import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
import TauCeti.RingTheory.Huber.LocalizationTopology.WeightedEvaluation
import TauCeti.RingTheory.Huber.Restricted.Noetherian
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Complete
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.ResidueField
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Nowhere dense zero loci in rigid affinoids

`TauCeti.ValuationSpectrum.isNowhereDense_spaZeroLocus_iff` characterizes the nowhere dense
zero loci of a rigid affinoid by avoidance of the minimal primes of its coordinate ring.
Thus, to prove that a zero locus is nowhere dense in the adic topology, it suffices to check
that the corresponding zero locus in the prime spectrum misses the generic point of each
irreducible component.
`TauCeti.ValuationSpectrum.exists_le_minimalPrime_of_nonempty_interior_spaZeroLocus` extracts a
minimal prime containing the defining ideal when the zero locus has nonempty interior.

Two reformulations follow. A zero locus is nowhere dense in `Spa(A, A⁺)` exactly when it is
nowhere dense in `Spec A`
(`TauCeti.ValuationSpectrum.isNowhereDense_spaZeroLocus_iff_isNowhereDense_zeroLocus`). Since
affinoid algebras are noetherian Jacobson rings, avoidance of the minimal primes is also
equivalent to a strict drop of height `ht (m / I) < ht m` at every maximal ideal `m ⊇ I`
(`TauCeti.ValuationSpectrum.isNowhereDense_spaZeroLocus_iff_forall_height_map_quotientMk_lt`):
at the support `m` of each classical point of the zero locus, the local ring `(A ⧸ I)_m` has
smaller Krull dimension than `A_m`. When `A` is an integral domain, its only minimal prime is zero,
so the zero locus of every nonzero ideal is nowhere dense
(`TauCeti.ValuationSpectrum.isNowhereDense_spaZeroLocus_iff_ne_bot`).

The same condition is a strict drop of local dimension at every point of the zero locus, not
only at its classical points. For a surjection `φ : A → B` of affinoid algebras, the zero locus
`V(ker φ)` is nowhere dense exactly when the local dimension of `Spa(B, B°)` at each point `y` is
smaller than that of `Spa(A, A°)` at every point with support `φ⁻¹(supp y)`
(`TauCeti.ValuationSpectrum.isNowhereDense_spaZeroLocus_ker_iff_forall_affinoidLocalDim_lt`).
When `ker φ` is radical, `B` is the coordinate ring of the reduced structure on the zero locus.

The main inputs are `Huber.PairOfDefinition.flat_toCompletionLoc`,
`Ideal.under_mem_minimalPrimes` and `spaVanishingIdeal_spaZeroLocus`, and for the
reformulations `PrimeSpectrum.isNowhereDense_zeroLocus_iff`,
`Ideal.forall_isMaximal_height_map_quotientMk_lt_iff` and
`TauCeti.ValuationSpectrum.affinoidLocalDim_eq_iSup_minimalPrimes_ker`.

See B. Conrad, *Irreducible components of rigid spaces*, §2.1, and B. Bhatt and D. Hansen,
*The six functors for Zariski-constructible sheaves in rigid geometry*, Corollary 2.10.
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

/-- For an affinoid algebra `A` and an open subring `A⁺` of power-bounded elements, the zero locus
of an ideal `I` is nowhere dense in `Spa(A, A⁺)` if and only if the zero locus of `I` is nowhere
dense in `Spec A`. -/
theorem isNowhereDense_spaZeroLocus_iff_isNowhereDense_zeroLocus
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {Aplus : Subring A}
    (hopen : IsOpen (Aplus : Set A)) (hpb : Aplus ≤ powerBoundedSubring A) {I : Ideal A} :
    IsNowhereDense (spaZeroLocus Aplus I) ↔
      IsNowhereDense (PrimeSpectrum.zeroLocus (I : Set A)) := by
  have : IsNoetherianRing A := hA.isNoetherianRing
  rw [isNowhereDense_spaZeroLocus_iff hA hopen hpb,
    PrimeSpectrum.isNowhereDense_zeroLocus_iff (minimalPrimes.finite_of_isNoetherianRing A)]
  simp only [SetLike.coe_subset_coe]

/-- For an affinoid algebra `A` and an open subring `A⁺` of power-bounded elements, the zero locus
of an ideal `I` is nowhere dense in `Spa(A, A⁺)` if and only if quotienting by `I` strictly lowers
the height of every maximal ideal `m ⊇ I`. Here `ht m` is the Krull dimension of the local ring
`A_m` and `ht (m / I)` that of `(A ⧸ I)_m`, and the maximal ideals containing `I` are the supports
of the classical points of the zero locus: the local dimension of the zero locus drops at each of
its classical points. See B. Conrad, *Irreducible components of rigid spaces*, §2.1. -/
theorem isNowhereDense_spaZeroLocus_iff_forall_height_map_quotientMk_lt
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {Aplus : Subring A}
    (hopen : IsOpen (Aplus : Set A)) (hpb : Aplus ≤ powerBoundedSubring A) {I : Ideal A} :
    IsNowhereDense (spaZeroLocus Aplus I) ↔
      ∀ m : Ideal A, m.IsMaximal → I ≤ m → (m.map (Ideal.Quotient.mk I)).height < m.height := by
  have : ContinuousSMul K A := continuousSMul_of_algebraMap _ _ hA.continuous
  have : IsNoetherianRing A := hA.isNoetherianRing
  have : IsJacobsonRing A :=
    ((isAffinoidAlgebra_iff K A).mpr hA.exists_surjective_algHom).isJacobsonRing
  rw [isNowhereDense_spaZeroLocus_iff hA hopen hpb,
    Ideal.forall_isMaximal_height_map_quotientMk_lt_iff]

/-- For an affinoid algebra `A` that is an integral domain and an open subring `A⁺` of
power-bounded elements, the zero locus of every nonzero ideal is nowhere dense in `Spa(A, A⁺)`.
Thus a zero locus with nonempty interior, for instance one containing a nonempty rational subset,
is the zero locus of the zero ideal, that is, all of `Spa(A, A⁺)`. -/
theorem isNowhereDense_spaZeroLocus_iff_ne_bot [IsDomain A]
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {Aplus : Subring A}
    (hopen : IsOpen (Aplus : Set A)) (hpb : Aplus ≤ powerBoundedSubring A) {I : Ideal A} :
    IsNowhereDense (spaZeroLocus Aplus I) ↔ I ≠ ⊥ := by
  simp [isNowhereDense_spaZeroLocus_iff hA hopen hpb, IsDomain.minimalPrimes_eq_singleton_bot]

section LocalDimension

variable {B : Type*} [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B] [Algebra K B]
  {φ : A →+* B}

/-- **Local dimension drops on a nowhere dense zero locus.** Let `φ : A → B` be a surjection of
affinoid algebras, so that `Spa(B, B°)` is the Zariski closed subset `V(ker φ)` of `Spa(A, A°)`.
If `V(ker φ)` is nowhere dense, then at every `y ∈ Spa(B, B°)` lying over `x ∈ Spa(A, A°)`, in the
sense that `φ⁻¹(supp y) ≤ supp x`, the local dimension of `Spa(B, B°)` at `y` is smaller than that
of `Spa(A, A°)` at `x`. See B. Bhatt and D. Hansen, *The six functors for Zariski-constructible
sheaves in rigid geometry*, Corollary 2.10. -/
theorem affinoidLocalDim_lt_of_isNowhereDense (hA : IsTopologicallyFiniteType (algebraMap K A))
    (hB : IsTopologicallyFiniteType (algebraMap K B)) (hφ : Function.Surjective φ)
    (hZ : IsNowhereDense (spaZeroLocus (powerBoundedSubring A) (RingHom.ker φ)))
    {x : spa (powerBoundedSubring A)} {y : spa (powerBoundedSubring B)}
    (hxy : y.val.supp.comap φ ≤ x.val.supp) :
    affinoidLocalDim hB y < affinoidLocalDim hA x := by
  have : IsTateRing A := hA.isTateRing
  have : IsNoetherianRing A := hA.isNoetherianRing
  have hI := (isNowhereDense_spaZeroLocus_iff hA (isOpen_powerBoundedSubring A) le_rfl).mp hZ
  -- The local dimension at `y` is attained on a prime `P` minimal over `ker φ`.
  let S := {P ∈ (RingHom.ker φ).minimalPrimes | P ≤ y.val.supp.comap φ}
  have hS : S.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A _).subset (sep_subset _ _)
  have hne : S.Nonempty := by
    obtain ⟨P, hP, hPy⟩ := Ideal.exists_minimalPrimes_le (I := RingHom.ker φ)
      (J := y.val.supp.comap φ) (Ideal.comap_mono bot_le)
    exact ⟨P, hP, hPy⟩
  obtain ⟨P, hP, heq⟩ := hne.ciSup_mem_image (f := fun P ↦ ringKrullDim (A ⧸ P)) hS
  suffices (affinoidLocalDim hB y : WithBot ℕ∞) + 1 ≤ affinoidLocalDim hA x by
    exact_mod_cast this
  rw [affinoidLocalDim_eq_iSup_minimalPrimes_ker hB hφ, ← heq, affinoidLocalDim_eq_iSup]
  -- `P` contains a minimal prime `p` of `A`, strictly since `ker φ ≤ P` and `ker φ ≰ p`.
  have := hP.1.1.1
  obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le (J := P) bot_le
  have := hp.1.1
  have hlt : p < P := lt_of_le_of_ne hpP fun h ↦ hI p hp (h ▸ hP.1.1.2)
  exact (ringKrullDim_quotient_add_one_le_of_lt hlt).trans
    (le_iSup₂_of_le p ⟨hp, hpP.trans (hP.2.trans hxy)⟩ le_rfl)

/-- **The local-dimension criterion for nowhere density.** Let `φ : A → B` be a surjection of
affinoid algebras, so that `Spa(B, B°)` is the Zariski closed subset `Z = V(ker φ)` of
`Spa(A, A°)`; when `ker φ` is radical, `B` is the coordinate ring of the reduced structure on `Z`.
Then `Z` is nowhere dense in `Spa(A, A°)` if and only if the local dimension of `Spa(B, B°)` at
`y` is smaller than that of `Spa(A, A°)` at `x` whenever `y ∈ Spa(B, B°)` lies over
`x ∈ Spa(A, A°)`, in the sense that `φ⁻¹(supp y) = supp x`.
See B. Conrad, *Irreducible components of rigid spaces*, §2.1, and B. Bhatt and D. Hansen,
*The six functors for Zariski-constructible sheaves in rigid geometry*, Corollary 2.10. -/
theorem isNowhereDense_spaZeroLocus_ker_iff_forall_affinoidLocalDim_lt
    (hA : IsTopologicallyFiniteType (algebraMap K A))
    (hB : IsTopologicallyFiniteType (algebraMap K B)) (hφ : Function.Surjective φ) :
    IsNowhereDense (spaZeroLocus (powerBoundedSubring A) (RingHom.ker φ)) ↔
      ∀ (x : spa (powerBoundedSubring A)) (y : spa (powerBoundedSubring B)),
        y.val.supp.comap φ = x.val.supp → affinoidLocalDim hB y < affinoidLocalDim hA x := by
  refine ⟨fun hZ x y hxy ↦ affinoidLocalDim_lt_of_isNowhereDense hA hB hφ hZ hxy.le, fun h ↦ ?_⟩
  have : IsTateRing A := hA.isTateRing
  have : IsNoetherianRing A := hA.isNoetherianRing
  have : IsJacobsonRing A :=
    ((isAffinoidAlgebra_iff K A).mpr hA.exists_surjective_algHom).isJacobsonRing
  have : ContinuousSMul K A := continuousSMul_of_algebraMap _ _ hA.continuous
  have : ContinuousSMul K B := continuousSMul_of_algebraMap _ _ hB.continuous
  refine (isNowhereDense_spaZeroLocus_iff hA (isOpen_powerBoundedSubring A) le_rfl).mpr
    fun q hq hkq ↦ ?_
  -- A maximal ideal `m ⊇ q` of `A` whose height is not lowered modulo `ker φ` gives a
  -- classical point of `Z` at which the local dimension does not drop.
  obtain ⟨m, hm, hqm, heq⟩ := Ideal.exists_isMaximal_height_map_quotientMk_eq hq hkq
  have hcomap : (m.map φ).comap φ = m := by
    rw [Ideal.comap_map_of_surjective φ hφ, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr (hkq.trans hqm)]
  have hm' : (m.map φ).IsMaximal :=
    (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hm).resolve_left fun htop ↦
      hm.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hlt := h (maximalSpectrumToSpa K hA ⟨m, hm⟩) (maximalSpectrumToSpa K hB ⟨m.map φ, hm'⟩)
    (by rw [supp_maximalSpectrumToSpa, supp_maximalSpectrumToSpa, hcomap])
  have hheight : (m.map φ).height = (m.map (Ideal.Quotient.mk (RingHom.ker φ))).height := by
    let e := RingHom.quotientKerEquivOfSurjective hφ
    have he : (e : A ⧸ RingHom.ker φ →+* B).comp (Ideal.Quotient.mk (RingHom.ker φ)) = φ :=
      RingHom.ext fun a ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hφ a
    rw [← RingEquiv.height_map e, Ideal.map_map, he]
  have hlt' : ((m.map φ).height : WithBot ℕ∞) < m.height :=
    (affinoidLocalDim_maximalSpectrumToSpa hB ⟨_, hm'⟩).symm.trans_lt
      ((Nat.cast_lt.mpr hlt).trans_eq (affinoidLocalDim_maximalSpectrumToSpa hA ⟨m, hm⟩))
  exact (WithBot.coe_lt_coe.mp hlt').ne (hheight.trans heq)

end LocalDimension

end TauCeti.ValuationSpectrum
