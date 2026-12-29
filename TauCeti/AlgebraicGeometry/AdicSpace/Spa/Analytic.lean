/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Huber.AdicHom.Basic
import TauCeti.RingTheory.Huber.AdicHom.Localization
public import TauCeti.RingTheory.Huber.Continuous.Coarsen
import TauCeti.RingTheory.Huber.Continuous.PowerBounded
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
public import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
public import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Microbial
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization
public import TauCeti.RingTheory.Valuation.Microbial

/-!
# Analytic points and the analytic locus of `Spa(A, A⁺)`

**Wedhorn, *Adic Spaces* (arXiv:1910.05934v1), Definition 7.39, Remark 7.40(1), (2), (3), (5),
Remark 7.42(2), and Lemma 7.46(1).**

This file formalizes the analytic locus of the adic spectrum `Spa(A, A⁺)`.

## Main definitions

* `TauCeti.ValuationSpectrum.IsAnalyticPoint` : extends Wedhorn's analytic-point predicate from
  `Cont A` to `Spv A`; on continuous points it is Definition 7.39.
* `TauCeti.ValuationSpectrum.spaAnalytic` : **Wedhorn's `Spa(A, A⁺)ᵃ`**, the analytic locus of
  `Spa(A, A⁺)` as a `Set (Spv A)`.
* `TauCeti.ValuationSpectrum.spaAnalytic_def` : the analytic locus as a set intersection.

## Main results

* `TauCeti.ValuationSpectrum.notMem_range_trivialSection_of_supp_eq` : a continuous point with
  the support of an analytic point is not a trivial valuation.
* `TauCeti.ValuationSpectrum.isAnalyticPoint_of_isTateRing` : over a Tate ring every point of
  `Spv A` (and hence `Spa(A, A⁺)`) is analytic.
* `TauCeti.ValuationSpectrum.spaAnalytic_eq_spa_of_isTateRing` : **Wedhorn Remark 7.40(3)**,
  for a Tate ring `A`, the analytic locus is the entire adic spectrum.
* `TauCeti.ValuationSpectrum.isAnalyticPoint_iff_not_le_supp_of_isAdic` : in an `I`-adic ring a
  point is analytic exactly when its support does not contain `I`.
* `TauCeti.ValuationSpectrum.isAnalyticPoint_iff_exists_isTopologicallyNilpotent_notMem_supp` :
  **Wedhorn Remark 7.40(1)**, over a Huber ring a point is analytic exactly when some
  topologically nilpotent element is outside its support.
* `TauCeti.ValuationSpectrum.IsContinuous.supp_eq_of_specializes` : generizations of analytic
  points are vertical: a continuous point that specializes to an analytic point has the same
  support.
* `TauCeti.ValuationSpectrum.isOpen_val_preimage_spaAnalytic` : the analytic locus is open.
* `TauCeti.ValuationSpectrum.isCompact_val_preimage_spaAnalytic` : **Wedhorn Remark 7.40(2)**,
  the analytic locus is quasi-compact; with the previous result, open and quasi-compact.
* `TauCeti.ValuationSpectrum.IsAnalyticPoint.isMicrobial` : **Wedhorn Remark 7.40(5)**, every
  continuous analytic point of a Huber ring is microbial.
* `TauCeti.ValuationSpectrum.ofValuation_coarsenByUnits_restrict_mem_spa` : coarsening a point of
  `Spa(A, A⁺)` by a proper convex subgroup stays in `Spa(A, A⁺)`.
* `TauCeti.ValuationSpectrum.mem_spa_of_specializes_of_supp_eq` : a vertical generization of a
  point of `Spa(A, A⁺)` that is not a trivial valuation lies in `Spa(A, A⁺)`.
* `TauCeti.ValuationSpectrum.IsAnalyticPoint.exists_coarsenByUnits_mem_spaAnalytic` :
  **Wedhorn Remark 7.42(2)**, an analytic point has a height-one vertical generization in every
  adic spectrum containing it.
* `TauCeti.ValuationSpectrum.exists_mem_rationalSubset_powerBoundedSubring_supp_eq` : every point
  of a rational subset of `Spa(A, A⁺)` has the support of a point of the same rational subset of
  `Spa(A, A°)`.
* `TauCeti.ValuationSpectrum.exists_specializes_isRankLeOne` : every point of `Spa(A, A⁺)` has a
  generization in `Spa(A, A⁺)` of rank at most one with the same support.
* `TauCeti.ValuationSpectrum.isRankLeOne_iff_forall_specializes_imp_eq` : an analytic point of
  `Spa(A, A⁺)` has rank at most one exactly when it has no generization in `Spa(A, A⁺)` other than
  itself; over a Tate ring these are the maximal points of `Spa(A, A⁺)`.
* `TauCeti.ValuationSpectrum.spaAnalytic_subset_biUnion_rationalSubset` : a finite family
  spanning an open ideal gives a rational cover of the analytic locus.
* `TauCeti.ValuationSpectrum.spaAnalytic_eq_biUnion_rationalSubset` : generators of an ideal of
  definition give a finite rational cover of the analytic locus.
* `TauCeti.ValuationSpectrum.exists_mem_rationalSubset_isTopologicallyNilpotent_of_mem_spaAnalytic`:
  every analytic point lies in a rational subset with open numerator ideal and topologically
  nilpotent denominator.
* `TauCeti.ValuationSpectrum.isTateRing_completion_locTopology_of_mem_generators` : the completed
  coordinate ring of each chart in that cover is Tate.
* `TauCeti.ValuationSpectrum.IsAnalyticPoint.comap` : the pullback of an analytic point along an
  adic homomorphism is analytic.
* `TauCeti.ValuationSpectrum.IsAnalyticPoint.of_comap` : a point whose pullback along a
  continuous homomorphism is analytic is itself analytic.
* `TauCeti.ValuationSpectrum.mapsTo_comap_spa_diff_spaAnalytic` : **Wedhorn Lemma 7.46(1)**, the
  non-analytic locus maps into the non-analytic locus.
* `TauCeti.Huber.IsAdicHom.mapsTo_spaAnalytic` : **Wedhorn Lemma 7.46(1)**, for an adic
  homomorphism the analytic locus maps into the analytic locus.
* `TauCeti.ValuationSpectrum.rationalSubset_subset_spaAnalytic_of_isTateRing` : conversely, a
  rational subset whose completed coordinate ring is Tate consists of analytic points.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.39, Remark 7.40(1), (2), (3), (5),
  Remark 7.42(2), and Lemma 7.46(1).
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition Valuation

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- **Analytic points of `Spv A`.** A point `v : Spv A` is *analytic* if its support `v.supp` is
not an open ideal of `A`. This extends Wedhorn's Definition 7.39 from `Cont A` to all of `Spv A`;
its restriction to continuous points is his predicate. -/
def IsAnalyticPoint (v : Spv A) : Prop :=
  ¬ IsOpen (v.supp : Set A)

/-- A point of `Spv A` is analytic exactly when its support is not open. -/
@[simp]
theorem isAnalyticPoint_def (v : Spv A) :
    IsAnalyticPoint v ↔ ¬ IsOpen (v.supp : Set A) :=
  Iff.rfl

/-- Over a discrete ring no point is analytic: every ideal is open. -/
theorem not_isAnalyticPoint_of_discreteTopology [DiscreteTopology A] (v : Spv A) :
    ¬ IsAnalyticPoint v := by
  rw [isAnalyticPoint_def, not_not]
  exact isOpen_discrete _

/-- The trivial valuation with the support of `v` lies in `Spa(A, A⁺)` exactly when `v` is not
analytic. -/
theorem trivialSection_suppFun_mem_spa_iff (Aplus : Subring A) (v : Spv A) :
    trivialSection (suppFun v) ∈ spa Aplus ↔ ¬ IsAnalyticPoint v := by
  rw [trivialSection_mem_spa_iff, suppFun_asIdeal, isAnalyticPoint_def, not_not]

/-- **Wedhorn's Analytic Locus `Spa(A, A⁺)ᵃ`**: the subset of `spa Aplus` consisting of analytic
points (Definition 7.39). -/
def spaAnalytic (Aplus : Subring A) : Set (Spv A) :=
  spa Aplus ∩ {v : Spv A | IsAnalyticPoint v}

/-- The analytic locus as a set intersection. -/
theorem spaAnalytic_def (Aplus : Subring A) :
    spaAnalytic Aplus = spa Aplus ∩ {v : Spv A | IsAnalyticPoint v} := (rfl)

/-- Membership in the analytic locus: `v ∈ Spa(A, A⁺)ᵃ` iff `v ∈ Spa(A, A⁺)` and `v` is an
analytic point. -/
@[simp]
theorem mem_spaAnalytic_iff (Aplus : Subring A) (v : Spv A) :
    v ∈ spaAnalytic Aplus ↔ v ∈ spa Aplus ∧ IsAnalyticPoint v :=
  Iff.rfl

/-- The analytic locus is contained in the adic spectrum. -/
theorem spaAnalytic_subset_spa (Aplus : Subring A) :
    spaAnalytic Aplus ⊆ spa Aplus :=
  Set.inter_subset_left

/-- Enlarging the plus ring shrinks the analytic locus. -/
theorem spaAnalytic_antitone : Antitone (spaAnalytic (A := A)) := fun _ _ hle ↦
  Set.inter_subset_inter_left _ (spa_antitone hle)

/-- In a ring whose topology is `I`-adic, a point is analytic exactly when its support does not
contain `I`. -/
theorem isAnalyticPoint_iff_not_le_supp_of_isAdic {I : Ideal A} (hI : IsAdic I) (v : Spv A) :
    IsAnalyticPoint v ↔ ¬ I ≤ v.supp := by
  rw [isAnalyticPoint_def, not_iff_not]
  exact hI.isOpen_iff_le_of_isRadical (Ideal.IsPrime.isRadical inferInstance)

/-- **Analytic points pull back along adic homomorphisms**: if `φ : A → B` is adic and `w` is an
analytic point of `Spv B`, then its pullback to `Spv A` is analytic. -/
theorem IsAnalyticPoint.comap {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    {φ : A →+* B} (hφ : IsAdicHom φ) {w : Spv B} (hw : IsAnalyticPoint w) :
    IsAnalyticPoint (comap φ w) := by
  intro h
  rw [supp_comap] at h
  exact hw (Submodule.isOpen_mono Ideal.map_comap_le (hφ.isOpen_map h))

/-- **A point whose pullback is analytic is analytic**, for a continuous homomorphism `φ`.
Equivalently, pullback along `φ` preserves non-analytic points. -/
theorem IsAnalyticPoint.of_comap {B : Type*} [CommRing B] [TopologicalSpace B] {φ : A →+* B}
    (hφ : Continuous φ) {v : Spv B} (hv : IsAnalyticPoint (ValuationSpectrum.comap φ v)) :
    IsAnalyticPoint v := by
  refine (isAnalyticPoint_def v).mpr fun h ↦ (isAnalyticPoint_def _).mp hv ?_
  -- the support of the pullback is the preimage of the support
  rw [supp_comap, Ideal.coe_comap]
  exact h.preimage hφ

/-- **Wedhorn Lemma 7.46(1), the non-analytic locus.** If `φ : A → B` is continuous and carries
`A⁺` into `B⁺`, then `Spa(φ)` maps the non-analytic points of `Spa(B, B⁺)` to non-analytic points
of `Spa(A, A⁺)`. -/
theorem mapsTo_comap_spa_diff_spaAnalytic {B : Type*} [CommRing B] [TopologicalSpace B]
    {φ : A →+* B} (hφ : Continuous φ) {Aplus : Subring A} {Bplus : Subring B}
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo (comap φ) (spa Bplus \ spaAnalytic Bplus) (spa Aplus \ spaAnalytic Aplus) := by
  rintro v ⟨hv, hna⟩
  exact ⟨comap_mem_spa hφ hplus hv, fun h ↦ hna ((mem_spaAnalytic_iff _ _).mpr
    ⟨hv, ((mem_spaAnalytic_iff _ _).mp h).2.of_comap hφ⟩)⟩

section TopologicalRing

variable [IsTopologicalRing A]

/-- A point is analytic exactly when some element of the extended ideal of definition is outside
its support. This is Wedhorn Remark 7.40(1) with the extended ideal of definition in place of the
topologically nilpotent elements, by Lemma 6.6. -/
theorem isAnalyticPoint_iff_exists_mem_extendedIdealOfDefinition_notMem_supp
    (P : PairOfDefinition A) (v : Spv A) :
    IsAnalyticPoint v ↔ ∃ a ∈ P.extendedIdealOfDefinition, a ∉ v.supp := by
  rw [isAnalyticPoint_def, P.isOpen_iff_le_radical]
  have hsupp : v.supp.radical = v.supp :=
    (inferInstance : v.supp.IsPrime).isRadical.radical
  rw [hsupp]
  exact Set.not_subset

/-- **Wedhorn Remark 7.40(1).** Over a Huber ring, a point is analytic exactly when some
topologically nilpotent element is outside its support. Unlike
`isAnalyticPoint_iff_exists_mem_extendedIdealOfDefinition_notMem_supp`, no pair of definition is
chosen. -/
theorem isAnalyticPoint_iff_exists_isTopologicallyNilpotent_notMem_supp [IsHuberRing A]
    (v : Spv A) : IsAnalyticPoint v ↔ ∃ a : A, IsTopologicallyNilpotent a ∧ a ∉ v.supp := by
  rw [isAnalyticPoint_def,
    isOpen_iff_setOf_isTopologicallyNilpotent_subset_of_isRadical
      (inferInstance : v.supp.IsPrime).isRadical]
  exact Set.not_subset

/-- **Generizations of analytic points are vertical.** A continuous point `x` of `Spv A` that
specializes to an analytic point `x'` has the same support. -/
theorem IsContinuous.supp_eq_of_specializes [IsHuberRing A] {x x' : Spv A} (hx : x.IsContinuous)
    (hx' : IsAnalyticPoint x') (h : x ⤳ x') : x.supp = x'.supp := by
  obtain ⟨t, ht, htx'⟩ :=
    (isAnalyticPoint_iff_exists_isTopologicallyNilpotent_notMem_supp x').mp hx'
  refine le_antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · -- an element vanishing at `x` vanishes at its specialization
    rw [mem_supp_iff] at ha ⊢
    by_contra hax'
    exact ((mem_basicOpen_iff _ _ _).mp (h.mem_open (isOpen_basicOpen a a)
      ((mem_basicOpen_iff _ _ _).mpr ⟨x'.toValuativeRel.vle_refl a, hax'⟩))).2 ha
  · -- `x'(a) = 0 ≤ x'(tⁿ) ≠ 0` gives `x(a) ≤ x(t)ⁿ` for all `n`, so `x(a) = 0` by continuity
    rw [mem_supp_iff] at ha ⊢
    by_contra hax
    have hpos : x.valuation 0 < x.valuation a := by
      rwa [valuation_lt_iff]
    obtain ⟨n, hn⟩ := exists_pow_lt_of_isTopologicallyNilpotent (v := x.valuation)
      ((Valuation.isContinuous_def.mp ((ValuationSpectrum.isContinuous_def x).mp hx) a).mem_nhds
        hpos) ht
    have htn : ¬ x'.toValuativeRel.vle (t ^ n) 0 := fun htn ↦
      htx' ((inferInstance : x'.supp.IsPrime).mem_of_pow_mem n ((mem_supp_iff _ _).mpr htn))
    have hle := ((mem_basicOpen_iff _ _ _).mp (h.mem_open (isOpen_basicOpen a (t ^ n))
      ((mem_basicOpen_iff _ _ _).mpr
        ⟨x'.toValuativeRel.vle_trans ha (@ValuativeRel.zero_vle A _ x'.toValuativeRel _), htn⟩))).1
    rw [← valuation_le_iff, map_pow] at hle
    exact hle.not_gt hn

omit [IsTopologicalRing A] in
/-- A continuous point with the support of an analytic point is not a trivial valuation. -/
theorem notMem_range_trivialSection_of_supp_eq
    {z v : Spv A} (hz : z.IsContinuous) (hv : v.IsAnalyticPoint) (hsupp : z.supp = v.supp) :
    z ∉ Set.range trivialSection := by
  rintro ⟨p, rfl⟩
  have hopen := (isContinuous_trivialSection_iff p).mp hz
  rw [← supp_trivialSection p, hsupp] at hopen
  exact (isAnalyticPoint_def _).mp hv hopen

/-- An analytic point supplies an element of an ideal of definition which is outside its
support. Unlike an arbitrary element of the extended ideal, this witness is topologically
nilpotent because it comes from the ring of definition itself. -/
theorem IsAnalyticPoint.exists_mem_idealOfDefinition_notMem_supp
    (P : PairOfDefinition A) {v : Spv A} (hv : IsAnalyticPoint v) :
    ∃ b : P.ringOfDefinition, b ∈ P.idealOfDefinition ∧ (b : A) ∉ v.supp := by
  obtain ⟨a, haI, ha⟩ :=
    (isAnalyticPoint_iff_exists_mem_extendedIdealOfDefinition_notMem_supp P v).mp hv
  by_contra! h
  apply ha
  have hsupp : P.extendedIdealOfDefinition ≤ v.supp := by
    rw [P.extendedIdealOfDefinition_def, Ideal.map_le_iff_le_comap]
    exact fun b hb ↦ h b hb
  exact hsupp haI

/-- **Wedhorn Remark 7.40(5).** Every continuous analytic point of a Huber ring is microbial. -/
theorem IsAnalyticPoint.isMicrobial [IsHuberRing A] {v : Spv A} (hana : IsAnalyticPoint v)
    (hcont : v.IsContinuous) : v.valuation.IsMicrobial := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨b, hbI, hbSupp⟩ := hana.exists_mem_idealOfDefinition_notMem_supp P
  have hb0 : v.valuation (b : A) ≠ 0 := by
    intro hb0
    exact hbSupp (v.supp_eq_valuation_supp ▸ (v.valuation.mem_supp_iff _).mpr hb0)
  exact Valuation.isMicrobial_of_cofinalValue hb0
    (((isContinuous_def v).mp hcont).cofinalValue_of_isTopologicallyNilpotent
      (P.isTopologicallyNilpotent_of_mem_idealOfDefinition hbI))

/-- **Coarsenings stay in the adic spectrum.** Coarsening a point of `Spa(A, A⁺)` by a proper
convex subgroup of the units of its value monoid gives a point of `Spa(A, A⁺)`. -/
theorem ofValuation_coarsenByUnits_restrict_mem_spa [IsHuberRing A] {Aplus : Subring A}
    {v : Spv A} (hv : v ∈ spa Aplus) {H : TauCeti.ConvexSubgroup (v.valuation.ValueGroup₀)ˣ}
    (hH : H ≠ ⊤) : ofValuation (v.valuation.restrict.coarsenByUnits H) ∈ spa Aplus := by
  refine (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff _).mpr
    (((isContinuous_def v).mp ((mem_spa_iff _ _).mp hv).1).coarsenByUnits_restrict hH),
    fun b hb ↦ ?_⟩
  rw [vle_ofValuation, coarsenByUnits_apply, coarsenByUnits_apply]
  exact coarsenMapOfValueGroup_monotone H
    (v.valuation.restrict_le_iff.mpr (by rw [map_one]; exact valuation_le_one_of_mem_spa hv hb))

/-- **Nontrivial vertical generizations stay in the adic spectrum.** Over a Huber ring, a vertical
generization of a point of `Spa(A, A⁺)` that is not a trivial valuation lies in `Spa(A, A⁺)`: it is
a coarsening by a proper convex subgroup. -/
theorem mem_spa_of_specializes_of_supp_eq [IsHuberRing A] {Aplus : Subring A} {v a : Spv A}
    (hv : v ∈ spa Aplus) (h : a ⤳ v) (hsupp : a.supp = v.supp)
    (ha : a ∉ Set.range trivialSection) : a ∈ spa Aplus := by
  obtain ⟨H, rfl⟩ := exists_ofValuation_coarsenByUnits_eq h hsupp
  exact ofValuation_coarsenByUnits_restrict_mem_spa hv
    ((ofValuation_coarsenByUnits_restrict_mem_range_trivialSection_iff _ H).not.mp ha)

/-- **Wedhorn Remark 7.42(2).** A continuous analytic point has a height-one vertical
generization in `Spa(A, A⁺)` whenever `A⁺` consists of power-bounded elements; in particular,
this applies to every ring of integral elements. -/
theorem IsAnalyticPoint.exists_coarsenByUnits_mem_spaAnalytic [IsHuberRing A]
    {v : Spv A} (hana : IsAnalyticPoint v) (Aplus : Subring A)
    (hAplus : Aplus ≤ powerBoundedSubring A) (hcont : v.IsContinuous) :
    ∃ H : TauCeti.ConvexSubgroup
        (v.valuation.ValueGroup₀)ˣ,
      Nontrivial
          ((v.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) ∧
        MulArchimedean
          ((v.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) ∧
        ofValuation (v.valuation.restrict.coarsenByUnits H) ∈ spaAnalytic Aplus ∧
        (ofValuation (v.valuation.restrict.coarsenByUnits H)).supp = v.supp := by
  obtain ⟨H, hH, hHnontrivial, hHarch, hsupp, -⟩ :=
    exists_coarsenByUnits_of_isMicrobial (hana.isMicrobial hcont)
  let w := v.valuation.restrict.coarsenByUnits H
  have hwcont : w.IsContinuous :=
    ((isContinuous_def v).mp hcont).coarsenByUnits_restrict hH
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨b, hbI, hbSupp⟩ := hana.exists_mem_idealOfDefinition_notMem_supp P
  have hwb0 : w (b : A) ≠ 0 := by
    intro hwb0
    apply hbSupp
    rw [← hsupp, supp_ofValuation, Valuation.mem_supp_iff]
    exact hwb0
  let _ : MulArchimedean
      ((v.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) := hHarch
  let _ : MulArchimedean (w.ValueGroup₀) :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  refine ⟨H, hHnontrivial, hHarch, ?_, hsupp⟩
  rw [mem_spaAnalytic_iff]
  refine ⟨(mem_spa_iff Aplus (ofValuation w)).mpr ⟨?_, ?_⟩, ?_⟩
  · exact (isContinuous_ofValuation_iff w).mpr hwcont
  · intro a ha
    rw [vle_ofValuation, map_one]
    exact hwcont.le_one_of_isPowerBounded
      (P.isTopologicallyNilpotent_of_mem_idealOfDefinition hbI) hwb0
      (mem_powerBoundedSubring.mp (hAplus ha))
  · rw [isAnalyticPoint_def, hsupp]
    exact hana

/-- **Supports of points of a rational subset are supports of points for `A°`.** Over a Huber ring,
every point of the rational subset `R(T/s)` of `Spa(A, A⁺)`, for any subring `A⁺`, has the same
support as a point of the rational subset `R(T/s)` of `Spa(A, A°)`, where `A°` is the subring of
power-bounded elements: a height-one vertical generization if the point is analytic, and otherwise
the trivial valuation. -/
theorem exists_mem_rationalSubset_powerBoundedSubring_supp_eq [IsHuberRing A] {Aplus : Subring A}
    {T : Finset A} {s : A} {v : Spv A} (hv : v ∈ rationalSubset Aplus T s) :
    ∃ w ∈ rationalSubset (powerBoundedSubring A) T s, w.supp = v.supp := by
  rw [rationalSubset_def] at hv
  suffices h : ∃ w ∈ spa (powerBoundedSubring A), w ⤳ v ∧ w.supp = v.supp by
    obtain ⟨w, hw, hwv, hsupp⟩ := h
    rw [rationalSubset_def]
    exact ⟨w, ⟨hw, hwv.mem_open (isOpen_basicOpenFinset T s) hv.2⟩, hsupp⟩
  by_cases hana : IsAnalyticPoint v
  · obtain ⟨H, -, -, hH, hsupp⟩ := hana.exists_coarsenByUnits_mem_spaAnalytic _ le_rfl
      ((mem_spa_iff _ _).mp hv.1).1
    refine ⟨_, ((mem_spaAnalytic_iff _ _).mp hH).1, ?_, hsupp⟩
    have h := ofValuation_coarsenByUnits_specializes v.valuation.restrict H
    rwa [ofValuation_valuation_restrict] at h
  · exact ⟨_, (trivialSection_suppFun_mem_spa_iff _ _).mpr hana,
      trivialSection_suppFun_specializes v, by rw [supp_trivialSection, suppFun_asIdeal]⟩

/-! ### Points of rank at most one are the maximal points

Every point of `Spa(A, A⁺)` has a generization of rank at most one in `Spa(A, A⁺)`: a microbial
coarsening if the point is analytic, and otherwise the trivial valuation with the same, open,
support. An analytic point of rank at most one has no other generization, since a generization of
an analytic point is vertical and not a trivial valuation. Over a Tate ring the points of rank at
most one are therefore exactly the maximal points of `Spa(A, A⁺)` for the specialization order.
Analyticity cannot be dropped: at a point of rank one with open support, such as a `p`-adic
valuation of the discrete ring `ℤ`, the trivial valuation with the same support is a proper
generization. -/

/-- **Generizations of rank at most one.** Every point `x` of the adic spectrum `Spa(A, A⁺)` of a
Huber ring has a generization in `Spa(A, A⁺)` of rank at most one with the same support. -/
theorem exists_specializes_isRankLeOne [IsHuberRing A] {Aplus : Subring A} (x : spa Aplus) :
    ∃ y : spa Aplus, y ⤳ x ∧ (y : Spv A).supp = (x : Spv A).supp ∧
      @ValuativeRel.IsRankLeOne A _ (y : Spv A).toValuativeRel := by
  by_cases hx : IsAnalyticPoint x.val
  · -- an analytic point is microbial, so it has a nontrivial vertical generization of rank one
    obtain ⟨a, hax, hsupp, hrank, htriv⟩ := isMicrobial_iff_exists_specializes.mp
      (hx.isMicrobial ((mem_spa_iff Aplus x.val).mp x.property).1)
    exact ⟨⟨a, mem_spa_of_specializes_of_supp_eq x.property hax hsupp htriv⟩,
      (subtype_specializes_iff _ _).mpr hax, hsupp, hrank⟩
  · -- otherwise the trivial valuation with the same support lies in `Spa(A, A⁺)`
    exact ⟨⟨trivialSection (suppFun x.val), (trivialSection_suppFun_mem_spa_iff Aplus _).mpr hx⟩,
      (subtype_specializes_iff _ _).mpr (trivialSection_suppFun_specializes _),
      by rw [supp_trivialSection, suppFun_asIdeal], isRankLeOne_trivialSection _⟩

/-- **Analytic points of rank at most one are maximal.** In the adic spectrum `Spa(A, A⁺)` of a
Huber ring, an analytic point `x` of rank at most one has no generization other than itself. -/
theorem eq_of_specializes_of_isRankLeOne_of_isAnalyticPoint [IsHuberRing A] {Aplus : Subring A}
    {x y : spa Aplus} (h : y ⤳ x) (hxa : IsAnalyticPoint (x : Spv A))
    (hx : @ValuativeRel.IsRankLeOne A _ (x : Spv A).toValuativeRel) : y = x := by
  have h' : (y : Spv A) ⤳ x := (subtype_specializes_iff _ _).mp h
  have hsupp := IsContinuous.supp_eq_of_specializes ((mem_spa_iff Aplus y.val).mp y.property).1
    hxa h'
  -- a trivial valuation in `Spa(A, A⁺)` has an open support, unlike the analytic point `x`
  have htriv : (y : Spv A) ∉ Set.range trivialSection := by
    rintro ⟨p, hp⟩
    refine (isAnalyticPoint_def _).mp hxa ?_
    rw [← hsupp, ← hp, supp_trivialSection]
    exact (trivialSection_mem_spa_iff Aplus p).mp (hp ▸ y.property)
  exact Subtype.ext (eq_of_specializes_of_isRankLeOne h' hsupp hx htriv)

/-- An analytic point of the adic spectrum of a Huber ring has exactly one generization
of rank at most one. -/
theorem existsUnique_specializes_isRankLeOne [IsHuberRing A] {Aplus : Subring A}
    (x : spa Aplus) (hx : IsAnalyticPoint x.val) :
    ∃! y : spa Aplus, y ⤳ x ∧ @ValuativeRel.IsRankLeOne A _ y.val.toValuativeRel := by
  obtain ⟨y, hy, hs, hr⟩ := exists_specializes_isRankLeOne x
  refine ⟨y, ⟨hy, hr⟩, fun z hz ↦ ?_⟩
  have hzx := (subtype_specializes_iff _ _).mp hz.1
  have hzs := IsContinuous.supp_eq_of_specializes
    ((mem_spa_iff Aplus z.val).mp z.property).1 hx hzx
  exact Subtype.ext (hzx.eq_of_specializes_of_isRankLeOne_of_supp_eq
    ((subtype_specializes_iff _ _).mp hy) hzs hs hz.2 hr
    (notMem_range_trivialSection_of_supp_eq ((mem_spa_iff Aplus z.val).mp z.property).1 hx hzs)
    (notMem_range_trivialSection_of_supp_eq ((mem_spa_iff Aplus y.val).mp y.property).1 hx hs))

/-- **The maximal points of `Spa(A, A⁺)`.** An analytic point of the adic spectrum of a Huber ring
has rank at most one exactly when it has no generization in `Spa(A, A⁺)` other than itself. Over a
Tate ring every point is analytic (`TauCeti.ValuationSpectrum.isAnalyticPoint_of_isTateRing`). -/
theorem isRankLeOne_iff_forall_specializes_imp_eq [IsHuberRing A] {Aplus : Subring A}
    {x : spa Aplus} (hxa : IsAnalyticPoint (x : Spv A)) :
    @ValuativeRel.IsRankLeOne A _ (x : Spv A).toValuativeRel ↔ ∀ y : spa Aplus, y ⤳ x → y = x := by
  refine ⟨fun hx _ h ↦ eq_of_specializes_of_isRankLeOne_of_isAnalyticPoint h hxa hx, fun h ↦ ?_⟩
  obtain ⟨y, hyx, -, hy⟩ := exists_specializes_isRankLeOne x
  exact h y hyx ▸ hy

/-- The analytic locus is open in the adic spectrum. It is the union, over the extended ideal of
definition, of the loci on which an element does not vanish. -/
theorem isOpen_val_preimage_spaAnalytic (P : PairOfDefinition A) (Aplus : Subring A) :
    IsOpen (Subtype.val ⁻¹' spaAnalytic Aplus : Set (spa Aplus)) := by
  have hset : (Subtype.val ⁻¹' spaAnalytic Aplus : Set (spa Aplus)) =
      ⋃ a ∈ P.extendedIdealOfDefinition,
        Subtype.val ⁻¹' basicOpen a a := by
    ext v
    simp only [Set.mem_preimage, mem_spaAnalytic_iff, v.property, true_and, Set.mem_iUnion,
      mem_basicOpen_iff, exists_prop, ValuativeRel.vle_refl]
    rw [isAnalyticPoint_iff_exists_mem_extendedIdealOfDefinition_notMem_supp P]
    simp only [mem_supp_iff]
  rw [hset]
  exact isOpen_biUnion fun a _ ↦ (isOpen_basicOpen a a).preimage continuous_subtypeVal

omit [IsTopologicalRing A] in
/-- A rational subset whose denominator belongs to the extended ideal of definition consists of
analytic points. -/
theorem rationalSubset_subset_spaAnalytic_of_mem_extendedIdealOfDefinition
    (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A) {s : A}
    (hs : s ∈ P.extendedIdealOfDefinition) :
    rationalSubset Aplus T s ⊆ spaAnalytic Aplus := by
  intro v hv
  have hmem := (mem_rationalSubset_iff Aplus T s v).mp hv
  refine (mem_spaAnalytic_iff Aplus v).mpr ⟨hmem.1, fun hopen ↦ ?_⟩
  obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp (hopen.mem_nhds v.supp.zero_mem)
  have hle : P.extendedIdealOfDefinition ^ n ≤ v.supp := by
    rw [P.extendedIdealOfDefinition_pow]
    exact Ideal.span_le.mpr hn
  exact hmem.2.2 ((mem_supp_iff v s).mp
    ((inferInstance : v.supp.IsPrime).mem_of_pow_mem n (hle (Ideal.pow_mem_pow hs n))))

/-- The rational domains with denominators in a finite family spanning an open ideal
cover all analytic points. -/
theorem spaAnalytic_subset_biUnion_rationalSubset (Aplus : Subring A) (T : Finset A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    spaAnalytic Aplus ⊆ ⋃ t ∈ T, rationalSubset Aplus T t := by
  intro v hv
  obtain ⟨hvSpa, hvAnalytic⟩ := (mem_spaAnalytic_iff Aplus v).mp hv
  have hnot : ¬ Ideal.span (T : Set A) ≤ v.supp :=
    fun h ↦ hvAnalytic (Submodule.isOpen_mono h hT)
  obtain ⟨a, ha, haSupp⟩ := Set.not_subset.mp hnot
  have ha0 := (mem_supp_iff_valuation_eq_zero v a).not.mp haSupp
  obtain ⟨t, htT, ht⟩ :=
    mem_rationalSubset_of_mem_span_of_valuation_ne_zero Aplus hvSpa ha ha0
  exact Set.mem_iUnion₂_of_mem htT ht

open scoped Classical in
/-- **A finite rational cover of the analytic locus.** If `T` generates the extended ideal of
definition, then the rational subsets `R(T/t)`, for `t ∈ T`, cover exactly the analytic locus.
This is the cover in the proof of Wedhorn Remark 7.40(2). -/
theorem spaAnalytic_eq_biUnion_rationalSubset_of_span_eq_extendedIdealOfDefinition
    (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A)
    (hspan : Ideal.span (T : Set A) = P.extendedIdealOfDefinition) :
    spaAnalytic Aplus =
      ⋃ t ∈ T, rationalSubset Aplus T t := by
  apply Set.Subset.antisymm
  · exact spaAnalytic_subset_biUnion_rationalSubset Aplus T
      (hspan.symm ▸ P.isOpen_extendedIdealOfDefinition)
  · refine Set.iUnion₂_subset fun t ht ↦ ?_
    apply rationalSubset_subset_spaAnalytic_of_mem_extendedIdealOfDefinition P Aplus
    rw [← hspan]
    exact Ideal.subset_span (Finset.mem_coe.mpr ht)

open scoped Classical in
/-- **The finite standard rational cover of the analytic locus.** If `G` generates an ideal of
definition, then the rational subsets `R(G/g)`, for `g ∈ G`, cover exactly the analytic locus.
This is the cover in the proof of Wedhorn Remark 7.40(2). -/
theorem spaAnalytic_eq_biUnion_rationalSubset (P : PairOfDefinition A) (Aplus : Subring A)
    (G : Finset P.ringOfDefinition)
    (hG : Ideal.span (G : Set P.ringOfDefinition) = P.idealOfDefinition) :
    spaAnalytic Aplus =
      ⋃ g ∈ G, rationalSubset Aplus
        (G.image ((↑) : P.ringOfDefinition → A)) (g : A) := by
  let T : Finset A := G.image ((↑) : P.ringOfDefinition → A)
  have hspan : Ideal.span (T : Set A) = P.extendedIdealOfDefinition :=
    P.span_image_eq_extendedIdealOfDefinition G hG
  rw [spaAnalytic_eq_biUnion_rationalSubset_of_span_eq_extendedIdealOfDefinition
    P Aplus T hspan]
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun t ht ↦ ?_
    have ht' : t ∈ G.image ((↑) : P.ringOfDefinition → A) := by
      simpa only [T] using ht
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht'
    exact Set.subset_iUnion₂_of_subset g hg Set.Subset.rfl
  · refine Set.iUnion₂_subset fun g hg ↦ ?_
    have hg' : (g : A) ∈ T := by
      simpa only [T] using Finset.mem_image.mpr ⟨g, hg, rfl⟩
    exact Set.subset_iUnion₂_of_subset (g : A) hg' Set.Subset.rfl

/-- **Every analytic point lies in a rational subset with topologically nilpotent denominator**:
from a finite generating set `G` of an ideal of definition, an analytic point `v ∈ Spa(A, A⁺)_a`
lies in a chart `R(G/g)` with `g ∈ G`, whose numerator ideal is the open extended ideal of
definition and whose denominator `g` is topologically nilpotent. -/
theorem exists_mem_rationalSubset_isTopologicallyNilpotent_of_mem_spaAnalytic
    (P : PairOfDefinition A) (Aplus : Subring A) {v : Spv A} (hv : v ∈ spaAnalytic Aplus) :
    ∃ (T : Finset A) (g : A), IsOpen (Ideal.span (T : Set A) : Set A) ∧
      v ∈ rationalSubset Aplus T g ∧ IsTopologicallyNilpotent g := by
  classical
  obtain ⟨G, hG⟩ := P.fg_idealOfDefinition
  rw [spaAnalytic_eq_biUnion_rationalSubset P Aplus G hG] at hv
  obtain ⟨g, hg, hvg⟩ := Set.mem_iUnion₂.mp hv
  exact ⟨G.image ((↑) : P.ringOfDefinition → A), g,
    P.span_image_eq_extendedIdealOfDefinition G hG ▸ P.isOpen_extendedIdealOfDefinition, hvg,
    P.isTopologicallyNilpotent_of_mem_idealOfDefinition
      (hG ▸ Ideal.subset_span (Finset.mem_coe.mpr hg))⟩

open scoped Classical in
/-- Every set in the standard analytic cover is a member of the rational basis: its numerator
ideal is the extended ideal of definition, hence open. -/
theorem val_preimage_rationalSubset_mem_spaRationalFamily_of_span_eq_idealOfDefinition
    (P : PairOfDefinition A) (Aplus : Subring A) (G : Finset P.ringOfDefinition)
    (hG : Ideal.span (G : Set P.ringOfDefinition) = P.idealOfDefinition)
    (g : P.ringOfDefinition) :
    (Subtype.val ⁻¹' rationalSubset Aplus
      (G.image ((↑) : P.ringOfDefinition → A)) (g : A) : Set (spa Aplus)) ∈
        spaRationalFamily Aplus := by
  refine mem_spaRationalFamily_iff.mpr ⟨_, (g : A), ?_, rfl⟩
  rw [P.span_image_eq_extendedIdealOfDefinition G hG]
  exact (P.isOpen_iff_le_radical P.extendedIdealOfDefinition).mpr Ideal.le_radical

open scoped Classical in
/-- The completed coordinate ring of a chart in the standard analytic cover is a Tate ring.
The denominator belongs to the ideal of definition, hence is topologically nilpotent, and
localization makes it a unit. The localization's standing hypothesis is constructed from the
same generating set. -/
theorem isTateRing_completion_locTopology_of_mem_generators (P : PairOfDefinition A)
    (G : Finset P.ringOfDefinition)
    (hG : Ideal.span (G : Set P.ringOfDefinition) = P.idealOfDefinition)
    {g : P.ringOfDefinition} (hg : g ∈ G)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away (g : A) S] :
    let hden := hasDenominatorPower_of_idealOfDefinition_le_span P
      (G.image ((↑) : P.ringOfDefinition → A))
      (fun _ hx ↦ Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)) hG.ge g S
    letI := locUniformSpace P (G.image ((↑) : P.ringOfDefinition → A)) (g : A) S hden
    letI := isUniformAddGroup_locUniformSpace P
      (G.image ((↑) : P.ringOfDefinition → A)) (g : A) S hden
    letI := isTopologicalRing_locUniformSpace P
      (G.image ((↑) : P.ringOfDefinition → A)) (g : A) S hden
    IsTateRing (UniformSpace.Completion S) := by
  let hden := hasDenominatorPower_of_idealOfDefinition_le_span P
    (G.image ((↑) : P.ringOfDefinition → A))
    (fun _ hx ↦ Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)) hG.ge g S
  exact isTateRing_completion_locTopology_of_isTopologicallyNilpotent P _ (g : A) S hden
    (P.isTopologicallyNilpotent_of_mem_idealOfDefinition
      (hG ▸ Ideal.subset_span (Finset.mem_coe.mpr hg)))

/-- **Wedhorn Remark 7.40(2).** The analytic locus is quasi-compact. A finite generating set of
the extended ideal of definition gives a finite rational cover of it, and each rational subset in
that cover is quasi-compact, so their union is. Together with `isOpen_val_preimage_spaAnalytic`
this is the whole of 7.40(2): the analytic locus is an open quasi-compact subset of `Spa(A, A⁺)`.

Stated for the preimage in `spa Aplus` rather than for `spaAnalytic Aplus : Set (Spv A)`, matching
`isOpen_val_preimage_spaAnalytic`, because quasi-compactness of a rational subset is available in
that form. -/
theorem isCompact_val_preimage_spaAnalytic (P : PairOfDefinition A) (Aplus : Subring A) :
    IsCompact (Subtype.val ⁻¹' spaAnalytic Aplus : Set (spa Aplus)) := by
  obtain ⟨T, hT⟩ := P.fg_extendedIdealOfDefinition
  have hopen : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [hT]
    exact P.isOpen_extendedIdealOfDefinition
  rw [spaAnalytic_eq_biUnion_rationalSubset_of_span_eq_extendedIdealOfDefinition P Aplus T hT,
    Set.preimage_iUnion₂]
  exact T.isCompact_biUnion fun t _ ↦
    isCompact_of_mem_spaRationalFamily_of_pairOfDefinition P
      (mem_spaRationalFamily_iff.mpr ⟨T, t, hopen, rfl⟩)

end TopologicalRing

section TateRing

variable [IsTopologicalRing A] [IsTateRing A]

/-- Over a Tate ring, every point of `Spv A` is analytic, extending Wedhorn Remark 7.40(3) beyond
continuous points. -/
theorem isAnalyticPoint_of_isTateRing (v : Spv A) : IsAnalyticPoint v :=
  fun h ↦ (instIsPrimeSupp v).ne_top (IsTateRing.eq_top_of_isOpen h)

/-- **Wedhorn Remark 7.40(3).** Over a Tate ring, the analytic locus is the entire adic
spectrum: `Spa (A, A⁺)ᵃ = Spa (A, A⁺)`. -/
@[simp]
theorem spaAnalytic_eq_spa_of_isTateRing (Aplus : Subring A) :
    spaAnalytic Aplus = spa Aplus := by
  ext v
  rw [mem_spaAnalytic_iff]
  exact and_iff_left (isAnalyticPoint_of_isTateRing v)

end TateRing

section TopologicalRing

variable [IsTopologicalRing A]

/-- **A rational subset with Tate coordinate ring consists of analytic points.** Let `R(T/s)` be a
rational subset of `Spa(A, A⁺)`, where `A⁺` contains the ring of definition of `P`. If
`A⟨T/s⟩` is a Tate ring, then every point of `R(T/s)` is analytic. This is a partial converse of
`isTateRing_completion_locTopology_of_mem_generators`. -/
theorem rationalSubset_subset_spaAnalytic_of_isTateRing (P : PairOfDefinition A)
    {Aplus : Subring A} (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsTateRing (UniformSpace.Completion S) → rationalSubset Aplus T s ⊆ spaAnalytic Aplus := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have : IsHuberRing A := ⟨⟨P⟩⟩
  intro hTate v hv
  -- `v` is the pullback of a point `w` of `Spa(A⟨T/s⟩, A_U⁺)` along the adic map `A → A⟨T/s⟩`,
  -- and `w` is analytic because `A⟨T/s⟩` is Tate
  have hvspa : v ∈ spa Aplus := ((mem_rationalSubset_iff Aplus T s v).mp hv).1
  set w := (spaCompletedLocalizationHomeomorph P Aplus hP T s S hden).symm ⟨⟨v, hvspa⟩, hv⟩
  have hvw : v = comap (toCompletionLoc P T s S hden) w.val := by
    have h := congrFun (val_comp_spaCompletedLocalizationHomeomorph P Aplus hP T s S hden) w
    simp only [Function.comp_apply, w, Homeomorph.apply_symm_apply] at h
    rw [← spaComapLoc_val, ← h]
  have hw : IsAnalyticPoint w.val := isAnalyticPoint_of_isTateRing w.val
  refine ⟨hvspa, ?_⟩
  rw [hvw]
  exact hw.comap (PairOfDefinition.isAdicHom_toCompletionLoc P T s S hden)

end TopologicalRing

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber

open TauCeti.ValuationSpectrum

/-- **Wedhorn Lemma 7.46(1), the analytic locus.** If `φ : A → B` is adic and carries `A⁺` into
`B⁺`, then `Spa(φ)` maps the analytic points of `Spa(B, B⁺)` to analytic points of
`Spa(A, A⁺)`. -/
theorem IsAdicHom.mapsTo_spaAnalytic {A B : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    {φ : A →+* B} (hφ : IsAdicHom φ) {Aplus : Subring A} {Bplus : Subring B}
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo (comap φ) (spaAnalytic Bplus) (spaAnalytic Aplus) :=
  fun _ hv ↦ (mem_spaAnalytic_iff _ _).mpr ⟨comap_mem_spa hφ.continuous hplus
    ((mem_spaAnalytic_iff _ _).mp hv).1, ((mem_spaAnalytic_iff _ _).mp hv).2.comap hφ⟩

end TauCeti.Huber
