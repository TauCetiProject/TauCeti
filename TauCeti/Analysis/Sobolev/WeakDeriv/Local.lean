/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Gluing
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Function.LpSeminorm.Ball

/-!
# Locality of weak derivatives

A weak derivative on an open domain can be detected on all open subdomains whose closures
are compact and contained in the domain. No boundary regularity or boundedness of the domain
is needed. Thus completeness, local integrability, and the test-function identities defining
the weak derivative can be verified on relatively compact subdomains.

For arbitrary normed domains, a fixed candidate is a weak derivative if it is one near every
point, and the existence of a weak Fréchet derivative is local. In particular weak derivatives can
be checked on any open cover, including overlapping covers of unbounded domains. When the domain is
not finite dimensional, every test function vanishes, so the test-function identities hold
trivially and only completeness and local integrability remain to be glued. The open-cover
equivalences assume a complete codomain, since an empty cover cannot supply the completeness
required by the weak-derivative predicate.

In a finite-dimensional domain with its Borel measurable space, local weak Fréchet derivative
fields need not be given by a fixed global candidate: uniqueness makes them agree almost
everywhere on overlaps, and they assemble into a global weak derivative. A countable subcover
suffices even when the original cover is uncountable. Among the locality and gluing results, this
uniqueness-based gluing is the only one that needs finite dimension; the cutoff theorem
`HasWeakFDerivOn.exists_open_memLp_indicator` below also assumes it.

## Main results

* `hasWeakLineDerivOn_iff_forall_isCompact_closure`: detection of weak directional derivatives.
* `hasWeakFDerivOn_iff_forall_isCompact_closure`: detection of weak Fréchet derivatives.
* `hasWeakLineDerivOn_iff_locally` and `hasWeakFDerivOn_iff_locally`: neighborhood locality.
* `hasWeakLineDerivOn_iSup_iff` and `hasWeakFDerivOn_iSup_iff`: open-cover locality.
* `exists_hasWeakLineDerivOn_iSup` and `exists_hasWeakFDerivOn_iSup`: gluing local derivatives
  up to almost-everywhere equality.
* `exists_hasWeakLineDerivOn_eLpNorm_le_of_forall_ball_inter_nonempty`: weak derivatives on the
  balls meeting a set glue to one on the set, whose `Lᵖ` norm satisfies the averaged local bounds.
* `exists_hasWeakFDerivOn_iff_locally`: local existence is equivalent to global existence.
* `HasWeakFDerivOn.exists_open_memLp_indicator`: a compact subset of the domain has an open
  neighborhood on which the weakly differentiable pair is integrable, with compactly supported
  zero extension.

## Attribution

The reduction to relatively compact subdomains follows Mathlib's
`exists_open_between_and_isCompact_closure`, which places each test function's compact support
inside a single testing subdomain.
Open-cover locality uses `AddMonoidHom.eq_zero_of_locally_vanishing`, the finite
partition-of-unity localization API for test functions.
Derivative-field gluing uses `exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter` after
Mathlib's `isOpen_iUnion_countable` reduces the cover to a sequence.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u u' : E → F} {v : E}

section RelativelyCompact

variable [LocallyCompactSpace E]

/-- Weak directional derivatives are detected on relatively compact open subdomains.
The closure of each testing subdomain must lie inside `Ω`. Completeness and local
integrability need not be assumed separately: they follow from the subdomain hypotheses,
including the empty subdomain when `Ω` is empty. -/
theorem hasWeakLineDerivOn_iff_forall_isCompact_closure :
    HasWeakLineDerivOn μ Ω u u' v ↔
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        HasWeakLineDerivOn μ V u u' v := by
  constructor
  · intro h V _ hV
    exact h.mono (subset_closure.trans hV)
  · intro h
    have hc : CompleteSpace F :=
      (h ⊥ (by simp) (by simp)).completeSpace
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hc,
      locallyIntegrableOn_iff_forall_isCompact_closure.2
        (fun V hVc hVΩ => (h V hVc hVΩ).locallyIntegrableOn),
      locallyIntegrableOn_iff_forall_isCompact_closure.2
        (fun V hVc hVΩ => (h V hVc hVΩ).locallyIntegrableOn_deriv), ?_⟩
    intro φ
    obtain ⟨V, hVo, hφV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
    exact (h ⟨V, hVo⟩ hVc hVΩ).integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩

/-- Weak Fréchet derivatives are detected on relatively compact open subdomains.
The equivalence holds for arbitrary real normed codomain and measure, without assumptions on the
boundary of the domain. -/
theorem hasWeakFDerivOn_iff_forall_isCompact_closure {U : E → E →L[ℝ] F} :
    HasWeakFDerivOn μ Ω u U ↔
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        HasWeakFDerivOn μ V u U := by
  constructor
  · intro h V _ hV
    exact h.mono (subset_closure.trans hV)
  · intro h
    refine hasWeakFDerivOn_iff.2 fun v =>
      hasWeakLineDerivOn_iff_forall_isCompact_closure.2 ?_
    intro V hVc hVΩ
    exact (h V hVc hVΩ).hasWeakLineDerivOn v

end RelativelyCompact

section OpenCover

variable [OpensMeasurableSpace E] [CompleteSpace F]

/-- A fixed candidate weak directional derivative can be checked on open neighborhoods of
each point. Neither the measure nor the neighborhoods need be finite. -/
theorem hasWeakLineDerivOn_iff_locally :
    HasWeakLineDerivOn μ Ω u u' v ↔
      ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧ HasWeakLineDerivOn μ V u u' v := by
  constructor
  · exact fun h x hx ↦ ⟨Ω, hx, h⟩
  · intro h
    have hu : LocallyIntegrableOn u Ω μ := by
      intro x hx
      obtain ⟨V, hxV, hV⟩ := h x hx
      have hi := hV.locallyIntegrableOn x hxV
      rw [V.isOpen.nhdsWithin_eq hxV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    have hu' : LocallyIntegrableOn u' Ω μ := by
      intro x hx
      obtain ⟨V, hxV, hV⟩ := h x hx
      have hi := hV.locallyIntegrableOn_deriv x hxV
      rw [V.isOpen.nhdsWithin_eq hxV] at hi
      exact hi.filter_mono nhdsWithin_le_nhds
    by_cases hfd : FiniteDimensional ℝ E
    swap
    · -- Without finite dimension there are no nonzero test functions.
      refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
      have hφ : (φ : E → ℝ) = 0 :=
        (φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hfd
      simp [hφ]
    let T : 𝓓(Ω, ℝ) →+ F := AddMonoidHom.ofClass (
      (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ u).comp
        (TestFunction.lineDerivCLM ℝ v : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) +
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ u')
    have hT (φ : 𝓓(Ω, ℝ)) : T φ =
        (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ) +
          ∫ x, (φ : E → ℝ) x • u' x ∂μ := by
      simp only [T, AddMonoidHom.coe_ofClass, add_apply, ContinuousLinearMap.comp_apply,
        TestFunction.integralAgainstBilinCLM_eq_integral hu,
        TestFunction.integralAgainstBilinCLM_eq_integral hu',
        ContinuousLinearMap.lsmul_apply, TestFunction.lineDerivCLM_apply_of_le le_top]
    have hzero := AddMonoidHom.eq_zero_of_locally_vanishing
      T fun x hx ↦ ?_
    · refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
      apply eq_neg_iff_add_eq_zero.2
      simpa only [← hT, AddMonoidHom.zero_apply] using DFunLike.congr_fun hzero φ
    · obtain ⟨V, hxV, hV⟩ := h x hx
      refine ⟨V, V.isOpen, hxV, fun φ hφ ↦ ?_⟩
      let ψ : 𝓓(V, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
      rw [hT]
      exact eq_neg_iff_add_eq_zero.1
        (hV.integral_lineDeriv_smul_eq_neg_integral_smul ψ)

/-- A fixed candidate weak Fréchet derivative can be checked near each point of its domain.
This applies to arbitrary measures and complete real normed codomains. -/
theorem hasWeakFDerivOn_iff_locally {U : E → E →L[ℝ] F} :
    HasWeakFDerivOn μ Ω u U ↔
      ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧ HasWeakFDerivOn μ V u U := by
  constructor
  · exact fun h x hx ↦ ⟨Ω, hx, h⟩
  · intro h
    refine hasWeakFDerivOn_iff.2 fun v ↦ hasWeakLineDerivOn_iff_locally.2 ?_
    intro x hx
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact ⟨V, hxV, hV.hasWeakLineDerivOn v⟩

/-- Weak directional derivatives are local on arbitrary unions of open sets. The completeness
assumption also covers the empty indexed family. -/
theorem hasWeakLineDerivOn_iSup_iff {ι : Sort*} (V : ι → Opens E) :
    HasWeakLineDerivOn μ (⨆ i, V i) u u' v ↔
      ∀ i, HasWeakLineDerivOn μ (V i) u u' v := by
  constructor
  · exact fun h i ↦ h.mono (le_iSup V i)
  · intro h
    refine hasWeakLineDerivOn_iff_locally.2 fun x hx ↦ ?_
    obtain ⟨i, hxi⟩ : ∃ i, x ∈ V i := by
      simpa only [← SetLike.mem_coe, Opens.coe_iSup, mem_iUnion] using hx
    exact ⟨V i, hxi, h i⟩

/-- Weak Fréchet derivatives are local on arbitrary unions of open sets, including the empty
union when the codomain is complete. -/
theorem hasWeakFDerivOn_iSup_iff {ι : Sort*} (V : ι → Opens E) {U : E → E →L[ℝ] F} :
    HasWeakFDerivOn μ (⨆ i, V i) u U ↔ ∀ i, HasWeakFDerivOn μ (V i) u U := by
  simp only [hasWeakFDerivOn_iff, hasWeakLineDerivOn_iSup_iff]
  exact forall_comm

end OpenCover

section Gluing

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F]

/-- The gluing step shared by weak directional and Fréchet derivatives. Let `P Ω w` say that `w` is
a derivative field on `Ω`, monotone in `Ω`, determined almost everywhere by `Ω`, insensitive to
changes of `w` on null sets, and local on open covers indexed by types. Then fields satisfying `P`
on the members of any open cover glue to one satisfying `P` on its union. -/
private theorem exists_iSup_of_ae_eq {G : Type*} [Zero G] (P : Opens E → (E → G) → Prop)
    (mono : ∀ {Ω Ω' : Opens E} {w : E → G}, P Ω w → Ω' ≤ Ω → P Ω' w)
    (ae_eq : ∀ {Ω : Opens E} {w w' : E → G}, P Ω w → P Ω w' → w =ᵐ[μ.restrict Ω] w')
    (congr : ∀ {Ω : Opens E} {w w' : E → G}, P Ω w → w =ᵐ[μ.restrict Ω] w' → P Ω w')
    (iSup : ∀ {κ : Type} (V : κ → Opens E) (w : E → G), (∀ i, P (V i) w) → P (⨆ i, V i) w)
    {ι : Type*} (V : ι → Opens E) (w : ι → E → G) (h : ∀ i, P (V i) (w i)) :
    ∃ w' : E → G, P (⨆ i, V i) w' ∧ ∀ i, w' =ᵐ[μ.restrict (V i)] w i := by
  classical
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable (fun i ↦ (V i : Set E))
    (fun i ↦ (V i).isOpen)
  have hex : ∃ w' : E → G, P (⨆ i, V i) w' := by
    by_cases hne : T.Nonempty
    · obtain ⟨f, hf⟩ := hTc.exists_eq_range hne
      have hcover : (⨆ n, V (f n)) = ⨆ i, V i := by
        apply SetLike.coe_injective
        simpa only [Opens.coe_iSup, hf, biUnion_range] using hT
      obtain ⟨w', hw'⟩ := exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
        (fun n ↦ (V (f n)).isOpen.measurableSet) (a := fun n ↦ w (f n))
        (fun k m ↦ ae_eq (mono (h (f k)) (Ω' := V (f k) ⊓ V (f m)) inf_le_left)
          (mono (h (f m)) inf_le_right))
      exact ⟨w', hcover ▸ iSup (fun n ↦ V (f n)) w' fun n ↦
        congr (h (f n)) (Filter.EventuallyEq.symm (hw' n))⟩
    · have hempty : (⨆ i, V i : Opens E) = ⨆ i : Empty, ⊥ := by
        apply SetLike.coe_injective
        simpa [Opens.coe_iSup, not_nonempty_iff_eq_empty.mp hne] using hT.symm
      exact ⟨0, hempty ▸ iSup (fun _ : Empty ↦ ⊥) 0 fun i ↦ i.elim⟩
  obtain ⟨w', hw'⟩ := hex
  exact ⟨w', hw', fun i ↦ ae_eq (mono hw' (le_iSup V i)) (h i)⟩

/-- Local weak derivatives of the same function in the same direction glue along any open cover.
The glued derivative agrees almost everywhere with each local one; overlap compatibility follows
from uniqueness of weak derivatives. The cover may be uncountable or empty. -/
theorem exists_hasWeakLineDerivOn_iSup {ι : Type*} (V : ι → Opens E) (w : ι → E → F)
    (h : ∀ i, HasWeakLineDerivOn μ (V i) u (w i) v) :
    ∃ u' : E → F, HasWeakLineDerivOn μ (⨆ i, V i) u u' v ∧
      ∀ i, u' =ᵐ[μ.restrict (V i)] w i :=
  exists_iSup_of_ae_eq (fun Ω w ↦ HasWeakLineDerivOn μ Ω u w v) (fun h hΩ ↦ h.mono hΩ)
    (fun h h' ↦ h.ae_eq h') (fun h hw ↦ h.congr_ae_deriv hw)
    (fun V _ h ↦ (hasWeakLineDerivOn_iSup_iff V).2 h) V w h

/-- Local weak Fréchet derivatives of the same function glue along any open cover. The glued
field agrees almost everywhere with each local field; overlap compatibility follows from
uniqueness of weak derivatives. The cover may be uncountable or empty. -/
theorem exists_hasWeakFDerivOn_iSup {ι : Type*} (V : ι → Opens E)
    (W : ι → E → E →L[ℝ] F) (h : ∀ i, HasWeakFDerivOn μ (V i) u (W i)) :
    ∃ U : E → E →L[ℝ] F, HasWeakFDerivOn μ (⨆ i, V i) u U ∧
      ∀ i, U =ᵐ[μ.restrict (V i)] W i :=
  exists_iSup_of_ae_eq (fun Ω W ↦ HasWeakFDerivOn μ Ω u W) (fun h hΩ ↦ h.mono hΩ)
    (fun h h' ↦ h.ae_eq h') (fun h hW ↦ h.congr_ae_deriv hW)
    (fun V _ h ↦ (hasWeakFDerivOn_iSup_iff V).2 h) V W h

/-- **Weak derivatives on the balls meeting a set, glued with averaged bounds.** Let `μ` be an
additive Haar measure, let `1 ≤ p < ∞`, `0 < r` and `1 ≤ κ`, and let `V` be open and `T`
measurable. Suppose that on every ball `B(z, r)` that meets `V`, `u` has a weak derivative `G_z` in
the direction `v`, with `B(z, κ r) ⊆ T` and

`‖G_z‖_{Lᵖ(B(z, r))} ≤ c₁ ‖f₁‖_{Lᵖ(B(z, κ r))} + c₂ ‖f₂‖_{Lᵖ(B(z, κ r))}`.

Then `u` has a weak derivative `G` in the direction `v` on `V`, with
`‖G‖_{Lᵖ(V)} ≤ 2 κ ^ dim E (c₁ ‖f₁‖_{Lᵖ(T)} + c₂ ‖f₂‖_{Lᵖ(T)})`. The local derivatives glue by
`TauCeti.exists_hasWeakLineDerivOn_iSup`, and their bounds average by
`TauCeti.eLpNorm_restrict_le_of_forall_ball_inter_nonempty`. -/
theorem exists_hasWeakLineDerivOn_eLpNorm_le_of_forall_ball_inter_nonempty [μ.IsAddHaarMeasure]
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {V : Opens E} {T : Set E} (hT : MeasurableSet T) {f₁ : E → G₁} {f₂ : E → G₂}
    (hf₁ : AEStronglyMeasurable f₁ (μ.restrict T)) (hf₂ : AEStronglyMeasurable f₂ (μ.restrict T))
    {r κ c₁ c₂ : ℝ} (hr : 0 < r) (hκ : 1 ≤ κ)
    (h : ∀ z, (Metric.ball z r ∩ V).Nonempty → Metric.ball z (κ * r) ⊆ T ∧
      ∃ G : E → F, HasWeakLineDerivOn μ ⟨Metric.ball z r, Metric.isOpen_ball⟩ u G v ∧
        eLpNorm G p (μ.restrict (Metric.ball z r)) ≤
          ENNReal.ofReal c₁ * eLpNorm f₁ p (μ.restrict (Metric.ball z (κ * r))) +
            ENNReal.ofReal c₂ * eLpNorm f₂ p (μ.restrict (Metric.ball z (κ * r)))) :
    ∃ G : E → F, HasWeakLineDerivOn μ V u G v ∧
      eLpNorm G p (μ.restrict V) ≤ 2 * ENNReal.ofReal κ ^ Module.finrank ℝ E *
        (ENNReal.ofReal c₁ * eLpNorm f₁ p (μ.restrict T) +
          ENNReal.ofReal c₂ * eLpNorm f₂ p (μ.restrict T)) := by
  choose hsub G hGd hGle using h
  -- The balls meeting `V` cover it, and the local derivatives glue along them.
  let Z := {z : E // (Metric.ball z r ∩ V).Nonempty}
  let B : Z → Opens E := fun z ↦ ⟨Metric.ball (z : E) r, Metric.isOpen_ball⟩
  obtain ⟨G₀, hG₀, hG₀z⟩ :=
    exists_hasWeakLineDerivOn_iSup B (fun z ↦ G z z.property) fun z ↦ hGd z z.property
  have hGV := hG₀.mono (Ω' := V) fun x hx ↦
    Opens.mem_iSup.2 ⟨⟨x, x, Metric.mem_ball_self hr, hx⟩, Metric.mem_ball_self hr⟩
  refine ⟨G₀, hGV, ?_⟩
  exact eLpNorm_restrict_le_of_forall_ball_inter_nonempty hp1 hp V.isOpen.measurableSet hT
    hGV.locallyIntegrableOn_deriv.aestronglyMeasurable hf₁ hf₂ hκ hr
    fun z hz ↦ ⟨hsub z hz, (eLpNorm_congr_ae (hG₀z ⟨z, hz⟩)).trans_le (hGle z hz)⟩

omit [FiniteDimensional ℝ E] in
/-- Existence of a weak Fréchet derivative is local. Local fields are not required to agree
pointwise, and no candidate global derivative needs to be chosen in advance. -/
theorem exists_hasWeakFDerivOn_iff_locally :
    (∃ U : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u U) ↔
      ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧
        ∃ U : E → E →L[ℝ] F, HasWeakFDerivOn μ V u U := by
  constructor
  · rintro ⟨U, hU⟩ x hx
    exact ⟨Ω, hx, U, hU⟩
  · intro h
    by_cases hfd : FiniteDimensional ℝ E
    · choose V hxV W hW using fun x : Ω ↦ h x x.property
      obtain ⟨U, hU, -⟩ := exists_hasWeakFDerivOn_iSup V W hW
      refine ⟨U, hU.mono fun x hx ↦ ?_⟩
      exact (le_iSup V ⟨x, hx⟩) (hxV ⟨x, hx⟩)
    · -- Without finite dimension there are no nonzero test functions, so `0` works.
      refine ⟨0, hasWeakFDerivOn_iff_locally.2 fun x hx ↦ ?_⟩
      obtain ⟨V, hxV, U, hU⟩ := h x hx
      refine ⟨V, hxV, hasWeakFDerivOn_iff.2 fun v ↦ ?_⟩
      have hv := hU.hasWeakLineDerivOn v
      refine hasWeakLineDerivOn_iff_testFunction.2
        ⟨hv.completeSpace, hv.locallyIntegrableOn,
          (integrable_zero E F μ).locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
      have hφ : (φ : E → ℝ) = 0 :=
        (φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hfd
      simp [hφ]

end Gluing

/-- Weak directional derivatives on two open sets glue on their union. -/
theorem HasWeakLineDerivOn.sup [OpensMeasurableSpace E]
    {V : Opens E} (hΩ : HasWeakLineDerivOn μ Ω u u' v)
    (hV : HasWeakLineDerivOn μ V u u' v) : HasWeakLineDerivOn μ (Ω ⊔ V) u u' v := by
  have := hΩ.completeSpace
  refine hasWeakLineDerivOn_iff_locally.2 fun x hx ↦ ?_
  rcases hx with hx | hx
  · exact ⟨Ω, hx, hΩ⟩
  · exact ⟨V, hx, hV⟩

/-- Weak Fréchet derivatives on two open sets glue on their union. -/
theorem HasWeakFDerivOn.sup [OpensMeasurableSpace E]
    {V : Opens E} {U : E → E →L[ℝ] F} (hΩ : HasWeakFDerivOn μ Ω u U)
    (hV : HasWeakFDerivOn μ V u U) : HasWeakFDerivOn μ (Ω ⊔ V) u U := by
  exact hasWeakFDerivOn_iff.2 fun v ↦ (hΩ.hasWeakLineDerivOn v).sup (hV.hasWeakLineDerivOn v)

section Cutoff

open Metric

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **The cutoff of a weakly differentiable pair.** If `u` has weak derivative `D` on the open
set `V` and `K ⊆ V` is compact, there is an open neighbourhood `O ⊆ V` of `K`, containing the
`δ`-balls around the points of `K`, on which `u` and `D` are integrable, so that their zero
extensions from `O` are `L¹`, and the zero extension of `u` has compact support. -/
theorem HasWeakFDerivOn.exists_open_memLp_indicator {V : Opens E} {u : E → F}
    {D : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ V u D) {K : Set E} (hK : IsCompact K)
    (hKV : K ⊆ V) :
    ∃ δ > 0, ∃ O : Opens E, K ⊆ O ∧ (O : Set E) ⊆ V ∧ (∀ x ∈ K, ball x δ ⊆ O) ∧
      MemLp u 1 (μ.restrict O) ∧ MemLp D 1 (μ.restrict O) ∧
      MemLp ((O : Set E).indicator u) 1 μ ∧ MemLp ((O : Set E).indicator D) 1 μ ∧
      HasCompactSupport ((O : Set E).indicator u) := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  obtain ⟨O, hO⟩ : ∃ O : Opens E, (O : Set E) = thickening δ K := ⟨⟨_, isOpen_thickening⟩, rfl⟩
  have hOV : (O : Set E) ⊆ cthickening δ K := hO ▸ thickening_subset_cthickening δ K
  have hu : MemLp u 1 (μ.restrict O) := memLp_one_iff_integrable.2 <|
    (h.locallyIntegrableOn.integrableOn_compact_subset hδV hK.cthickening).mono_set hOV
  have hD : MemLp D 1 (μ.restrict O) := memLp_one_iff_integrable.2 <|
    (h.locallyIntegrableOn_deriv.integrableOn_compact_subset hδV hK.cthickening).mono_set hOV
  exact ⟨δ, hδ, O, hO ▸ self_subset_thickening hδ K, hOV.trans hδV,
    fun x hx => hO ▸ ball_subset_thickening hx δ, hu, hD,
    (memLp_indicator_iff_restrict (f := u) O.isOpen.measurableSet.nullMeasurableSet).2 hu,
    (memLp_indicator_iff_restrict (f := D) O.isOpen.measurableSet.nullMeasurableSet).2 hD,
    HasCompactSupport.intro' hK.cthickening isClosed_cthickening fun y hy =>
      indicator_of_notMem (fun hyO => hy (hOV hyO)) u⟩

end Cutoff

end TauCeti
