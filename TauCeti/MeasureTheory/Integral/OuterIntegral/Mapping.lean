/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence
public import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Extended continuous mapping for outer weak convergence

The transformation applied to a statistic often varies with the sample size. For example, the
functional delta method requires convergence of difference quotients along directions
approaching the tangent set. The statistic and the transformations need not be measurable.

* `TauCeti.TendstoInOuterDistribution.limsup_measure_preimage_le_outerLimit` bounds the limsup
  of the outer measures of the preimages `X i ⁻¹' A i` by the mass of the Kuratowski outer
  limit of the sets `A i`.
* `TauCeti.TendstoInOuterDistribution.ae_mem_innerLimit` shows that the inner limit of domains
  carrying the statistics carries their separable weak limit.
* `TauCeti.TendstoInOuterDistribution.aemeasurable_of_tendsto` gives almost everywhere
  measurability of the limit map.
* `TauCeti.TendstoInOuterDistribution.comp_of_tendsto` gives the extended
  continuous mapping theorem. The condition on the maps uses full sequences in the domains.
  The inner limit supplies the missing terms when testing a subsequence.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, 1998, Theorem 18.11(i), p. 259.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace

namespace TauCeti

section Portmanteau

variable {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [MeasurableSpace E] {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} {μ : ∀ i, Measure (Ω i)}

/-- The moving-set portmanteau bound. For arbitrary sets `A i`, the limsup of the outer
measures of `X i ⁻¹' A i` is at most the `L`-measure of the Kuratowski outer limit of `A`. -/
theorem TendstoInOuterDistribution.limsup_measure_preimage_le_outerLimit
    [TopologicalSpace E] [HasOuterApproxClosed E] [OpensMeasurableSpace E]
    [∀ i, IsFiniteMeasure (μ i)] [l.IsCountablyGenerated]
    (h : TendstoInOuterDistribution X l L μ) (A : ι → Set E) :
    limsup (fun i ↦ μ i (X i ⁻¹' A i)) l ≤ L (outerLimit l A) := by
  by_cases! hL : ¬ IsFiniteMeasure L
  · exact (h.limsup_measure_eq_zero_of_not_isFiniteMeasure hL
      (fun i ↦ X i ⁻¹' A i)).trans_le zero_le
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  let C n := closure (⋃ i ∈ s n, A i)
  have hC : Antitone C := fun _ _ hmn ↦ closure_mono (biUnion_subset_biUnion_left
    (hs.antitone hmn))
  have hlim : outerLimit l A = ⋂ n, C n := by
    simp only [hs.toHasBasis.outerLimit_eq_iInter_closure_iUnion, iInter_true, C]
  rw [hlim, hC.measure_iInter (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n ↦ le_trans ?_ (h.limsup_measure_preimage_le (F := C n) isClosed_closure)
  refine limsup_le_limsup ?_
  filter_upwards [hs.mem n] with i hi
  exact measure_mono (preimage_mono ((subset_biUnion_of_mem hi).trans subset_closure))

/-- If the limit law is concentrated on a separable set, almost every limit point can be
approximated from the domains carrying the statistics, even if the domains are nonmeasurable. -/
theorem TendstoInOuterDistribution.ae_mem_innerLimit
    [TopologicalSpace E] [PseudoMetrizableSpace E]
    [OpensMeasurableSpace E] [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure L]
    (h : TendstoInOuterDistribution X l L μ) {A : ι → Set E}
    (hA : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ∈ A i)
    {S : Set E} (hS : IsSeparable S) (hL : ∀ᵐ x ∂L, x ∈ S) :
    ∀ᵐ x ∂L, x ∈ innerLimit l A := by
  let T := S \ innerLimit l A
  have : SecondCountableTopology T := (hS.mono sdiff_subset).secondCountableTopology
  -- Each point of T has a neighbourhood missed frequently, hence a null neighbourhood.
  have hnull : Tᶜ ∈ ae L := by
    refine IsLindelof.of_coe.compl_mem_sets_of_nhdsWithin fun x hx ↦ ?_
    obtain ⟨U, hU, hmiss⟩ := not_forall₂.mp (mt mem_innerLimit_iff.mpr hx.2)
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV), compl_mem_ae_iff.2 ?_⟩
    by_contra hpos
    have hlow := tendstoInOuterDistribution_iff_le_liminf.1 h V hVo
    apply hmiss
    filter_upwards [hA, eventually_lt_of_lt_liminf (lt_of_lt_of_le (pos_of_ne_zero hpos) hlow)]
      with i hi hlt
    by_contra hempty
    have hall : X i ⁻¹' Vᶜ ∈ ae (μ i) := by
      filter_upwards [hi] with ω hω using fun hv ↦ hempty ⟨X i ω, hω, hVU hv⟩
    rw [measure_congr (ae_eq_univ.2 (mem_ae_iff.1 hall)), measure_univ, tsub_self] at hlt
    exact lt_irrefl _ hlt
  filter_upwards [hL, hnull] with x hx hx'
  by_contra hmiss
  exact hx' ⟨hx, hmiss⟩

end Portmanteau

namespace TendstoInOuterDistribution

variable {E F : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [TopologicalSpace F] [RegularSpace F] [MeasurableSpace F] [BorelSpace F]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {X : ∀ n, Ω n → E}
  {L : Measure E} [IsProbabilityMeasure L] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] (h : TendstoInOuterDistribution X atTop L μ)
  {A : ℕ → Set E} (hA : ∀ n, ∀ᵐ ω ∂μ n, X n ω ∈ A n)
  {S : Set E} (hS : IsSeparable S) (hL : ∀ᵐ x ∂L, x ∈ S)
  {g : ℕ → E → F} {f : E → F}
  (hg : ∀ x ∈ S, ∀ u : ℕ → E, (∀ n, u n ∈ A n) → Tendsto u atTop (𝓝 x) →
    Tendsto (fun n ↦ g n (u n)) atTop (𝓝 (f x)))

include h hA hS hL hg

/-- Under the sequence condition of the extended continuous mapping theorem, the limit map
is almost everywhere measurable for the limit law. -/
theorem aemeasurable_of_tendsto : AEMeasurable f L := by
  have hne (n : ℕ) := nonempty_of_nonempty_preimage (f := X n) (s := A n) (hA n).exists
  have hD := hL.and (h.ae_mem_innerLimit (.of_forall hA) hS hL)
  have hc : ContinuousOn f (S ∩ innerLimit atTop A) :=
    continuousOn_of_tendsto_on_innerLimit hne inter_subset_right fun x hx ↦ hg x hx.1
  have hm := hc.aemeasurable₀ (μ := L)
    (MeasurableSet.univ.nullMeasurableSet.congr (ae_eq_univ.2 (mem_ae_iff.1 hD)).symm)
  rwa [Measure.restrict_eq_self_of_ae_mem hD] at hm

/-- **Extended continuous mapping theorem.** Suppose the limit is concentrated on a separable
set `S`. If `g n (u n)` tends to `f x` whenever `u n ∈ A n` tends to `x ∈ S`, then the transformed
statistics converge weakly to the image under `f`. -/
theorem comp_of_tendsto :
    TendstoInOuterDistribution (fun n ω ↦ g n (X n ω)) atTop (L.map f) μ := by
  have hf := h.aemeasurable_of_tendsto hA hS hL hg
  refine tendstoInOuterDistribution_of_forall_limsup_le fun B hB ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hf hB.measurableSet]
  refine le_trans ?_ ((h.limsup_measure_preimage_le_outerLimit
    (fun n ↦ A n ∩ g n ⁻¹' B)).trans (measure_mono_ae ?_))
  · refine limsup_le_limsup (.of_forall fun n ↦ measure_mono_ae ?_)
    filter_upwards [hA n] with ω hω using fun hb ↦ ⟨hω, hb⟩
  · have hne (n : ℕ) := nonempty_of_nonempty_preimage (f := X n) (s := A n) (hA n).exists
    filter_upwards [hL, h.ae_mem_innerLimit (.of_forall hA) hS hL] with x hx hxA using
      mem_of_mem_outerLimit_inter_preimage hne hxA (hg x hx) hB

end TendstoInOuterDistribution

end TauCeti
