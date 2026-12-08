/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Locality and gluing of iterated weak derivatives

A single iterated weak directional derivative can be checked on an open cover, without assuming
that intermediate weak derivatives exist. In a finite-dimensional Borel domain, local derivative
candidates then glue to a function on the ambient space that is a weak derivative on the union of
the cover; it is unique almost everywhere with respect to the measure restricted to that union.
These facts allow local Sobolev conditions of arbitrary order to be tested on relatively compact
subdomains. A single ambient-space representative that is a weak derivative on `Ω` and is locally
`Lᵖ` on `Ω` exists exactly when an `Lᵖ` derivative exists on each such subdomain, without
requiring compatible local candidates or intermediate derivatives.

The open-cover test uses the partition-of-unity localization of additive maps on test functions,
`AddMonoidHom.eq_zero_of_locally_vanishing`. Gluing uses
`TauCeti.exists_ae_eq_restrict_iSup_of_local` and uniqueness of iterated weak derivatives.

## Attribution

The proof of `TauCeti.hasWeakIteratedLineDerivOn_iff_locally` generalizes the earlier proof of
`TauCeti.hasWeakLineDerivOn_iff_locally` in `TauCeti.Analysis.Sobolev.WeakDeriv.Local` from one
direction to an arbitrary tuple of directions; the first-order theorem is now derived from it.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.1 (weak derivatives).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §2.5.
-/

public section

open MeasureTheory Set TopologicalSpace LineDeriv
open scoped Distributions ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
  {μ : Measure E} {Ω : Opens E} {u u' : E → F} {n : ℕ} {v : Fin n → E}

section Locality

variable [OpensMeasurableSpace E] [CompleteSpace F]

/-- A fixed candidate for an iterated weak derivative can be tested near every point. No
intermediate derivatives are required. Completeness also handles the empty domain. -/
theorem hasWeakIteratedLineDerivOn_iff_locally :
    HasWeakIteratedLineDerivOn μ Ω u u' v ↔
      ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧ HasWeakIteratedLineDerivOn μ V u u' v := by
  refine ⟨fun h x hx ↦ ⟨Ω, hx, h⟩, fun h ↦ ?_⟩
  have hint {w : E → F} (hw : ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧
      LocallyIntegrableOn w V μ) : LocallyIntegrableOn w Ω μ := by
    intro x hx
    obtain ⟨V, hxV, hV⟩ := hw x hx
    have hi := hV x hxV
    rw [V.isOpen.nhdsWithin_eq hxV] at hi
    exact hi.filter_mono nhdsWithin_le_nhds
  have hu := hint fun x hx ↦ let ⟨V, hxV, hV⟩ := h x hx; ⟨V, hxV, hV.locallyIntegrableOn⟩
  have hu' := hint fun x hx ↦ let ⟨V, hxV, hV⟩ := h x hx; ⟨V, hxV, hV.locallyIntegrableOn_deriv⟩
  by_cases hfd : FiniteDimensional ℝ E
  swap
  · -- Every compactly supported continuous test on an infinite-dimensional domain vanishes.
    refine hasWeakIteratedLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
    have hφ : φ = 0 := DFunLike.ext _ _ fun x ↦ congrFun
      ((φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hfd) x
    simp [hφ]
  let T : 𝓓(Ω, ℝ) →+ F := AddMonoidHom.ofClass (
    (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ u).comp
      (iteratedLineDerivOpCLM ℝ 𝓓(Ω, ℝ) v) -
    (-1 : ℝ) ^ n • TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ u')
  have hT (φ : 𝓓(Ω, ℝ)) : T φ =
      (∫ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x • u x ∂μ) -
        (-1 : ℝ) ^ n • ∫ x, φ x • u' x ∂μ := by
    simp only [T, AddMonoidHom.coe_ofClass, sub_apply,
      ContinuousLinearMap.comp_apply, iteratedLineDerivOpCLM_apply,
      TestFunction.integralAgainstBilinCLM_eq_integral hu,
      TestFunction.integralAgainstBilinCLM_eq_integral hu',
      smul_apply, ContinuousLinearMap.lsmul_apply]
  have hzero := AddMonoidHom.eq_zero_of_locally_vanishing T fun x hx ↦ ?_
  · refine hasWeakIteratedLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
    exact sub_eq_zero.1 ((hT φ).symm.trans (DFunLike.congr_fun hzero φ))
  · obtain ⟨V, hxV, hV⟩ := h x hx
    refine ⟨V, V.isOpen, hxV, fun φ hφ ↦ ?_⟩
    simp_rw [hT, TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv, sub_eq_zero]
    exact (hasWeakIteratedLineDerivOn_iff hV.locallyIntegrableOn hV.locallyIntegrableOn_deriv).1 hV
      φ φ.contDiff φ.hasCompactSupport hφ

/-- An iterated weak derivative is detected on every member of an arbitrary open cover,
including the empty cover when the codomain is complete. -/
theorem hasWeakIteratedLineDerivOn_iSup_iff {ι : Sort*} (V : ι → Opens E) :
    HasWeakIteratedLineDerivOn μ (⨆ i, V i) u u' v ↔
      ∀ i, HasWeakIteratedLineDerivOn μ (V i) u u' v := by
  refine ⟨fun h i ↦ h.mono (le_iSup V i), fun h ↦ ?_⟩
  refine hasWeakIteratedLineDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 hx
  exact ⟨V i, hxi, h i⟩

end Locality

/-- Local iterated weak derivatives along the same directions glue along any open cover.
The glued derivative agrees almost everywhere with each candidate. The cover may be uncountable
or empty; no intermediate derivatives are needed. -/
theorem exists_hasWeakIteratedLineDerivOn_iSup [FiniteDimensional ℝ E] [BorelSpace E]
    [CompleteSpace F] {ι : Type*} (V : ι → Opens E) (w : ι → E → F)
    (h : ∀ i, HasWeakIteratedLineDerivOn μ (V i) u (w i) v) :
    ∃ u' : E → F, HasWeakIteratedLineDerivOn μ (⨆ i, V i) u u' v ∧
      ∀ i, u' =ᵐ[μ.restrict (V i)] w i :=
  exists_ae_eq_restrict_iSup_of_local (fun Ω w ↦ HasWeakIteratedLineDerivOn μ Ω u w v)
    (fun h hΩ ↦ h.mono hΩ) (fun h h' ↦ h.ae_eq h') (fun h hw ↦ h.congr_ae_deriv hw)
    (fun V _ h ↦ (hasWeakIteratedLineDerivOn_iSup_iff V).2 h) V w h

/-- One ambient-space representative that is an iterated weak derivative on `Ω` and is locally
`Lᵖ` on `Ω` exists exactly when an `Lᵖ` derivative exists on every relatively compact open
subdomain. No intermediate derivatives are required, and the local candidates need not be
specified compatibly. -/
theorem exists_memLpLoc_hasWeakIteratedLineDerivOn_iff [FiniteDimensional ℝ E] [BorelSpace E]
    {p : ℝ≥0∞} (v : Fin n → E) :
    (∃ g : E → F, MemLpLoc p Ω g μ ∧ HasWeakIteratedLineDerivOn μ Ω u g v) ↔
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        ∃ g : E → F, MemLp g p (μ.restrict V) ∧ HasWeakIteratedLineDerivOn μ V u g v := by
  constructor
  · rintro ⟨g, hg, hD⟩ V hVc hVΩ
    exact ⟨g, hg.memLp_restrict_of_isCompact_closure hVc hVΩ,
      hD.mono (subset_closure.trans hVΩ)⟩
  · intro h
    have := (h ⊥ (by simp) (by simp)).choose_spec.2.completeSpace
    -- Choose a relatively compact neighborhood of each point, then glue their derivatives.
    have hnbhd (x : Ω) : ∃ V : Opens E, x.val ∈ V ∧
        IsCompact (closure (V : Set E)) ∧ closure (V : Set E) ⊆ Ω := by
      obtain ⟨V, hVo, hxV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure
        isCompact_singleton Ω.isOpen (singleton_subset_iff.2 x.property)
      exact ⟨⟨V, hVo⟩, hxV (mem_singleton x.val), hVc, hVΩ⟩
    choose V hxV hVc hVΩ using hnbhd
    choose g hg hD using fun x ↦ h (V x) (hVc x) (hVΩ x)
    have hcover : (⨆ x, V x) = Ω := by
      apply le_antisymm
      · exact iSup_le fun x ↦ subset_closure.trans (hVΩ x)
      · exact fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    obtain ⟨G, hG, hGg⟩ := exists_hasWeakIteratedLineDerivOn_iSup V g hD
    have hLp : MemLpLoc p (⨆ x, V x : Opens E) G μ := (memLpLoc_iSup_iff V).2 fun x ↦
      (hg x).memLpLoc.congr_ae (hGg x).symm
    exact ⟨G, hcover ▸ hLp, hcover ▸ hG⟩

end TauCeti
