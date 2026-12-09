/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Sets.Opens

/-!
# Locality of iterated weak derivatives

An iterated weak derivative `TauCeti.HasWeakIteratedLineDerivOn` is a local notion. A fixed
candidate is a weak derivative on `Ω` along `v` as soon as it is one near every point of `Ω`
(`TauCeti.hasWeakIteratedLineDerivOn_iff_locally`), and in particular weak derivatives on the
members of an open cover are weak derivatives on its union
(`TauCeti.hasWeakIteratedLineDerivOn_iSup_iff`). On a finite-dimensional domain the local
derivatives need not be given by one candidate in advance: by uniqueness they agree almost
everywhere on overlaps and glue to a weak derivative on the union
(`TauCeti.exists_hasWeakIteratedLineDerivOn_iSup`). Consequently a single ambient-space
representative that is a weak derivative on `Ω` and is locally `Lᵖ` on `Ω` exists exactly when an
`Lᵖ` derivative exists on each relatively compact open subdomain
(`TauCeti.exists_memLpLoc_hasWeakIteratedLineDerivOn_iff`), without requiring compatible local
candidates or intermediate derivatives.

These are the iterated counterparts of the first-order results of
`TauCeti.Analysis.Sobolev.WeakDeriv.Local`, which are derived from them at order one, and they make
membership in the Sobolev classes `TauCeti.MemWkp` local.

## Main results

* `TauCeti.hasWeakIteratedLineDerivOn_iff_locally`: neighbourhood locality of a fixed candidate.
* `TauCeti.hasWeakIteratedLineDerivOn_iSup_iff`: open-cover locality.
* `TauCeti.exists_hasWeakIteratedLineDerivOn_iSup`: gluing local iterated weak derivatives up to
  almost-everywhere equality.
* `TauCeti.exists_memLpLoc_hasWeakIteratedLineDerivOn_iff`: a locally `Lᵖ` iterated weak
  derivative on `Ω` exists iff an `Lᵖ` one exists on every relatively compact open subdomain.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.1 (weak derivatives).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §2.5.

## Attribution

As for first-order weak derivatives, open-cover locality uses the partition-of-unity localization
`AddMonoidHom.eq_zero_of_locally_vanishing` for test functions, and the gluing of derivative fields
uses `TauCeti.exists_ae_eq_restrict_iSup_of_local`.
-/

public section

open MeasureTheory TopologicalSpace LineDeriv
open scoped Distributions ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u u' : E → F} {n : ℕ} {v : Fin n → E}

section OpenCover

variable [OpensMeasurableSpace E] [CompleteSpace F]

/-- A fixed candidate iterated weak derivative can be checked on open neighbourhoods of each
point. Neither the measure nor the neighbourhoods need be finite. -/
theorem hasWeakIteratedLineDerivOn_iff_locally :
    HasWeakIteratedLineDerivOn μ Ω u u' v ↔
      ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧ HasWeakIteratedLineDerivOn μ V u u' v := by
  refine ⟨fun h x hx ↦ ⟨Ω, hx, h⟩, fun h ↦ ?_⟩
  have hu : LocallyIntegrableOn u Ω μ := locallyIntegrableOn_of_forall_exists_mem_nhdsWithin
    fun x hx ↦ let ⟨V, hxV, hV⟩ := h x hx
      ⟨V, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hxV), hV.locallyIntegrableOn⟩
  have hu' : LocallyIntegrableOn u' Ω μ := locallyIntegrableOn_of_forall_exists_mem_nhdsWithin
    fun x hx ↦ let ⟨V, hxV, hV⟩ := h x hx
      ⟨V, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hxV), hV.locallyIntegrableOn_deriv⟩
  by_cases hfd : FiniteDimensional ℝ E
  swap
  · -- Without finite dimension there are no nonzero test functions.
    refine hasWeakIteratedLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
    have hzero (ψ : 𝓓(Ω, ℝ)) : (ψ : E → ℝ) = 0 :=
      (ψ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ ψ.continuous).resolve_right hfd
    simp [hzero φ, hzero (∂^{v} φ)]
  -- The defect of the integration-by-parts identity, as an additive map on test functions.
  let T : 𝓓(Ω, ℝ) →+ F := AddMonoidHom.ofClass (
    (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ u).comp
      (iteratedLineDerivOpCLM ℝ 𝓓(Ω, ℝ) v) -
    (-1 : ℝ) ^ n • TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ u')
  have hT (φ : 𝓓(Ω, ℝ)) : T φ = (∫ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x • u x ∂μ) -
      (-1 : ℝ) ^ n • ∫ x, (φ : E → ℝ) x • u' x ∂μ := by
    simp only [T, AddMonoidHom.coe_ofClass, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      iteratedLineDerivOpCLM_apply, TestFunction.integralAgainstBilinCLM_eq_integral hu,
      TestFunction.integralAgainstBilinCLM_eq_integral hu', ContinuousLinearMap.lsmul_apply]
  have hzero := AddMonoidHom.eq_zero_of_locally_vanishing T fun x hx ↦ ?_
  · refine hasWeakIteratedLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu, hu', fun φ ↦ ?_⟩
    have hφ := DFunLike.congr_fun hzero φ
    rw [hT, AddMonoidHom.zero_apply] at hφ
    exact sub_eq_zero.1 hφ
  · obtain ⟨V, hxV, hV⟩ := h x hx
    refine ⟨V, V.isOpen, hxV, fun φ hφ ↦ ?_⟩
    let ψ : 𝓓(V, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have hψ := hV.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul ψ
    simp only [TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv] at hψ
    rw [hT]
    simp only [TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv]
    exact sub_eq_zero.2 hψ

/-- Iterated weak derivatives are local on arbitrary unions of open sets. The completeness
assumption also covers the empty indexed family. -/
theorem hasWeakIteratedLineDerivOn_iSup_iff {ι : Sort*} (V : ι → Opens E) :
    HasWeakIteratedLineDerivOn μ (⨆ i, V i) u u' v ↔
      ∀ i, HasWeakIteratedLineDerivOn μ (V i) u u' v := by
  refine ⟨fun h i ↦ h.mono (le_iSup V i), fun h ↦ ?_⟩
  refine hasWeakIteratedLineDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨i, hxi⟩ : ∃ i, x ∈ V i := by
    simpa only [← SetLike.mem_coe, Opens.coe_iSup, Set.mem_iUnion] using hx
  exact ⟨V i, hxi, h i⟩

end OpenCover

section Gluing

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F]

/-- **Local iterated weak derivatives glue** along any open cover. The glued derivative agrees
almost everywhere with each local one; overlap compatibility follows from uniqueness of weak
derivatives. The cover may be uncountable or empty. -/
theorem exists_hasWeakIteratedLineDerivOn_iSup {ι : Type*} (V : ι → Opens E) (w : ι → E → F)
    (h : ∀ i, HasWeakIteratedLineDerivOn μ (V i) u (w i) v) :
    ∃ u' : E → F, HasWeakIteratedLineDerivOn μ (⨆ i, V i) u u' v ∧
      ∀ i, u' =ᵐ[μ.restrict (V i)] w i :=
  exists_ae_eq_restrict_iSup_of_local (fun Ω w ↦ HasWeakIteratedLineDerivOn μ Ω u w v)
    (fun h hΩ ↦ h.mono hΩ) (fun h h' ↦ h.ae_eq h') (fun h hw ↦ h.congr_ae_deriv hw)
    (fun V _ h ↦ (hasWeakIteratedLineDerivOn_iSup_iff V).2 h) V w h

end Gluing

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
    choose V hxV hVΩ hVc using fun x : Ω ↦ Opens.exists_mem_and_isCompact_closure x.property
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
