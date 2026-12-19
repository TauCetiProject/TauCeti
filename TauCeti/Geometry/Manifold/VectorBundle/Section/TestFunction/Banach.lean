/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Banach
public import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction

/-!
# Chart extensions of a Banach space of compactly supported maps

Let `c` be a chart of `M` whose source lies in the base set of a trivialization `e` of a vector
bundle `V`, and `L` a compact subset of the chart target. Every `C^ℓ` map `f : E → F` supported in
`L` extends through the chart and the frame, by zero outside the chart source, to a `C^ℓ` section
of `V` (`Bundle.Trivialization.chartTestSection`). This file proves that these sections, indexed
by the Banach space `TauCeti.NormedContDiffMapSupportedIn E F ℓ L` of such maps, form a jointly
`C^ℓ` family on the product of that space with `M`
(`Bundle.Trivialization.contMDiff_chartTestSection_ofSupportedIn`).

Read in the trivialization `e` on the chart source, the family is `(f, x) ↦ f (c x)`, which is
jointly `C^ℓ` because evaluation is
(`TauCeti.NormedContDiffMapSupportedIn.contDiff_eval`); outside the compact set `c.symm '' L` every
member of the family vanishes. Such families are the Banach-parametrized perturbations, supported
in a fixed compact set, to which parametric transversality and persistence results for families
indexed by Banach manifolds apply.
-/

public noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace Bundle.Trivialization

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {ℓ : ℕ} [ContMDiffVectorBundle (ℓ : ℕ∞) F V I]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) (ℓ : ℕ∞) c c.source) (hce : c.source ⊆ e.baseSet)
  {L : Compacts E} (hL : (L : Set E) ⊆ c.target)

open TauCeti.NormedContDiffMapSupportedIn in
/-- **Chart extensions form a jointly `C^ℓ` family.** Let `c` be a `C^ℓ` chart whose source lies in
the base set of the trivialization `e`, and `L` a compact subset of the chart target. The sections
obtained by extending the `C^ℓ` maps `f` supported in `L` through the chart and the frame, by zero
outside the chart source, form a jointly `C^ℓ` family indexed by the Banach space
`TauCeti.NormedContDiffMapSupportedIn E F ℓ L`. -/
theorem contMDiff_chartTestSection_ofSupportedIn :
    ContMDiff (𝓘(ℝ, TauCeti.NormedContDiffMapSupportedIn E F ℓ L).prod I) (I.prod 𝓘(ℝ, F))
      (ℓ : ℕ∞) fun z : TauCeti.NormedContDiffMapSupportedIn E F ℓ L × M ↦ TotalSpace.mk' F z.2
        ((e.chartTestSection c hc hce
          (TestFunction.ofSupportedIn hL (toContDiffMapSupportedIn z.1))).val z.2) := by
  intro z₀
  by_cases hx : z₀.2 ∈ c.symm '' L
  · -- Near a point of the chart source, the family read in `e` is `(f, x) ↦ f (c x)`.
    obtain ⟨y, hy, hyx⟩ := hx
    have hsrc : z₀.2 ∈ c.source := hyx ▸ c.map_target (hL hy)
    refine (e.contMDiffAt_iff (e.mem_source.2 (hce hsrc))).2 ⟨contMDiffAt_snd, ?_⟩
    have hev : ContMDiffAt (𝓘(ℝ, TauCeti.NormedContDiffMapSupportedIn E F ℓ L).prod I) 𝓘(ℝ, F)
        (ℓ : ℕ∞) (fun z : TauCeti.NormedContDiffMapSupportedIn E F ℓ L × M ↦ z.1 (c z.2)) z₀ :=
      ((contDiff_eval.of_le (by simp)).contMDiff.contMDiffAt).comp z₀
        (contMDiffAt_fst.prodMk_space
          ((hc.contMDiffAt (c.open_source.mem_nhds hsrc)).comp z₀ contMDiffAt_snd))
    refine hev.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hsrc)] with z hz
    rw [e.chartTestSection_apply_of_mem c hc hce _ hz,
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hce hz),
      e.continuousLinearMapAt_symmL (hce hz), TestFunction.coe_ofSupportedIn,
      coe_toContDiffMapSupportedIn]
  · -- Off the compact set `c.symm '' L`, every member of the family vanishes.
    have hclosed : IsClosed (c.symm '' L) :=
      (L.isCompact.image_of_continuousOn (c.continuousOn_symm.mono hL)).isClosed
    refine ((Bundle.contMDiff_zeroSection ℝ V).comp contMDiff_snd z₀).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hclosed.isOpen_compl.mem_nhds hx)] with z hz
    by_cases hzs : z.2 ∈ c.source
    · have hcz : c z.2 ∉ (L : Set E) := fun h ↦ hz ⟨c z.2, h, c.left_inv hzs⟩
      rw [e.chartTestSection_apply_of_mem c hc hce _ hzs, TestFunction.coe_ofSupportedIn,
        coe_toContDiffMapSupportedIn,
        TauCeti.NormedContDiffMapSupportedIn.zero_on_compl z.1 hcz, Pi.zero_apply, map_zero,
        Function.comp_apply, zeroSection]
    · rw [e.chartTestSection_apply_of_notMem c hc hce _ hzs, Function.comp_apply, zeroSection]

end Bundle.Trivialization
