/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.FrameChange
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# A chart quantization between vector bundles read in another chart and other frames

Let `M` be a manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, and let `Op_e(a)` be the quantization of a
classical symbol `a` of order `m` with values in `V →L[ℂ] W` in a chart `e` and frames `t` of `E`
and `t'` of `F`, localized by cutoffs `φ` and `ψ`
(`OpenPartialHomeomorph.sectionChartQuantization`). This file reads `Op_e(a)` in another chart `e'`
and other frames `t₂` of `E` and `t₂'` of `F`, defined over the source of `e'`: its compression

`u ↦ ρ · t₂' (Op_e(a) (t₂⁻¹ ((τ u) ∘ e'))) ∘ e'⁻¹`

by cutoffs `ρ` and `τ` in `e'` is the quantization of a symbol `b` of order `m` with

`b ∼ ∑ₖ G' (Tₖ(a) # G)` (`TauCeti.Symbol.IsAsymptoticSum`, `TauCeti.Symbol.frameChange`)

(`OpenPartialHomeomorph.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq`).
Here `κ = e ∘ e'⁻¹` is the transition map, `Tₖ(a) = χ · TauCeti.kuranishiTerm κ χ a k` is the term
of order `m - k` of the change of coordinates of `a` by `κ`, for a cutoff `χ` on the chart overlap
equal to `1` on the supports of the overlap cutoffs `Φ = ρ · (φ ∘ κ)` and `Ψ = τ · (ψ ∘ κ)`
(`OpenPartialHomeomorph.overlapCutoff`), and `G' = Φ t₂' t'⁻¹`, `G = Ψ t t₂⁻¹` are the transitions
between the frames read in `e'` and cut off by `Φ` and `Ψ`
(`OpenPartialHomeomorph.cutoffCoordChange` of `OpenPartialHomeomorph.overlapTestFunction`). So the
full symbol of a chart quantization between bundles transforms under a change of chart and frames
by the complete expansion of the change of coordinates followed by the change of frames.

This is the bundle version of
`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`, whose
proof it follows. On the overlap, the reading of the input section in the frame `t` is `G u`
composed with `κ`, so the Euclidean expansion of the change of coordinates
(`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq`)
applies to the input `G u`, and the transition `G'` takes the output from the frame `t'` to the
frame `t₂'`. The frame change of an asymptotic sum is the asymptotic sum of the frame changes
(`TauCeti.Symbol.IsAsymptoticSum.frameChange`).

## Main results

* `OpenPartialHomeomorph.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq`:
  the complete expansion of a chart quantization between bundles in another chart and other frames.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.17 and
  §18.1 (pseudodifferential operators between sections of vector bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace OpenPartialHomeomorph

variable {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t t₂ : Trivialization V (π V E)} [MemTrivializationAtlas t] [MemTrivializationAtlas t₂]
  {t' t₂' : Trivialization W (π W F)} [MemTrivializationAtlas t'] [MemTrivializationAtlas t₂']

include he he'

/-- On the chart overlap, reading in the chart `e` and the frame `t`, with the cutoff `ψ`, the
section `t₂⁻¹ ((τ u) ∘ e')` of `E` gives `G u` read through the transition map `κ = e ∘ e'⁻¹`, for
the transition `G = Ψ t t₂⁻¹` cut off by the overlap cutoff `Ψ = τ · (ψ ∘ κ)`. -/
private theorem sectionCutoffPushforwardSchwartz_chartCutoffSection_apply
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, V)) {y : CoordinateSpace n} (hy : y ∈ (e'.symm.trans e).source) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ (t₂.chartCutoffSection he' hE₂ τ u)
        ((e'.symm.trans e) y) =
      e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ) y (u y) := by
  rw [trans_source, symm_source] at hy
  have hx := e'.map_target hy.1
  rw [sectionCutoffPushforwardSchwartz_apply, coe_trans, Function.comp_apply, e.left_inv hy.2,
    t₂.chartCutoffSection_apply_of_mem he' hE₂ _ _ hx, e'.right_inv hy.1, cutoffCoordChange_apply,
    coe_overlapTestFunction, overlapCutoff_apply_of_mem he he' τ ψ hy.2]
  by_cases hψy : ψ (e (e'.symm y)) = 0
  · simp [hψy]
  have hxt : e'.symm y ∈ t.baseSet :=
    hψ ⟨_, subset_tsupport _ hψy, e.left_inv hy.2⟩
  rw [t₂.coordChangeL_apply (R := ℂ) t ⟨hE₂ hx, hxt⟩, ← t.continuousLinearMapAt_apply_of_mem
      (R := ℂ) hxt, ← Complex.coe_smul (τ y), t₂.symm_apply_smul (R := ℂ) (hE₂ hx), map_smul,
    Complex.coe_smul, smul_smul, mul_comm]

/-- Off the target of the transition map `e ∘ e'⁻¹`, the reading in `e` and `t` of the section
`t₂⁻¹ ((τ u) ∘ e')` vanishes: either `ψ` or the section does. -/
private theorem sectionCutoffPushforwardSchwartz_chartCutoffSection_eq_zero
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, V)) {z : CoordinateSpace n} (hz : z ∉ (e'.symm.trans e).target) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ (t₂.chartCutoffSection he' hE₂ τ u) z = 0 := by
  rw [sectionCutoffPushforwardSchwartz_apply]
  by_cases hz' : z ∈ e.target
  · rw [t₂.chartCutoffSection_apply_of_notMem he' hE₂ _ _ fun h ↦ hz ⟨hz', h⟩, map_zero,
      smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz' (ψ.tsupport_subset h), zero_smul]

/-- The compression to the chart `e'` and frames `t₂`, `t₂'` of a chart quantization `Op_e(a)` in
frames `t`, `t'` is `G' · (Op(a) v) ∘ κ`, where `κ = e ∘ e'⁻¹`, `G' = Φ t₂' t'⁻¹` is the transition
cut off by the overlap cutoff `Φ = ρ · (φ ∘ κ)`, and `v` is the reading of the input section in `e`
and `t`. -/
private theorem apply_sectionChartQuantization_eq_cutoffCoordChange
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (hF₂ : e'.source ⊆ t₂'.baseSet) (ρ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        (e.sectionChartQuantization he t t' φ ψ hφ hψ a s (e'.symm y)) =
      e'.cutoffCoordChange t' t₂' (overlapTestFunction he he' ρ φ) y
        (quantizeSchwartzValue a.toSymbol.coefficient
          (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) ((e'.symm.trans e) y)) := by
  rw [cutoffCoordChange_apply, coe_overlapTestFunction]
  by_cases hy : y ∈ (e'.symm.trans e).source
  swap
  · rw [overlapCutoff_apply_of_notMem he he' ρ φ hy, zero_smul]
    rw [trans_source, symm_source] at hy
    by_cases hy' : y ∈ e'.target
    · rw [sectionChartQuantization_apply_of_notMem he t t' _ _ _ _ a s fun h ↦ hy ⟨hy', h⟩,
        map_zero, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy' (ρ.tsupport_subset h), zero_smul]
  rw [trans_source, symm_source] at hy
  have hx := e'.map_target hy.1
  rw [overlapCutoff_apply_of_mem he he' ρ φ hy.2,
    sectionChartQuantization_apply_of_mem he t t' _ _ _ _ a s hy.2, coe_trans, Function.comp_apply]
  by_cases hφy : φ (e (e'.symm y)) = 0
  · simp [hφy]
  have hxt : e'.symm y ∈ t'.baseSet := hφ ⟨_, subset_tsupport _ hφy, e.left_inv hy.2⟩
  rw [t'.coordChangeL_apply (R := ℂ) t₂' ⟨hxt, hF₂ hx⟩, ← t₂'.continuousLinearMapAt_apply_of_mem
      (R := ℂ) (hF₂ hx), ← t'.symmL_apply (R := ℂ) hxt, ← Complex.coe_smul (φ _), map_smul,
    map_smul, Complex.coe_smul, smul_smul]

/-- The transition `Φ t₂ t⁻¹` from a frame `t` over `e⁻¹(supp φ)` to a frame `t₂` over the source
of `e'`, read in `e'` and cut off by the overlap cutoff `Φ = ρ · (φ ∘ e ∘ e'⁻¹)`, is smooth. -/
theorem contDiff_cutoffCoordChange_overlapTestFunction_left
    {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (ρ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ContDiff ℝ ∞ (e'.cutoffCoordChange t t₂ (overlapTestFunction he he' ρ φ)) :=
  e'.contDiff_cutoffCoordChange he'
    ((symm_image_tsupport_overlapTestFunction_subset he he' ρ φ).trans hφ)
    ((e'.symm_image_tsupport_subset_source _).trans hE₂)

/-- The transition `Ψ t t₂⁻¹` from a frame `t₂` over the source of `e'` to a frame `t` over
`e⁻¹(supp ψ)`, read in `e'` and cut off by the overlap cutoff `Ψ = τ · (ψ ∘ e ∘ e'⁻¹)`, is
smooth. -/
theorem contDiff_cutoffCoordChange_overlapTestFunction_right
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ContDiff ℝ ∞ (e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ)) :=
  e'.contDiff_cutoffCoordChange he' ((e'.symm_image_tsupport_subset_source _).trans hE₂)
    ((symm_image_tsupport_overlapTestFunction_subset he he' τ ψ).trans hψ)

/-- **The complete expansion of a chart quantization between bundles in another chart and other
frames.** Let `Op_e(a)` be the quantization of a classical symbol `a` of order `m` in the chart `e`
and frames `t` of `E` and `t'` of `F`, localized by `φ` and `ψ`, and let `e'` be a chart whose
source lies in the base sets of frames `t₂` of `E` and `t₂'` of `F`. For cutoffs `ρ`, `τ` in `e'`,
the compression `u ↦ ρ · t₂' (Op_e(a) (t₂⁻¹ ((τ u) ∘ e'))) ∘ e'⁻¹` of `Op_e(a)` is `Op(b)` for a
symbol `b` of order `m` with

`b ∼ ∑ₖ G' (Tₖ(a) # G)` (`TauCeti.Symbol.IsAsymptoticSum`, `TauCeti.Symbol.frameChange`).

Here `κ = e ∘ e'⁻¹` is the transition map, `χ` is any smooth function with compact support in the
chart overlap equal to `1` on the supports of the overlap cutoffs `Φ = ρ · (φ ∘ κ)` and
`Ψ = τ · (ψ ∘ κ)` (`OpenPartialHomeomorph.overlapCutoff`),
`Tₖ(a) = χ · TauCeti.kuranishiTerm κ χ a k` is the term of order `m - k` of the change of
coordinates of `a`, and `G' = Φ t₂' t'⁻¹` and `G = Ψ t t₂⁻¹` are the transitions between the
frames, read in `e'` and cut off by `Φ` and `Ψ` (`OpenPartialHomeomorph.cutoffCoordChange` of
`OpenPartialHomeomorph.overlapTestFunction`). This determines `b` modulo smoothing symbols. -/
theorem exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (hE₂ : e'.source ⊆ t₂.baseSet) (hF₂ : e'.source ⊆ t₂'.baseSet)
    (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) {χ : CoordinateSpace n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ (e'.symm.trans e).source)
    (hχΦ : ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1)
    (hχΨ : ∀ y ∈ tsupport (overlapCutoff he he' τ ψ), χ y = 1) :
    ∃ (b : Symbol n V W m) (s : ∀ k : ℕ, Symbol n V W (m - k)),
      (∀ k x ξ, (s k).coefficient (x, ξ) =
        χ x • kuranishiTerm (e'.symm.trans e) χ a.toSymbol.coefficient k (x, ξ)) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b)
        (fun k ↦ (s k).frameChange (e'.cutoffCoordChange t' t₂' (overlapTestFunction he he' ρ φ))
          (e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ))
          (contDiff_cutoffCoordChange_overlapTestFunction_left he he' hφ hF₂ ρ)
          (contDiff_cutoffCoordChange_overlapTestFunction_right he he' hψ hE₂ τ)
          (e'.hasCompactSupport_cutoffCoordChange _)) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient u y =
          ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
            (e.sectionChartQuantization he t t' φ ψ hφ hψ a (t₂.chartCutoffSection he' hE₂ τ u)
              (e'.symm y)) := by
  set G' := e'.cutoffCoordChange t' t₂' (overlapTestFunction he he' ρ φ)
  set G := e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ)
  have hG' : ContDiff ℝ ∞ G' :=
    contDiff_cutoffCoordChange_overlapTestFunction_left he he' hφ hF₂ ρ
  have hG : ContDiff ℝ ∞ G := contDiff_cutoffCoordChange_overlapTestFunction_right he he' hψ hE₂ τ
  have hGc : HasCompactSupport G := e'.hasCompactSupport_cutoffCoordChange _
  -- The cut-off transitions vanish where `χ ≠ 1`.
  have hχG' (y : CoordinateSpace n) (w : W) : G' y (χ y • w) = G' y w := by
    by_cases hy : overlapCutoff he he' ρ φ y = 0
    · simp [G', hy]
    · rw [hχΦ y (subset_tsupport _ hy), one_smul]
  have hχG (y : CoordinateSpace n) (v : V) : χ y • G y v = G y v := by
    by_cases hy : overlapCutoff he he' τ ψ y = 0
    · simp [G, hy]
    · rw [hχΨ y (subset_tsupport _ hy), one_smul]
  -- The Euclidean expansion of the change of coordinates by `κ`, with the cutoff `χ`.
  obtain ⟨b, s, hs, hbs, hop⟩ :=
    a.toSymbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq _
      (contDiffOn_symm_trans_of_mem_maximalAtlas he' he)
      (fun _ hz ↦ (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt)
      hχ hχc hχs hχ hχc hχs
  refine ⟨b.frameChange G' G hG' hG hGc, s, hs, ?_, fun u y ↦ ?_⟩
  · rw [← Symbol.inclusion_frameChange]
    exact hbs.frameChange hG' hG hGc
  -- The input of the change of coordinates is the Schwartz function `G u`.
  set w : 𝓢(CoordinateSpace n, V) := HasCompactSupport.toSchwartzMap
    (f := fun y ↦ G y (u y)) (hGc.mono fun y hy h ↦ hy (by simp [h]))
    (((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hG).clm_apply (u.smooth ⊤))
  have hw := hop w
    (e.sectionCutoffPushforwardSchwartz he t ψ hψ (t₂.chartCutoffSection he' hE₂ τ u))
    (fun y hy ↦ by
      rw [sectionCutoffPushforwardSchwartz_chartCutoffSection_apply he he' hψ hE₂ τ u hy]
      exact (hχG y (u y)).symm)
    (fun z hz ↦ sectionCutoffPushforwardSchwartz_chartCutoffSection_eq_zero he he' hψ hE₂ τ u hz) y
  rw [Symbol.quantizeSchwartzValue_frameChange hG' hG hGc u w fun _ ↦ rfl,
    apply_sectionChartQuantization_eq_cutoffCoordChange he he' hφ hψ a hF₂ ρ, ← hw, hχG']

end OpenPartialHomeomorph
