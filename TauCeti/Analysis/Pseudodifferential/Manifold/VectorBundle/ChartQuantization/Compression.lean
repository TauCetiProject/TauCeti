/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.FrameChange
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# A chart quantization between vector bundles read in another chart and other frames

Let `M` be a manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, and let `e`, `e'` be charts of the maximal atlas
of `M` whose sources lie in the base sets of trivializations `t`, `t₂` of `E` and `t'`, `t₂'` of
`F` respectively. A classical symbol `a` of order `m` with values in `V →L[ℂ] W` quantizes in the
chart `e` and the frames `t`, `t'`, localized by cutoffs `φ` and `ψ`, to an operator
`Op_e(a) : Γ(E) → Γ(F)` (`OpenPartialHomeomorph.sectionChartQuantization`). This file computes its
compression to the chart `e'` and the frames `t₂`, `t₂'`, by cutoffs `ρ` and `τ`,

`u ↦ ρ · t₂' (Op_e(a) (t₂⁻¹ ((τ u) ∘ e'))) ∘ e'⁻¹`,

with its complete symbol expansion
(`OpenPartialHomeomorph.exists_isAsymptoticSum_quantizeSchwartzValue_eq_sectionChartQuantization`).
It is `Op(b)` for a symbol `b` of order `m` with

`b ∼ ∑ₖ H ((Φ Tₖ(a)) # G)`,

where `κ = e ∘ e'⁻¹` is the transition map of the charts, `Φ = ρ · (φ ∘ κ)` and `Ψ = τ · (ψ ∘ κ)`
are the overlap cutoffs (`OpenPartialHomeomorph.overlapCutoff`),
`Tₖ(a) = TauCeti.kuranishiTerm κ Ψ a k` is the term of order `m - k` of the change of coordinates,
and `H(y) = χ(y) t₂' t'⁻¹`, `G(y) = χ'(y) t t₂⁻¹` at `e'⁻¹ y` are the transitions between the frames
(`OpenPartialHomeomorph.cutoffCoordChange`), cut off by cutoffs `χ`, `χ'` in `e'` equal to `1` on
the supports of `Φ` and `Ψ` and supported over the chart overlap. The term `H ((Φ Tₖ(a)) # G)` is
the frame change `TauCeti.Symbol.frameChange` of `Φ Tₖ(a)`, itself an expansion in the derivatives
of `G` (`TauCeti.Symbol.exists_coefficient_frameChange_eq_sum`). So the full symbol of `Op_e(a)` in
the second chart and frames is given by the complete coordinate expansion followed by the complete
frame expansion. This is the bundle version of
`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`.

The proof reads the input `ψ · t(s ∘ e⁻¹)` of `Op(a)`, for `s = t₂⁻¹ ((τ u) ∘ e')`, through `κ` as
`Ψ G u`, applies the change of coordinates of symbols between open sets
(`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq`) and
then changes the frames of the output by `H`.

## Main results

* `OpenPartialHomeomorph.exists_isAsymptoticSum_quantizeSchwartzValue_eq_sectionChartQuantization`:
  the compression of a chart quantization between bundles to another chart and other frames, with
  its complete expansion.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 (pseudodifferential operators between sections of vector bundles).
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
  (hE : e.source ⊆ t.baseSet) (hF : e.source ⊆ t'.baseSet)
  (hE₂ : e'.source ⊆ t₂.baseSet) (hF₂ : e'.source ⊆ t₂'.baseSet)

include he he' in
/-- **Cutoffs over the chart overlap.** For cutoffs `φ` in `e` and `ρ` in `e'`, there is a cutoff
`χ` in `e'` with `e'⁻¹(supp χ)` in the source of `e`, equal to `1` on the support of the overlap
cutoff `ρ · (φ ∘ e ∘ e'⁻¹)`. -/
theorem exists_symm_image_tsupport_subset_eq_one_overlapCutoff
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ χ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ), e'.symm '' tsupport χ ⊆ e.source ∧
      ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1 := by
  obtain ⟨-, hΦc, hΦs⟩ := overlapCutoff_spec he he' ρ φ
  obtain ⟨χ, -, hχ1, hχs⟩ := TestFunction.exists_cutoff_tsupport_subset
    (Ω := ⟨e'.target, e'.open_target⟩) (n := ⊤) hΦc.isCompact (e'.symm.trans e).open_source hΦs
    fun y hy ↦ hy.1
  exact ⟨χ, by rintro _ ⟨y, hy, rfl⟩; exact (hχs hy).2, fun y hy ↦ hχ1.self_of_nhdsSet y hy⟩

include he he' hE hE₂

/-- The reading `ψ · t(s ∘ e⁻¹)` in the chart `e` and the frame `t` of the section
`s = t₂⁻¹ ((τ u) ∘ e')` is, through the transition map `κ = e ∘ e'⁻¹`, the function `Ψ G u`, where
`Ψ = τ · (ψ ∘ κ)` is the overlap cutoff and `G(y) = χ'(y) t t₂⁻¹` the cut-off transition between
the frames, for a cutoff `χ'` equal to `1` on the support of `Ψ`. -/
private theorem sectionCutoffPushforwardSchwartz_chartCutoffSection_apply_trans
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {τ χ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hχ'τ : ∀ y ∈ tsupport (overlapCutoff he he' τ ψ), χ' y = 1) (u : 𝓢(CoordinateSpace n, V))
    {y : CoordinateSpace n} (hy : y ∈ (e'.symm.trans e).source) :
    e.sectionCutoffPushforwardSchwartz he t ψ ((e.symm_image_tsupport_subset_source ψ).trans hE)
        (t₂.chartCutoffSection he' hE₂ τ u) ((e'.symm.trans e) y) =
      overlapCutoff he he' τ ψ y • e'.cutoffCoordChange t₂ t χ' y (u y) := by
  obtain ⟨hy', hys⟩ : y ∈ e'.target ∧ e'.symm y ∈ e.source := hy
  have hxE : e'.symm y ∈ t.baseSet := hE hys
  have hxE₂ : e'.symm y ∈ t₂.baseSet := hE₂ (e'.map_target hy')
  rw [sectionCutoffPushforwardSchwartz_apply, coe_trans, Function.comp_apply, e.left_inv hys,
    t₂.chartCutoffSection_apply_of_mem he' hE₂ _ _ (e'.map_target hy'), e'.right_inv hy',
    overlapCutoff_apply_of_mem he he' τ ψ hys, ← t₂.symmL_apply (R := ℂ) hxE₂,
    ← t.continuousLinearMapAt_symmL (R := ℂ) hxE (e'.cutoffCoordChange t₂ t χ' y (u y)),
    symmL_cutoffCoordChange_apply χ' hxE₂ hxE]
  by_cases hΨ : τ y * ψ (e (e'.symm y)) = 0
  · rcases mul_eq_zero.1 hΨ with h | h <;> simp [h]
  -- Where `Ψ ≠ 0`, `χ' = 1`.
  rw [hχ'τ y (subset_tsupport _ ?_), one_smul]
  · simp only [mul_smul, ← Complex.coe_smul, map_smul, smul_comm (τ y : ℂ)]
  · rwa [Function.mem_support, overlapCutoff_apply_of_mem he he' τ ψ hys]

omit hE in
/-- The reading `ψ · t(s ∘ e⁻¹)` of the section `s = t₂⁻¹ ((τ u) ∘ e')` vanishes off the target of
the transition map `κ = e ∘ e'⁻¹`. -/
private theorem sectionCutoffPushforwardSchwartz_chartCutoffSection_eq_zero
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (u : 𝓢(CoordinateSpace n, V)) {z : CoordinateSpace n}
    (hz : z ∉ (e'.symm.trans e).target) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ (t₂.chartCutoffSection he' hE₂ τ u) z = 0 := by
  rw [sectionCutoffPushforwardSchwartz_apply]
  by_cases hzt : z ∈ e.target
  · rw [t₂.chartCutoffSection_apply_of_notMem he' hE₂ _ _ fun h ↦ hz ⟨hzt, h⟩, map_zero, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hzt (ψ.tsupport_subset h), zero_smul]

omit hE₂ in
include hF hF₂ in
/-- The cut-off transition `H(y) = χ(y) t₂' t'⁻¹` changes the frame of the output of the chart
quantization in `e`, read through `κ = e ∘ e'⁻¹` and cut off by the overlap cutoff
`Φ = ρ · (φ ∘ κ)`, from `t'` to `t₂'`. -/
private theorem cutoffCoordChange_smul_quantizeSchwartzValue_eq
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n V W m)
    {ρ χ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hχρ : ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    e'.cutoffCoordChange t' t₂' χ y (overlapCutoff he he' ρ φ y • quantizeSchwartzValue
        a.toSymbol.coefficient (e.sectionCutoffPushforwardSchwartz he t ψ
          ((e.symm_image_tsupport_subset_source ψ).trans hE) s) ((e'.symm.trans e) y)) =
      ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        (e.sectionChartQuantization he t t' φ ψ ((e.symm_image_tsupport_subset_source φ).trans hF)
          ((e.symm_image_tsupport_subset_source ψ).trans hE) a s (e'.symm y)) := by
  by_cases hy : y ∈ (e'.symm.trans e).source
  swap
  -- Off the chart overlap, `Φ = 0`, and either `ρ = 0` or the chart quantization vanishes.
  · rw [overlapCutoff_apply_of_notMem he he' ρ φ hy, zero_smul, map_zero]
    by_cases hy' : y ∈ e'.target
    · rw [sectionChartQuantization_apply_of_notMem he t t' _ _ _ _ a _
        (show e'.symm y ∉ e.source from fun h ↦ hy ⟨hy', h⟩), map_zero, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy' (ρ.tsupport_subset h), zero_smul]
  obtain ⟨hy', hys⟩ : y ∈ e'.target ∧ e'.symm y ∈ e.source := hy
  have hxF : e'.symm y ∈ t'.baseSet := hF hys
  have hxF₂ : e'.symm y ∈ t₂'.baseSet := hF₂ (e'.map_target hy')
  rw [sectionChartQuantization_apply_of_mem he t t' _ _ _ _ a _ hys,
    overlapCutoff_apply_of_mem he he' ρ φ hys,
    ← t₂'.continuousLinearMapAt_symmL (R := ℂ) hxF₂ (e'.cutoffCoordChange t' t₂' χ y _),
    symmL_cutoffCoordChange_apply χ hxF hxF₂, coe_trans, Function.comp_apply]
  by_cases hΦy : ρ y * φ (e (e'.symm y)) = 0
  · rcases mul_eq_zero.1 hΦy with h | h <;> simp [h]
  rw [hχρ y (subset_tsupport _ ?_), one_smul]
  · simp only [mul_smul, ← Complex.coe_smul, map_smul]
  · rwa [Function.mem_support, overlapCutoff_apply_of_mem he he' ρ φ hys]

/-- **A chart quantization between bundles read in another chart and other frames.** Let
`Op_e(a)` be the quantization of a classical symbol `a` of order `m` in the chart `e` and the
frames `t`, `t'`, localized by `φ` and `ψ`. Its compression

`u ↦ ρ · t₂' (Op_e(a) (t₂⁻¹ ((τ u) ∘ e'))) ∘ e'⁻¹`

to the chart `e'` and the frames `t₂`, `t₂'`, by cutoffs `ρ` and `τ`, is `Op(b)` for a symbol `b`
of order `m` with

`b ∼ ∑ₖ H ((Φ Tₖ(a)) # G)` (`TauCeti.Symbol.IsAsymptoticSum`),

where `κ = e ∘ e'⁻¹` is the transition map, `Φ = ρ · (φ ∘ κ)` and `Ψ = τ · (ψ ∘ κ)` are the overlap
cutoffs (`OpenPartialHomeomorph.overlapCutoff`), `Tₖ(a) = TauCeti.kuranishiTerm κ Ψ a k` is the
term of order `m - k` of the change of coordinates, and `H((Φ Tₖ(a)) # G)` is its frame change
(`TauCeti.Symbol.frameChange`) by the cut-off transitions `H(y) = χ(y) t₂' t'⁻¹` and
`G(y) = χ'(y) t t₂⁻¹` at `e'⁻¹ y` (`OpenPartialHomeomorph.cutoffCoordChange`). The cutoffs `χ`,
`χ'` in `e'` are any with `e'⁻¹(supp χ)`, `e'⁻¹(supp χ')` in the source of `e` and equal to `1` on
the supports of `Φ` and `Ψ`. This determines `b` modulo smoothing symbols. -/
theorem exists_isAsymptoticSum_quantizeSchwartzValue_eq_sectionChartQuantization
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n V W m)
    (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) {χ χ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hχ : e'.symm '' tsupport χ ⊆ e.source) (hχ' : e'.symm '' tsupport χ' ⊆ e.source)
    (hχρ : ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1)
    (hχ'τ : ∀ y ∈ tsupport (overlapCutoff he he' τ ψ), χ' y = 1) :
    ∃ (b : Symbol n V W m) (T : ∀ k : ℕ, Symbol n V W (m - k)),
      (∀ k x ξ, (T k).coefficient (x, ξ) = overlapCutoff he he' ρ φ x •
        kuranishiTerm (e'.symm.trans e) (overlapCutoff he he' τ ψ) a.toSymbol.coefficient k
          (x, ξ)) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b)
        (fun k ↦ (T k).frameChange (e'.cutoffCoordChange t' t₂' χ) (e'.cutoffCoordChange t₂ t χ')
          (e'.contDiff_cutoffCoordChange he' (hχ.trans hF)
            ((e'.symm_image_tsupport_subset_source χ).trans hF₂))
          (e'.contDiff_cutoffCoordChange he' ((e'.symm_image_tsupport_subset_source χ').trans hE₂)
            (hχ'.trans hE))
          (e'.hasCompactSupport_cutoffCoordChange χ')) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient u y =
          ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
            (e.sectionChartQuantization he t t' φ ψ
              ((e.symm_image_tsupport_subset_source φ).trans hF)
              ((e.symm_image_tsupport_subset_source ψ).trans hE) a
              (t₂.chartCutoffSection he' hE₂ τ u) (e'.symm y)) := by
  have hH : ContDiff ℝ ∞ (e'.cutoffCoordChange t' t₂' χ) := e'.contDiff_cutoffCoordChange he'
    (hχ.trans hF) ((e'.symm_image_tsupport_subset_source χ).trans hF₂)
  have hG : ContDiff ℝ ∞ (e'.cutoffCoordChange t₂ t χ') := e'.contDiff_cutoffCoordChange he'
    ((e'.symm_image_tsupport_subset_source χ').trans hE₂) (hχ'.trans hE)
  have hGc : HasCompactSupport (e'.cutoffCoordChange t₂ t χ') :=
    e'.hasCompactSupport_cutoffCoordChange χ'
  obtain ⟨hΦ, hΦc, hΦs⟩ := overlapCutoff_spec he he' ρ φ
  obtain ⟨hΨ, hΨc, hΨs⟩ := overlapCutoff_spec he he' τ ψ
  -- The change of coordinates by `κ`, with the output cutoff `Φ` and the input cutoff `Ψ`.
  obtain ⟨b, T, hT, hbT, hop⟩ :=
    a.toSymbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq _
      (contDiffOn_symm_trans_of_mem_maximalAtlas he' he)
      (fun _ hz ↦ (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt)
      hΦ hΦc hΦs hΨ hΨc hΨs
  refine ⟨b.frameChange _ _ hH hG hGc, T, hT, ?_, fun u y ↦ ?_⟩
  · rw [← Symbol.inclusion_frameChange hH hG hGc]
    exact hbT.frameChange hH hG hGc
  -- The input `G u` of `Op(b)`; the input of `Op(a)` is `v = ψ · t(s ∘ e⁻¹)`, with
  -- `s = t₂⁻¹ ((τ u) ∘ e')`, and `v ∘ κ = Ψ G u`.
  set v₀ : 𝓢(CoordinateSpace n, V) := HasCompactSupport.toSchwartzMap
    (f := fun y ↦ e'.cutoffCoordChange t₂ t χ' y (u y))
    (hGc.mono fun y hy h ↦ hy (by simp [h]))
    (((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hG).clm_apply (u.smooth ⊤))
  have hv₀ (y : CoordinateSpace n) : v₀ y = e'.cutoffCoordChange t₂ t χ' y (u y) := (rfl)
  have hvκ : ∀ y ∈ (e'.symm.trans e).source,
      e.sectionCutoffPushforwardSchwartz he t ψ ((e.symm_image_tsupport_subset_source ψ).trans hE)
          (t₂.chartCutoffSection he' hE₂ τ u) ((e'.symm.trans e) y) =
        overlapCutoff he he' τ ψ y • v₀ y := fun y hy ↦ by
    rw [hv₀]
    exact sectionCutoffPushforwardSchwartz_chartCutoffSection_apply_trans he he' hE hE₂ ψ hχ'τ u hy
  rw [Symbol.quantizeSchwartzValue_frameChange hH hG hGc u v₀ hv₀, ← hop v₀ _ hvκ (fun z hz ↦
    sectionCutoffPushforwardSchwartz_chartCutoffSection_eq_zero he he' hE₂ ψ _ τ u hz) y]
  exact cutoffCoordChange_smul_quantizeSchwartzValue_eq he he' hE hF hF₂ φ ψ a hχρ _ y

end OpenPartialHomeomorph
