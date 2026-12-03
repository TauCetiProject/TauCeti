/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.FrameChange
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization

/-!
# Changing the frames of a chart quantization between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, and let `e` be a chart of the maximal atlas of
`M`. A classical symbol `a` with values in `V →L[ℂ] W` is quantized in the chart `e` and frames
`t₁` of `E` and `t₁'` of `F`, localized by cutoffs `φ` and `ψ`
(`OpenPartialHomeomorph.sectionChartQuantization`), as the operator

`s ↦ t₁'⁻¹ (φ · Op(a) (ψ · t₁(s ∘ e⁻¹)))`

read through the chart. This file shows that reading the same operator in other frames `t₂` of `E`
and `t₂'` of `F` replaces `a` by its frame change by the transition maps of the frames: with
cutoffs `φ'` and `ψ'` equal to `1` on the supports of `φ` and `ψ`, the operator above is exactly
the chart quantization in the frames `t₂` and `t₂'` of

`Φ (a # Ψ)`, where `Φ(y) = φ(y) t₂' t₁'⁻¹` and `Ψ(y) = ψ(y) t₁ t₂⁻¹` at `e⁻¹ y`

(`OpenPartialHomeomorph.sectionChartQuantization_eq_sectionChartQuantization_frameChange`). Here
`Φ (a # Ψ)` is the classical symbol `TauCeti.ClassicalSymbol.frameChange`, whose quantization is
`u ↦ Φ · Op(a) (Ψ u)`. The cut-off transition maps are
`OpenPartialHomeomorph.cutoffCoordChange`; they are smooth and compactly supported on `ℝⁿ` when
`e⁻¹(supp ψ)` lies in the base sets of both frames
(`OpenPartialHomeomorph.contDiff_cutoffCoordChange`).

This is the frame transformation law of the full symbol of a pseudodifferential operator between
vector bundles. Its principal symbol is `Φ(y) σ(a)(y, ξ) Ψ(y)`
(`TauCeti.ClassicalSymbol.coefficient_principal_frameChange`), the transformation law of a function
on the cotangent bundle with values in `Hom(E, F)`. The lower order terms of the expansion of
`Φ (a # Ψ)` involve the derivatives of `Ψ`
(`TauCeti.Symbol.exists_coefficient_frameChange_eq`), so the full symbol is not intrinsic: two
local symbols of one operator in different frames are related by this transformation, not by
equality.

## Main definitions

* `OpenPartialHomeomorph.cutoffCoordChange`: the transition `y ↦ ψ(y) t₂ t₁⁻¹` from the frame `t₁`
  to the frame `t₂` at `e⁻¹ y`, cut off by `ψ`.

## Main results

* `OpenPartialHomeomorph.contDiff_cutoffCoordChange`,
  `OpenPartialHomeomorph.hasCompactSupport_cutoffCoordChange`: the cut-off transition is smooth and
  compactly supported.
* `OpenPartialHomeomorph.sectionChartQuantization_eq_sectionChartQuantization_frameChange`: the
  change of frames of a chart quantization.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace OpenPartialHomeomorph

variable (e : OpenPartialHomeomorph M (CoordinateSpace n))

/-! ### Cut-off transition maps between frames -/

section CoordChange

variable (t₁ t₂ : Trivialization V (π V E)) [MemTrivializationAtlas t₁]
  [MemTrivializationAtlas t₂]

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The **transition from the frame `t₁` to the frame `t₂`, read in the chart `e` and cut off by
`ψ`**: the family `y ↦ ψ(y) t₂ t₁⁻¹` of complex-linear maps of the model fibre, given by the
coordinate change `Bundle.Trivialization.coordChangeL` at `e⁻¹ y`. Where `ψ(y) ≠ 0` and `e⁻¹ y`
lies in both base sets, it sends the coordinates of a vector in the frame `t₁` to its coordinates
in the frame `t₂`. -/
def cutoffCoordChange (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : CoordinateSpace n → V →L[ℂ] V :=
  fun y ↦ ψ y • (t₁.coordChangeL ℂ t₂ (e.symm y) : V →L[ℂ] V)

variable {e t₁ t₂}

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
@[simp]
theorem cutoffCoordChange_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (y : CoordinateSpace n)
    (v : V) :
    e.cutoffCoordChange t₁ t₂ ψ y v = ψ y • t₁.coordChangeL ℂ t₂ (e.symm y) v :=
  (rfl)

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The cut-off transition is compactly supported, since `ψ` is. -/
theorem hasCompactSupport_cutoffCoordChange (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    HasCompactSupport (e.cutoffCoordChange t₁ t₂ ψ) :=
  ψ.hasCompactSupport.smul_right

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The cut-off transition takes the reading `ψ' t₁ w` of a vector `w` of the fibre at `e⁻¹ y`
in the frame `t₁`, for a cutoff `ψ'` equal to `1` on the support of `ψ`, to its reading
`ψ t₂ w` in the frame `t₂`. -/
theorem cutoffCoordChange_apply_smul_continuousLinearMapAt {ψ ψ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ₁ : e.symm '' tsupport ψ ⊆ t₁.baseSet) (hψ₂ : e.symm '' tsupport ψ ⊆ t₂.baseSet)
    (hψψ' : ∀ y ∈ tsupport ψ, ψ' y = 1) (y : CoordinateSpace n) (w : E (e.symm y)) :
    e.cutoffCoordChange t₁ t₂ ψ y (ψ' y • t₁.continuousLinearMapAt ℂ (e.symm y) w) =
      ψ y • t₂.continuousLinearMapAt ℂ (e.symm y) w := by
  by_cases hy : ψ y = 0
  · simp [hy]
  have hyψ : y ∈ tsupport ψ := subset_tsupport _ hy
  have hb₁ := hψ₁ (mem_image_of_mem _ hyψ)
  have hb₂ := hψ₂ (mem_image_of_mem _ hyψ)
  rw [cutoffCoordChange_apply, hψψ' y hyψ, one_smul, t₁.coordChangeL_apply (R := ℂ) t₂ ⟨hb₁, hb₂⟩,
    ← t₁.symmL_apply (R := ℂ) hb₁, t₁.symmL_continuousLinearMapAt hb₁,
    t₂.continuousLinearMapAt_apply_of_mem (R := ℂ) hb₂]

variable [FiniteDimensional ℂ V] (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
include he

/-- **The cut-off transition is smooth** when `e⁻¹(supp ψ)` lies in the base sets of both
frames. -/
theorem contDiff_cutoffCoordChange {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ₁ : e.symm '' tsupport ψ ⊆ t₁.baseSet) (hψ₂ : e.symm '' tsupport ψ ⊆ t₂.baseSet) :
    ContDiff ℝ ∞ (e.cutoffCoordChange t₁ t₂ ψ) := by
  obtain ⟨ρ, hρ, hρψ⟩ := e.exists_tsupport_subset_eq_one he ψ t₁.open_baseSet hψ₁
  set b := Module.finBasis ℂ V
  -- The values on the basis vectors are readings of cut-off frame sections of `t₁`.
  have hval (i : Fin (Module.finrank ℂ V)) (y : CoordinateSpace n) :
      e.cutoffCoordChange t₁ t₂ ψ y (b i) =
        e.sectionCutoffPushforwardSchwartz he t₂ ψ hψ₂ (t₁.cutoffFrameSection ρ hρ (b i)) y := by
    rw [sectionCutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameSection_apply,
      cutoffCoordChange_apply]
    by_cases hy : ψ y = 0
    · simp [hy]
    have hyψ : y ∈ tsupport ψ := subset_tsupport _ hy
    have hb₁ := hψ₁ (mem_image_of_mem _ hyψ)
    have hb₂ := hψ₂ (mem_image_of_mem _ hyψ)
    rw [hρψ y hyψ, one_smul, t₁.coordChangeL_apply (R := ℂ) t₂ ⟨hb₁, hb₂⟩,
      t₂.continuousLinearMapAt_apply_of_mem (R := ℂ) hb₂]
  -- A family of linear maps of `V` is smooth when its values on a basis are.
  have h : e.cutoffCoordChange t₁ t₂ ψ = fun y ↦ ∑ i, (b.coord i).toContinuousLinearMap.smulRight
      (e.sectionCutoffPushforwardSchwartz he t₂ ψ hψ₂ (t₁.cutoffFrameSection ρ hρ (b i)) y) := by
    funext y
    ext v
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul, ← hval, sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  rw [h]
  exact ContDiff.sum fun i _ ↦ ((ContinuousLinearMap.smulRightL (𝕜 := ℂ) (𝕜₂ := ℂ) (S := ℂ)
    (E := V) (F := V) (b.coord i).toContinuousLinearMap).restrictScalars ℝ).contDiff.comp
      (SchwartzMap.smooth _ ⊤)

end CoordChange

/-! ### Changing the frames of a chart quantization -/

section FrameChange

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] in
/-- If a cutoff `φ'` in the chart target is equal to `1` on the support of `φ`, then `e⁻¹(supp φ)`
lies in every set containing `e⁻¹(supp φ')`, for instance in the base set of a frame in which
`φ'` localizes. -/
theorem symm_image_tsupport_subset_of_forall_eq_one
    {e : OpenPartialHomeomorph M (CoordinateSpace n)} {φ φ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {U : Set M} (hφ' : e.symm '' tsupport φ' ⊆ U)
    (hφφ' : ∀ y ∈ tsupport φ, φ' y = 1) : e.symm '' tsupport φ ⊆ U :=
  (image_mono fun y hy ↦ subset_tsupport _ (by simp [hφφ' y hy])).trans hφ'

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {e}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t₁ t₂ : Trivialization V (π V E)} [MemTrivializationAtlas t₁] [MemTrivializationAtlas t₂]
  {t₁' t₂' : Trivialization W (π W F)} [MemTrivializationAtlas t₁'] [MemTrivializationAtlas t₂']
  {φ ψ φ' ψ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
include he

/-- **Changing the frames of a chart quantization.** Let `t₁`, `t₂` be frames of `E` and `t₁'`,
`t₂'` frames of `F` in their atlases, with `e⁻¹(supp ψ)` in the base set of `t₁` and `e⁻¹(supp φ)`
in that of `t₁'`, and let `φ'`, `ψ'` be cutoffs in the chart target equal to `1` on the supports of
`φ` and `ψ`, with `e⁻¹(supp φ')` in the base set of `t₂'` and `e⁻¹(supp ψ')` in that of `t₂`.
Then the chart quantization of a classical symbol `a` in the frames `t₁`, `t₁'` with the cutoffs
`φ`, `ψ` is the chart quantization in the frames `t₂`, `t₂'` with the cutoffs `φ'`, `ψ'` of the
frame change `Φ (a # Ψ)` of `a` by the cut-off transitions `Φ(y) = φ(y) t₂' t₁'⁻¹` and
`Ψ(y) = ψ(y) t₁ t₂⁻¹` (`OpenPartialHomeomorph.cutoffCoordChange`). -/
theorem sectionChartQuantization_eq_sectionChartQuantization_frameChange
    (hφ₁ : e.symm '' tsupport φ ⊆ t₁'.baseSet) (hψ₁ : e.symm '' tsupport ψ ⊆ t₁.baseSet)
    (hφ' : e.symm '' tsupport φ' ⊆ t₂'.baseSet) (hψ' : e.symm '' tsupport ψ' ⊆ t₂.baseSet)
    (hφφ' : ∀ y ∈ tsupport φ, φ' y = 1) (hψψ' : ∀ y ∈ tsupport ψ, ψ' y = 1)
    (a : ClassicalSymbol n V W m) :
    e.sectionChartQuantization he t₁ t₁' φ ψ hφ₁ hψ₁ a =
      e.sectionChartQuantization he t₂ t₂' φ' ψ' hφ' hψ'
        (a.frameChange (e.cutoffCoordChange t₁' t₂' φ) (e.cutoffCoordChange t₂ t₁ ψ)
          (e.contDiff_cutoffCoordChange he hφ₁
            (symm_image_tsupport_subset_of_forall_eq_one hφ' hφφ'))
          (e.contDiff_cutoffCoordChange he
            (symm_image_tsupport_subset_of_forall_eq_one hψ' hψψ') hψ₁)
          (e.hasCompactSupport_cutoffCoordChange ψ)) := by
  have hφ₂ := symm_image_tsupport_subset_of_forall_eq_one hφ' hφφ'
  have hψ₂ := symm_image_tsupport_subset_of_forall_eq_one hψ' hψψ'
  ext s x
  by_cases hx : x ∈ e.source
  swap
  · rw [sectionChartQuantization_apply_of_notMem he _ _ _ _ _ _ _ _ hx,
      sectionChartQuantization_apply_of_notMem he _ _ _ _ _ _ _ _ hx]
  -- The transition `Ψ` takes the reading of `s` in the frame `t₂` to its reading in `t₁`.
  rw [sectionChartQuantization_apply_of_mem he _ _ _ _ _ _ _ _ hx,
    sectionChartQuantization_apply_of_mem he _ _ _ _ _ _ _ _ hx,
    ClassicalSymbol.quantizeSchwartzValue_frameChange _ _ _ _ _ _ _
      (e.sectionCutoffPushforwardSchwartz he t₁ ψ hψ₁ s) fun y ↦ by
        rw [sectionCutoffPushforwardSchwartz_apply, sectionCutoffPushforwardSchwartz_apply,
          cutoffCoordChange_apply_smul_continuousLinearMapAt hψ₂ hψ₁ hψψ']]
  -- The transition `Φ` takes the output from the frame `t₁'` to the frame `t₂'`.
  set A := quantizeSchwartzValue a.toSymbol.coefficient
    (e.sectionCutoffPushforwardSchwartz he t₁ ψ hψ₁ s) (e x)
  by_cases hφx : φ (e x) = 0
  · simp [hφx]
  have hxφ : e x ∈ tsupport φ := subset_tsupport _ hφx
  have hmem (U : Set M) (hU : e.symm '' tsupport φ ⊆ U) : x ∈ U :=
    hU ⟨e x, hxφ, e.left_inv hx⟩
  -- The real scalar `φ(e x)` passes through `t₁'` and `t₂'`, read as real-linear
  -- trivializations.
  have hx₁ := hmem _ hφ₁
  have hx₂ := hmem _ hφ₂
  rw [t₁'.symmL_apply (R := ℂ) hx₁, ← t₁'.symmL_apply (R := ℝ) hx₁,
    ContinuousLinearMap.map_smul (t₁'.symmL ℝ x) (φ (e x)) A, t₁'.symmL_apply (R := ℝ) hx₁,
    ← t₁'.symmL_apply (R := ℂ) hx₁]
  rw [cutoffCoordChange_apply, hφφ' _ hxφ, one_smul, e.left_inv hx,
    t₁'.coordChangeL_apply (R := ℂ) t₂' ⟨hx₁, hx₂⟩, ← t₁'.symmL_apply (R := ℂ) hx₁,
    ← t₂'.continuousLinearMapAt_apply_of_mem (R := ℝ) hx₂, t₂'.symmL_apply (R := ℂ) hx₂,
    ← t₂'.symmL_apply (R := ℝ) hx₂, ContinuousLinearMap.map_smul (t₂'.symmL ℝ x),
    t₂'.symmL_continuousLinearMapAt hx₂]

end FrameChange

end OpenPartialHomeomorph
