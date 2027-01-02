/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Comass
public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# Measurable and locally `Lᵖ` differential forms

Let `ω` be a rough form on a manifold `M` modelled on a real normed space `E`, with values in a
normed space `F`. Its coordinate expression in the preferred chart at `x₀`,
`TauCeti.RoughForm.inChartAt ω x₀`, is a map from `E` to the normed space `E [⋀^Fin k]→L[ℝ] F`, read
on the chart target. The form is

* *chart measurable*, `TauCeti.IsChartMeasurableForm I ω`, when each of these expressions is almost
  everywhere strongly measurable on the chart target, and
* *locally `Lᵖ`*, `TauCeti.MemLpLocForm I p ω`, when each of them is locally `Lᵖ` there,

for the measure `volume` on the model. Neither a metric nor a measure on `M` enters.

Both notions are closed under linear operations, linear maps of the coefficients, wedge products and
multiplication by functions.

## Main results

* `TauCeti.isChartMeasurableForm_ofFunction_iff`, `TauCeti.memLpLocForm_ofFunction_iff`: on forms of
  degree zero these are the notions for functions.
* `TauCeti.isChartMeasurableForm_modelWithCornersSelf_iff`,
  `TauCeti.memLpLocForm_modelWithCornersSelf_iff`: for a form on a normed space, read as a map into
  the alternating forms on that space, these are the notions on the whole space.
* `TauCeti.IsChartMeasurableForm.wedgeWith`, `TauCeti.MemLpLocForm.wedgeWith`: wedge products of
  chart measurable forms are chart measurable, and **Hölder's inequality**: the wedge product of a
  locally `Lᵖ` and a locally `L^q` form is locally `Lʳ` for `1/r = 1/p + 1/q`.
* `TauCeti.IsChartMeasurableForm.congr_ae`, `TauCeti.MemLpLocForm.congr_ae`: both notions are
  unchanged when the form is changed on a null set of `M` (`TauCeti.Manifold.ae`).
* `TauCeti.IsSmoothForm.memLpLocForm`: continuous forms are locally `Lᵖ` for every `p`.
* `TauCeti.IsChartMeasurableForm.isChartAEMeasurableMap_comass`: the comass of a chart measurable
  form, for compatible continuous tangent norms, is measurable.
* `TauCeti.memLpLocForm_iff_memLpLocM_comass`: **the `Lᵖ` characterization.** A chart measurable
  form is locally `Lᵖ` exactly when its comass is a locally `Lᵖ` function. In particular the
  condition on the comass does not depend on the tangent norms.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M F G F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {k l : ℕ} {p q r : ℝ≥0∞} {ω η : RoughForm I M F k}

variable (I) in
/-- A rough form on a manifold is *chart measurable* when its coordinate expression in every
preferred chart is almost everywhere strongly measurable on the chart target for the measure
`volume` on the model. -/
def IsChartMeasurableForm (ω : RoughForm I M F k) : Prop :=
  ∀ x₀ : M, AEStronglyMeasurable (ω.inChartAt x₀) (volume.restrict (extChartAt I x₀).target)

variable (I) in
/-- A rough form on a manifold is *locally `Lᵖ`* when its coordinate expression in every preferred
chart is locally `Lᵖ` on the chart target for the measure `volume` on the model. -/
def MemLpLocForm (p : ℝ≥0∞) (ω : RoughForm I M F k) : Prop :=
  ∀ x₀ : M, MemLpLoc p (extChartAt I x₀).target (ω.inChartAt x₀)

/-- Unfolding characterization of `IsChartMeasurableForm`. -/
theorem isChartMeasurableForm_iff : IsChartMeasurableForm I ω ↔ ∀ x₀ : M,
    AEStronglyMeasurable (ω.inChartAt x₀) (volume.restrict (extChartAt I x₀).target) :=
  Iff.rfl

/-- Unfolding characterization of `MemLpLocForm`. -/
theorem memLpLocForm_iff : MemLpLocForm I p ω ↔
    ∀ x₀ : M, MemLpLoc p (extChartAt I x₀).target (ω.inChartAt x₀) :=
  Iff.rfl

/-- A form is locally `L¹` exactly when its coordinate expression in every preferred chart is
locally integrable on the chart target. -/
theorem memLpLocForm_one_iff [LocallyCompactSpace E] : MemLpLocForm I 1 ω ↔
    ∀ x₀ : M, LocallyIntegrableOn (ω.inChartAt x₀) (extChartAt I x₀).target :=
  memLpLocForm_iff.trans <| forall_congr' fun x₀ ↦
    memLpLoc_one_iff_locallyIntegrableOn (isLocallyClosed_extChartAt_target x₀)

/-- A form on a normed space seen as a manifold over itself is chart measurable exactly when it is
almost everywhere strongly measurable as a map into the alternating forms on that space. -/
theorem isChartMeasurableForm_modelWithCornersSelf_iff {ω : RoughForm 𝓘(ℝ, E) E F k} :
    IsChartMeasurableForm 𝓘(ℝ, E) ω ↔
      AEStronglyMeasurable (β := E [⋀^Fin k]→L[ℝ] F) ω volume := by
  simp only [isChartMeasurableForm_iff, RoughForm.inChartAt_modelSpace,
    extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ, forall_const]

/-- A form on a normed space seen as a manifold over itself is locally `Lᵖ` exactly when it is
locally `Lᵖ` on the whole space as a map into the alternating forms on that space. -/
theorem memLpLocForm_modelWithCornersSelf_iff {ω : RoughForm 𝓘(ℝ, E) E F k} :
    MemLpLocForm 𝓘(ℝ, E) p ω ↔ MemLpLoc (F := E [⋀^Fin k]→L[ℝ] F) p univ ω := by
  simp only [memLpLocForm_iff, RoughForm.inChartAt_modelSpace, extChartAt_model_space_eq_id,
    PartialEquiv.refl_target, forall_const]

/-! ### Algebraic operations -/

/-- The zero form is chart measurable. -/
@[simp]
theorem isChartMeasurableForm_zero : IsChartMeasurableForm I (0 : RoughForm I M F k) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_zero]
  exact aestronglyMeasurable_zero

/-- Sums of chart measurable forms are chart measurable. -/
theorem IsChartMeasurableForm.add (hω : IsChartMeasurableForm I ω)
    (hη : IsChartMeasurableForm I η) : IsChartMeasurableForm I (ω + η) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_add]
  exact (hω x₀).add (hη x₀)

/-- The negative of a chart measurable form is chart measurable. -/
theorem IsChartMeasurableForm.neg (hω : IsChartMeasurableForm I ω) :
    IsChartMeasurableForm I (-ω) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_neg]
  exact (hω x₀).neg

/-- Differences of chart measurable forms are chart measurable. -/
theorem IsChartMeasurableForm.sub (hω : IsChartMeasurableForm I ω)
    (hη : IsChartMeasurableForm I η) : IsChartMeasurableForm I (ω - η) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_sub]
  exact (hω x₀).sub (hη x₀)

/-- Real multiples of chart measurable forms are chart measurable. -/
theorem IsChartMeasurableForm.const_smul (hω : IsChartMeasurableForm I ω) (c : ℝ) :
    IsChartMeasurableForm I (c • ω) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_smul]
  exact (hω x₀).const_smul c

/-- Continuous linear maps of the coefficients preserve chart measurability. -/
theorem IsChartMeasurableForm.mapCoeff (hω : IsChartMeasurableForm I ω) (L : F →L[ℝ] G) :
    IsChartMeasurableForm I (RoughForm.mapCoeff L ω) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_mapCoeff]
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin k) L).continuous
    |>.comp_aestronglyMeasurable (hω x₀)

/-- The zero form is locally `Lᵖ`. -/
@[simp]
theorem memLpLocForm_zero : MemLpLocForm I p (0 : RoughForm I M F k) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_zero]
  exact memLpLoc_zero

/-- Sums of locally `Lᵖ` forms are locally `Lᵖ`. -/
theorem MemLpLocForm.add (hω : MemLpLocForm I p ω) (hη : MemLpLocForm I p η) :
    MemLpLocForm I p (ω + η) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_add]
  exact (hω x₀).add (hη x₀)

/-- The negative of a locally `Lᵖ` form is locally `Lᵖ`. -/
theorem MemLpLocForm.neg (hω : MemLpLocForm I p ω) : MemLpLocForm I p (-ω) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_neg]
  exact (hω x₀).neg

/-- Differences of locally `Lᵖ` forms are locally `Lᵖ`. -/
theorem MemLpLocForm.sub (hω : MemLpLocForm I p ω) (hη : MemLpLocForm I p η) :
    MemLpLocForm I p (ω - η) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_sub]
  exact (hω x₀).sub (hη x₀)

/-- Real multiples of locally `Lᵖ` forms are locally `Lᵖ`. -/
theorem MemLpLocForm.const_smul (hω : MemLpLocForm I p ω) (c : ℝ) :
    MemLpLocForm I p (c • ω) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_smul]
  exact (hω x₀).const_smul c

/-- Continuous linear maps of the coefficients preserve locally `Lᵖ` forms. -/
theorem MemLpLocForm.mapCoeff (hω : MemLpLocForm I p ω) (L : F →L[ℝ] G) :
    MemLpLocForm I p (RoughForm.mapCoeff L ω) := fun x₀ ↦ by
  rw [RoughForm.inChartAt_mapCoeff]
  exact (hω x₀).clm_comp (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin k) L)

/-- Decreasing the exponent preserves locally `Lᵖ` forms. -/
theorem MemLpLocForm.mono_exponent [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hω : MemLpLocForm I p ω) (hqp : q ≤ p) : MemLpLocForm I q ω :=
  fun x₀ ↦ (hω x₀).mono_exponent hqp

/-- A locally `Lᵖ` form is chart measurable. -/
theorem MemLpLocForm.isChartMeasurableForm [FiniteDimensional ℝ E]
    (hω : MemLpLocForm I p ω) : IsChartMeasurableForm I ω :=
  fun x₀ ↦ (hω x₀).aestronglyMeasurable_restrict (isLocallyClosed_extChartAt_target x₀)

/-! ### Forms of degree zero -/

/-- The degree-zero form of a function `a` is chart measurable exactly when `a` is almost everywhere
strongly measurable in every preferred chart. -/
theorem isChartMeasurableForm_ofFunction_iff {a : M → F} :
    IsChartMeasurableForm I (RoughForm.ofFunction I a) ↔ ∀ x₀ : M, AEStronglyMeasurable
      (a ∘ (extChartAt I x₀).symm) (volume.restrict (extChartAt I x₀).target) := by
  refine isChartMeasurableForm_iff.trans (forall_congr' fun x₀ ↦ ?_)
  rw [RoughForm.inChartAt_ofFunction]
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).isometry.isEmbedding
    |>.aestronglyMeasurable_comp_iff

/-- The degree-zero form of a function is locally `Lᵖ` exactly when the function is. -/
@[simp]
theorem memLpLocForm_ofFunction_iff {a : M → F} :
    MemLpLocForm I p (RoughForm.ofFunction I a) ↔ MemLpLocM I p a := by
  refine memLpLocForm_iff.trans (.trans (forall_congr' fun x₀ ↦ ?_) memLpLocM_iff.symm)
  rw [RoughForm.inChartAt_ofFunction]
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv
    |>.comp_memLpLoc_iff

/-! ### Products -/

/-- The wedge product of chart measurable forms, for a bounded bilinear pairing of the coefficients,
is chart measurable. -/
theorem IsChartMeasurableForm.wedgeWith {φ : RoughForm I M F₁ k} {ψ : RoughForm I M F₂ l}
    (hφ : IsChartMeasurableForm I φ) (hψ : IsChartMeasurableForm I ψ)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) : IsChartMeasurableForm I (φ.wedgeWith μ ψ) := fun x₀ ↦ by
  simpa only [← RoughForm.inChartAt_wedgeWith, ContinuousAlternatingMap.pairedWedgeCLM_apply] using
    (ContinuousAlternatingMap.pairedWedgeCLM μ).aestronglyMeasurable_comp₂ (hφ x₀) (hψ x₀)

/-- **Hölder's inequality** for wedge products: for `1/r = 1/p + 1/q` and a bounded bilinear pairing
of the coefficients, the wedge product of a locally `Lᵖ` and a locally `L^q` form is locally `Lʳ`.
Continuous forms are locally `L^∞` (`TauCeti.IsSmoothForm.memLpLocForm`). -/
theorem MemLpLocForm.wedgeWith [ENNReal.HolderTriple p q r] {φ : RoughForm I M F₁ k}
    {ψ : RoughForm I M F₂ l} (hφ : MemLpLocForm I p φ) (hψ : MemLpLocForm I q ψ)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) : MemLpLocForm I r (φ.wedgeWith μ ψ) := fun x₀ ↦ by
  simpa only [← RoughForm.inChartAt_wedgeWith, ContinuousAlternatingMap.pairedWedgeCLM_apply] using
    ((hφ x₀).clm_comp (ContinuousAlternatingMap.pairedWedgeCLM μ)).clm_apply (r := r) (hψ x₀)

/-- The product of a chart measurable form with a chart almost-everywhere measurable real function
is chart measurable. -/
theorem IsChartMeasurableForm.fun_smul {a : M → ℝ} (hω : IsChartMeasurableForm I ω)
    (ha : IsChartAEMeasurableMap I a) : IsChartMeasurableForm I (fun x ↦ a x • ω x) := fun x₀ ↦ by
  rw [funext (RoughForm.inChartAt_fun_smul a ω x₀)]
  exact (isChartAEMeasurableMap_iff.1 ha x₀).aestronglyMeasurable.smul (hω x₀)

/-- **Hölder's inequality** for multiplication by functions: for `1/r = 1/p + 1/q`, the product of a
locally `Lᵖ` real function and a locally `L^q` form is locally `Lʳ`. -/
theorem MemLpLocForm.fun_smul [ENNReal.HolderTriple p q r] {a : M → ℝ} (hω : MemLpLocForm I q ω)
    (ha : MemLpLocM I p a) : MemLpLocForm I r (fun x ↦ a x • ω x) := fun x₀ ↦ by
  rw [funext (RoughForm.inChartAt_fun_smul a ω x₀)]
  exact ((memLpLocM_iff.1 ha x₀).clm_comp (ContinuousLinearMap.lsmul ℝ ℝ)).clm_apply (r := r)
    (hω x₀)

/-- Multiplication by a continuous real function preserves locally `Lᵖ` forms. -/
theorem MemLpLocForm.continuous_smul [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {a : M → ℝ} (hω : MemLpLocForm I p ω)
    (ha : Continuous a) : MemLpLocForm I p (fun x ↦ a x • ω x) :=
  hω.fun_smul (p := ∞) ha.memLpLocM

/-! ### Continuous forms and changes on null sets -/

section Manifold

variable [BorelSpace E] [IsManifold I 1 M]

/-- A continuous form is locally `Lᵖ` for every exponent. -/
theorem IsSmoothForm.memLpLocForm [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {n : WithTop ℕ∞} (hω : IsSmoothForm I n ω) : MemLpLocForm I p ω :=
  fun x₀ ↦ (hω.continuousOn_inChartAt x₀).memLpLoc

/-- A continuous form is chart measurable. -/
theorem IsSmoothForm.isChartMeasurableForm [SecondCountableTopology E]
    {n : WithTop ℕ∞} (hω : IsSmoothForm I n ω) : IsChartMeasurableForm I ω :=
  fun x₀ ↦ (hω.continuousOn_inChartAt x₀).aestronglyMeasurable (measurableSet_extChartAt_target x₀)

section Haar

variable [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- Forms that agree almost everywhere on `M` have coordinate expressions that agree almost
everywhere on the chart targets. -/
theorem RoughForm.inChartAt_ae_eq (h : ∀ᶠ x in Manifold.ae I M, ω x = η x) (x₀ : M) :
    ω.inChartAt x₀ =ᵐ[volume.restrict (extChartAt I x₀).target] η.inChartAt x₀ := by
  refine (ae_restrict_iff' (measurableSet_extChartAt_target x₀)).2 ?_
  filter_upwards [Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x₀) volume]
    with y hy hyt
  have hy' : ω ((extChartAt I x₀).symm y) = η ((extChartAt I x₀).symm y) := hy hyt
  ext v
  rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply, hy']

/-- Changing a form on a null set of `M` keeps chart measurability. -/
theorem IsChartMeasurableForm.congr_ae (hω : IsChartMeasurableForm I ω)
    (h : ∀ᶠ x in Manifold.ae I M, ω x = η x) : IsChartMeasurableForm I η :=
  fun x₀ ↦ (hω x₀).congr (RoughForm.inChartAt_ae_eq h x₀)

/-- Changing a form on a null set of `M` keeps it locally `Lᵖ`. -/
theorem MemLpLocForm.congr_ae (hω : MemLpLocForm I p ω)
    (h : ∀ᶠ x in Manifold.ae I M, ω x = η x) : MemLpLocForm I p η :=
  fun x₀ ↦ (hω x₀).congr_ae (RoughForm.inChartAt_ae_eq h x₀)

end Haar

/-! ### The comass -/

variable {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)}

/-- **Measurability of the comass.** For compatible continuous tangent norms, the comass of a chart
measurable form is chart almost-everywhere measurable. -/
theorem IsChartMeasurableForm.isChartAEMeasurableMap_comass [SecondCountableTopology E]
    (hω : IsChartMeasurableForm I ω) (hν : IsContinuousTangentNorm I M ν) :
    IsChartAEMeasurableMap I (RoughForm.comass ν ω) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ AEStronglyMeasurable.aemeasurable ?_
  have hT := measurableSet_extChartAt_target (I := I) x₀
  -- The comass is a continuous function of the point and of the coordinate expression.
  refine ((continuousOn_extChartAt_symm x₀).aestronglyMeasurable_comp₂ hT
    (G := fun x (Ω : E [⋀^Fin k]→L[ℝ] F) ↦ (chartNorm ν x₀ x).comass Ω.toAlternatingMap)
    (fun y hy Ω ↦ ?_) (hω x₀)).congr
    (ae_restrict_of_forall_mem hT fun y hy ↦ (RoughForm.comass_extChartAt_symm ω hy).symm)
  exact RoughForm.tendsto_comass_chartNorm hν (extChartAt_symm_mem_chart_source hy)
    (continuous_fst.tendsto (_, Ω)) (continuous_snd.tendsto (_, Ω))

/-- **The `Lᵖ` characterization.** For compatible continuous tangent norms, a chart measurable form
is locally `Lᵖ` exactly when its comass is a locally `Lᵖ` function. -/
theorem memLpLocForm_iff_memLpLocM_comass [SecondCountableTopology E]
    (hω : IsChartMeasurableForm I ω) (hν : IsContinuousTangentNorm I M ν) :
    MemLpLocForm I p ω ↔ MemLpLocM I p (RoughForm.comass ν ω) := by
  refine memLpLocForm_iff.trans (.trans (forall_congr' fun x₀ ↦ ?_) memLpLocM_iff.symm)
  have hcomass := (isChartAEMeasurableMap_iff.1 (hω.isChartAEMeasurableMap_comass hν)
    x₀).aestronglyMeasurable
  have hsub {y : E} {V : Set E} (hV : V ∈ 𝓝[(extChartAt I x₀).target] y) :
      ∃ W ∈ 𝓝[(extChartAt I x₀).target] y, W ⊆ (extChartAt I x₀).target ∩ V ∧ MeasurableSet W := by
    obtain ⟨O, hO, hyO, hOV⟩ := mem_nhdsWithin.1 hV
    exact ⟨_, inter_mem_nhdsWithin _ (hO.mem_nhds hyO), fun z hz ↦ ⟨hz.1, hOV ⟨hz.2, hz.1⟩⟩,
      (measurableSet_extChartAt_target x₀).inter hO.measurableSet⟩
  constructor <;> refine fun h ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_
  all_goals
    obtain ⟨C, hC⟩ := RoughForm.exists_bounds_comass hν F k hy
    obtain ⟨W, hW, hWs, hWm⟩ := hsub hC
    refine ⟨W, hW, ?_⟩
  · refine ((h.mono_set fun z hz ↦ (hWs hz).1).const_smul C).of_le
      (hcomass.mono_set fun z hz ↦ (hWs hz).1) (ae_restrict_of_forall_mem hWm fun z hz ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (RoughForm.comass_nonneg ω _), Pi.smul_apply,
      norm_smul]
    exact ((hWs hz).2 ω).2.trans (by gcongr; exact Real.le_norm_self C)
  · refine ((h.mono_set fun z hz ↦ (hWs hz).1).const_smul C).of_le
      ((hω x₀).mono_set fun z hz ↦ (hWs hz).1) (ae_restrict_of_forall_mem hWm fun z hz ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Function.comp_apply,
      Real.norm_of_nonneg (RoughForm.comass_nonneg ω _)]
    exact ((hWs hz).2 ω).1.trans
      (mul_le_mul_of_nonneg_right (Real.le_norm_self C) (RoughForm.comass_nonneg ω _))

end Manifold

end TauCeti
