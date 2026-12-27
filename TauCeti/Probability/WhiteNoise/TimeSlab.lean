/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Product
public import TauCeti.MeasureTheory.Function.Lp.VanishingOn
public import TauCeti.Probability.Process.TimeMeasure
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Square-integrable functions on space-time supported in a set of times

Let `ν` be a measure on a space `E`. The square-integrable functions on space-time `ℝ × E`, time
first, that vanish outside `I × E` form a subspace `TauCeti.WhiteNoise.timeSlab ν I` of
`L²(dt ⊗ ν)`. A noise on space-time is adapted to a filtration through these subspaces: at time `t`
one has seen the noise tested against functions supported in times before `t`.

This file records how the subspaces behave under the operations used for space-time white noise:
disjoint sets of times give orthogonal subspaces, the functions supported in the times after `a` are
limits of functions supported in bounded time intervals after `a`, and extension by zero in space
and translation in time are isometries that carry slabs to slabs.

## Main definitions

* `TauCeti.WhiteNoise.timeSlab ν I`: the `L²` functions on `ℝ × E` vanishing outside `I × E`.
* `TauCeti.WhiteNoise.timeTensor ν a b`: the map `φ ↦ 1_{(a, b]} ⊗ φ` from `L²(ν)` to `L²(dt ⊗ ν)`.
* `TauCeti.WhiteNoise.extendSpace ν hs`: extension by zero from `ℝ × s` to `ℝ × E`.
* `TauCeti.WhiteNoise.translateTime ν c`: the translation `φ ↦ φ(· + c, ·)`.

## Main results

* `TauCeti.WhiteNoise.inner_eq_zero_of_mem_timeSlab`: functions supported in disjoint sets of times
  are orthogonal.
* `TauCeti.WhiteNoise.timeSlab_Ioi_subset_closure`: the functions supported in the times after `a`
  are limits of functions supported in the time intervals `(a, a + n]`.
* `TauCeti.WhiteNoise.inner_timeTensor`: the inner product of `1_{(a, b]} ⊗ φ` and
  `1_{(c, d]} ⊗ ψ` is `|(a, b] ∩ (c, d]| ⟪φ, ψ⟫`.
* `TauCeti.WhiteNoise.extendSpace_mem_timeSlab_iff`,
  `TauCeti.WhiteNoise.translateTime_mem_timeSlab`: the effect of the two isometries on slabs.
* `TauCeti.WhiteNoise.measurePreserving_add_timeMeasure_prod`: counting times from `t₀` identifies
  `(t₀, t₀ + T] × E` with `(0, T] × E`, and
  `TauCeti.WhiteNoise.integral_add_timeMeasure_prod_mul` expresses the inner product in `L²(dt ⊗ ν)`
  in elapsed time.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.WhiteNoise

variable {E : Type*} [MeasurableSpace E]

/-- The square-integrable functions on space-time `ℝ × E`, time first, that vanish almost
everywhere outside `I × E`. -/
noncomputable def timeSlab (ν : Measure E) (I : Set ℝ) :
    Submodule ℝ (Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :=
  Lp.vanishingOn ℝ ℝ 2 _ (Prod.fst ⁻¹' Iᶜ)

variable {ν : Measure E} {I J : Set ℝ} {φ ψ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)}

/-- A function lies in `timeSlab ν I` when it vanishes almost everywhere at times outside `I`. -/
theorem mem_timeSlab_iff :
    φ ∈ timeSlab ν I ↔ ∀ᵐ z ∂(volume : Measure ℝ).prod ν, z.1 ∉ I → φ z = 0 :=
  Lp.mem_vanishingOn_iff

/-- Enlarging the set of times enlarges the subspace. -/
theorem timeSlab_mono : Monotone (timeSlab ν) := fun _ _ h ↦
  Lp.vanishingOn_anti (preimage_mono (compl_subset_compl.2 h))

/-- Every function is supported in the set of all times. -/
@[simp]
theorem timeSlab_univ : timeSlab ν univ = ⊤ := by
  simp [timeSlab]

/-- Functions supported in disjoint sets of times are orthogonal. -/
theorem inner_eq_zero_of_mem_timeSlab (hIJ : Disjoint I J) (hφ : φ ∈ timeSlab ν I)
    (hψ : ψ ∈ timeSlab ν J) : ⟪φ, ψ⟫ = 0 := by
  refine Lp.inner_eq_zero_of_mem_vanishingOn (𝕜 := ℝ) ?_ hφ hψ
  rw [← preimage_union, ← compl_inter, hIJ.inter_eq, compl_empty, preimage_univ]

/-- The indicator of a set of space-time points with times in `I` is supported in the times `I`. -/
theorem indicatorConstLp_mem_timeSlab {s : Set (ℝ × E)} (hs : MeasurableSet s)
    (hμs : (volume : Measure ℝ).prod ν s ≠ ∞) (h : s ⊆ Prod.fst ⁻¹' I) (c : ℝ) :
    indicatorConstLp 2 hs hμs c ∈ timeSlab ν I := by
  rw [mem_timeSlab_iff]
  filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := hs) (hμs := hμs) (c := c)]
    with z hz hzI using hz fun hzs ↦ hzI (h hzs)

/-- The functions supported in the times after `a` are limits of functions supported in the bounded
time intervals `(a, a + n]`. -/
theorem timeSlab_Ioi_subset_closure (a : ℝ) :
    (timeSlab ν (Ioi a) : Set (Lp ℝ 2 ((volume : Measure ℝ).prod ν))) ⊆
      closure (⋃ n : ℕ, timeSlab ν (Ioc a (a + n))) := by
  intro φ hφ
  have hs (n : ℕ) : MeasurableSet (Prod.fst ⁻¹' Ioi (a + n) : Set (ℝ × E)) :=
    measurable_fst measurableSet_Ioi
  have hlim := Lp.tendsto_indicatorMultiplication_compl (𝕜 := ℝ) (p := 2) (by simp) hs
    (fun m n hmn ↦ preimage_mono (Ioi_subset_Ioi (by gcongr))) ?_ φ
  · refine mem_closure_of_tendsto hlim (.of_forall fun n ↦ mem_iUnion.2 ⟨n, ?_⟩)
    rw [SetLike.mem_coe, mem_timeSlab_iff] at hφ ⊢
    filter_upwards [hφ, Lp.indicatorMultiplication_ae (𝕜 := ℝ) (hs n).compl φ] with z hz hi hzI
    rw [hi]
    by_cases hza : a < z.1
    · exact indicator_of_notMem (by simpa using fun h ↦ hzI ⟨hza, h⟩) _
    · simp [hz hza]
  · refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (z.1 - a)
    have := mem_iInter.1 hz n
    simp only [mem_preimage, mem_Ioi] at this
    linarith

section TimeTensor

variable (ν) in
/-- The map `φ ↦ 1_{(a, b]} ⊗ φ` from `L²(ν)` to the square-integrable functions on space-time. -/
noncomputable def timeTensor (a b : ℝ) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  Lp.prodMulL ℝ (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b)) (by finiteness) 1)

/-- `timeTensor ν a b φ` is the product of the indicator of `(a, b]` and `φ`. -/
theorem timeTensor_apply (a b : ℝ) (φ : Lp ℝ 2 ν) :
    timeTensor ν a b φ =
      Lp.prodMul (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b)) (by finiteness) 1) φ :=
  Lp.prodMulL_apply _ _

/-- The values of `1_{(a, b]} ⊗ φ`. -/
theorem coeFn_timeTensor (a b : ℝ) (φ : Lp ℝ 2 ν) :
    timeTensor ν a b φ =ᵐ[(volume : Measure ℝ).prod ν]
      fun z ↦ (Ioc a b).indicator (fun _ ↦ φ z.2) z.1 := by
  rw [timeTensor_apply]
  filter_upwards [Lp.coeFn_prodMul (indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      (by finiteness) 1) φ, Measure.quasiMeasurePreserving_fst.ae (indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Ioc (a := a) (b := b)) (hμs := by finiteness) (c := (1 : ℝ)))]
    with z hz hi
  rw [hz, hi]
  by_cases h : z.1 ∈ Ioc a b <;> simp [h]

/-- `1_{(a, b]} ⊗ φ` is supported in the times `(a, b]`. -/
theorem timeTensor_mem_timeSlab (a b : ℝ) (φ : Lp ℝ 2 ν) :
    timeTensor ν a b φ ∈ timeSlab ν (Ioc a b) := by
  rw [mem_timeSlab_iff]
  filter_upwards [coeFn_timeTensor a b φ] with z hz hzI
  rw [hz, indicator_of_notMem hzI]

/-- `1_{(a, b]} ⊗ 1_A` is the indicator of the rectangle `(a, b] × A`. -/
theorem timeTensor_indicatorConstLp (a b : ℝ) {A : Set E} (hA : MeasurableSet A)
    (hνA : ν A ≠ ∞) :
    timeTensor ν a b (indicatorConstLp 2 hA hνA 1) =
      indicatorConstLp 2 ((measurableSet_Ioc (a := a) (b := b)).prod hA)
        (Measure.prod_prod_ne_top (by finiteness) hνA) 1 := by
  simp [timeTensor_apply, Lp.prodMul_indicatorConstLp]

/-- `timeTensor ν a b φ` vanishes if the interval `(a, b]` is empty. -/
theorem timeTensor_eq_zero_of_le {a b : ℝ} (h : b ≤ a) (φ : Lp ℝ 2 ν) : timeTensor ν a b φ = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [coeFn_timeTensor a b φ] with z hz
  simp [hz, Ioc_eq_empty h.not_gt]

/-- Adjacent time intervals add up: `1_{(a, b]} ⊗ φ + 1_{(b, c]} ⊗ φ = 1_{(a, c]} ⊗ φ`. -/
theorem timeTensor_add_timeTensor {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (φ : Lp ℝ 2 ν) :
    timeTensor ν a b φ + timeTensor ν b c φ = timeTensor ν a c φ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (timeTensor ν a b φ) (timeTensor ν b c φ), coeFn_timeTensor a b φ,
    coeFn_timeTensor b c φ, coeFn_timeTensor a c φ] with z h h₁ h₂ h₃
  rw [h, Pi.add_apply, h₁, h₂, h₃, ← Ioc_union_Ioc_eq_Ioc hab hbc,
    indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- The inner product of `1_{(a, b]} ⊗ φ` and `1_{(c, d]} ⊗ ψ` is `|(a, b] ∩ (c, d]| ⟪φ, ψ⟫`. -/
theorem inner_timeTensor [SFinite ν] (a b c d : ℝ) (φ ψ : Lp ℝ 2 ν) :
    ⟪timeTensor ν a b φ, timeTensor ν c d ψ⟫ =
      volume.real (Ioc a b ∩ Ioc c d) * ⟪φ, ψ⟫ := by
  rw [timeTensor_apply, timeTensor_apply, Lp.inner_prodMul,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]

/-- If `φ` and `ψ` are orthogonal, so are `1_{(a, b]} ⊗ φ` and `1_{(c, d]} ⊗ ψ`. -/
theorem inner_timeTensor_eq_zero (a b c d : ℝ) {φ ψ : Lp ℝ 2 ν} (h : ⟪φ, ψ⟫ = 0) :
    ⟪timeTensor ν a b φ, timeTensor ν c d ψ⟫ = 0 := by
  by_cases hν : SFinite ν
  · rw [inner_timeTensor, h, mul_zero]
  · -- The product with a measure that is not s-finite is the zero measure.
    have hae : ae ((volume : Measure ℝ).prod ν) = ⊥ := by
      rw [Measure.prod_eq_zero_of_not_sfinite hν, ae_zero]
    exact inner_eq_zero_of_mem_timeSlab (I := ∅) (J := ∅) (by simp)
      (by simp [mem_timeSlab_iff, hae]) (by simp [mem_timeSlab_iff, hae])

end TimeTensor

section ExtendSpace

variable (ν) in
/-- Extension by zero from `ℝ × s` to `ℝ × E`, as an isometry of the spaces of square-integrable
functions. -/
noncomputable def extendSpace [SFinite ν] {s : Set E} (hs : MeasurableSet s) :
    Lp ℝ 2 ((volume : Measure ℝ).prod (ν.restrict s)) →ₗᵢ[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  (extendByZeroRestrict ℝ ((volume : Measure ℝ).prod ν)
    (MeasurableSet.univ.prod hs).nullMeasurableSet).comp
    (castLpₗᵢ (𝕜 := ℝ)
      (Measure.prod_restrict_eq_univ_prod_of_measurableSet volume ν hs)).toLinearIsometry

/-- The extension by zero of `φ` is `φ` on `ℝ × s` and `0` elsewhere. -/
theorem coeFn_extendSpace [SFinite ν] {s : Set E} (hs : MeasurableSet s)
    (φ : Lp ℝ 2 ((volume : Measure ℝ).prod (ν.restrict s))) :
    extendSpace ν hs φ =ᵐ[(volume : Measure ℝ).prod ν] (univ ×ˢ s).indicator φ := by
  refine (coeFn_extendByZeroRestrict ℝ _ _).trans (.of_eq (congrArg _ (funext fun z ↦ ?_)))
  exact coeFn_castLpₗᵢ _ _ _

/-- Extension by zero in space neither adds nor removes times. -/
@[simp]
theorem extendSpace_mem_timeSlab_iff [SFinite ν] {s : Set E} (hs : MeasurableSet s)
    {φ : Lp ℝ 2 ((volume : Measure ℝ).prod (ν.restrict s))} :
    extendSpace ν hs φ ∈ timeSlab ν I ↔ φ ∈ timeSlab (ν.restrict s) I := by
  rw [mem_timeSlab_iff, mem_timeSlab_iff, Measure.ae_prod_restrict_iff hs]
  refine Filter.eventually_congr ?_
  filter_upwards [coeFn_extendSpace hs φ] with z hz
  simp only [hz, indicator_apply_eq_zero, mem_prod, mem_univ, true_and]
  tauto

/-- Extension by zero of a product is the product with the extension by zero. -/
@[simp]
theorem extendSpace_timeTensor [SFinite ν] {s : Set E} (hs : MeasurableSet s) (a b : ℝ)
    (φ : Lp ℝ 2 (ν.restrict s)) :
    extendSpace ν hs (timeTensor (ν.restrict s) a b φ) =
      timeTensor ν a b (extendByZeroRestrict ℝ ν hs.nullMeasurableSet φ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_extendSpace hs (timeTensor (ν.restrict s) a b φ),
    (Measure.ae_prod_restrict_iff hs).1 (coeFn_timeTensor a b φ),
    coeFn_timeTensor a b (extendByZeroRestrict ℝ ν hs.nullMeasurableSet φ),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_extendByZeroRestrict ℝ hs.nullMeasurableSet φ)]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases hz : z.2 ∈ s
  · rw [indicator_of_mem (mk_mem_prod (mem_univ _) hz), h₂ hz,
      indicator_of_mem hz]
  · simp [hz, indicator]

end ExtendSpace

section TranslateTime

/-- Translation in time preserves the measure on space-time. -/
private theorem measurePreserving_translate (c : ℝ) :
    MeasurePreserving (Prod.map (· + c) id) ((volume : Measure ℝ).prod ν)
      ((volume : Measure ℝ).prod ν) :=
  (measurePreserving_add_right volume c).prodMap_of_sfinite_imp (.id ν) id

variable (ν) in
/-- Translation in time, `φ ↦ φ(· + c, ·)`, as an isometry of the square-integrable functions on
space-time. -/
noncomputable def translateTime (c : ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).prod ν) →ₗᵢ[ℝ] Lp ℝ 2 ((volume : Measure ℝ).prod ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ (Prod.map (· + c) id)
    (measurePreserving_translate c)

/-- The values of a function translated in time. -/
theorem coeFn_translateTime (c : ℝ) (φ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) :
    translateTime ν c φ =ᵐ[(volume : Measure ℝ).prod ν] fun z ↦ φ (z.1 + c, z.2) :=
  Lp.coeFn_compMeasurePreserving φ (measurePreserving_translate c)

/-- `φ(· + c, ·)` is supported in the times `t` for which `t + c` is a time of `φ`. -/
theorem translateTime_mem_timeSlab (c : ℝ) (hφ : φ ∈ timeSlab ν I) :
    translateTime ν c φ ∈ timeSlab ν ((· + c) ⁻¹' I) := by
  rw [mem_timeSlab_iff] at hφ ⊢
  filter_upwards [coeFn_translateTime c φ,
    (measurePreserving_translate c).quasiMeasurePreserving.ae hφ]
    with z hz hzI hzc
  rw [hz]
  exact hzI hzc

/-- Translation in time moves the interval: `1_{(a + c, b + c]} ⊗ φ` becomes `1_{(a, b]} ⊗ φ`. -/
@[simp]
theorem translateTime_timeTensor (a b c : ℝ) (φ : Lp ℝ 2 ν) :
    translateTime ν c (timeTensor ν (a + c) (b + c) φ) = timeTensor ν a b φ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateTime c (timeTensor ν (a + c) (b + c) φ), coeFn_timeTensor a b φ,
    (measurePreserving_translate c).quasiMeasurePreserving.ae
      (coeFn_timeTensor (a + c) (b + c) φ)] with z h₁ h₂ h₃
  rw [h₁, h₂]
  simpa [indicator_apply, Prod.map] using h₃

end TranslateTime

section ElapsedTime

variable (ν) in
/-- Counting times from `t₀` carries the time measure on `(0, T]` to Lebesgue measure on
`(t₀, t₀ + T]`, on products with `E`. -/
theorem measurePreserving_add_timeMeasure_prod (t₀ : ℝ) (T : ℝ≥0) :
    MeasurePreserving (fun z : ℝ≥0 × E ↦ (t₀ + z.1, z.2)) ((Probability.timeMeasure T).prod ν)
      (((volume : Measure ℝ).prod ν).restrict (Ioc t₀ (t₀ + T) ×ˢ univ)) := by
  by_cases hν : SFinite ν
  swap
  · -- The product with a measure that is not s-finite is the zero measure.
    exact ⟨by fun_prop, by simp [Measure.prod_eq_zero_of_not_sfinite hν]⟩
  have h₁ : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (Probability.timeMeasure T)
      (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by fun_prop, Probability.map_coe_timeMeasure T⟩
  have h₂ := (measurePreserving_add_left volume t₀).restrict_preimage
    (measurableSet_Ioc (a := t₀) (b := t₀ + T))
  rw [preimage_const_add_Ioc, sub_self, add_sub_cancel_left] at h₂
  rw [← Measure.restrict_prod_eq_prod_univ]
  exact (h₂.comp h₁).prodMap_of_sfinite_imp (.id ν) id

variable (ν) in
/-- Null sets of space-time are null sets when times are counted from `t₀`. -/
theorem quasiMeasurePreserving_add_timeMeasure_prod (t₀ : ℝ) (T : ℝ≥0) :
    QuasiMeasurePreserving (fun z : ℝ≥0 × E ↦ (t₀ + z.1, z.2))
      ((Probability.timeMeasure T).prod ν) ((volume : Measure ℝ).prod ν) :=
  (measurePreserving_add_timeMeasure_prod ν t₀ T).quasiMeasurePreserving.mono_right
    Measure.restrict_le_self.absolutelyContinuous

/-- A function in `L²(dt ⊗ ν)` is square integrable on `(0, T] × E` with times counted from `t₀`. -/
theorem memLp_add_timeMeasure_prod (φ : Lp ℝ 2 ((volume : Measure ℝ).prod ν))
    (t₀ : ℝ) (T : ℝ≥0) :
    MemLp (fun z : ℝ≥0 × E ↦ φ (t₀ + z.1, z.2)) 2 ((Probability.timeMeasure T).prod ν) :=
  ((Lp.memLp φ).restrict _).comp_measurePreserving (measurePreserving_add_timeMeasure_prod ν t₀ T)

/-- For a function supported in the times `(t₀, t₀ + T]`, the `L²` seminorm on `(0, T] × E`, with
times counted from `t₀`, is the norm in `L²(dt ⊗ ν)`. -/
theorem eLpNorm_add_timeMeasure_prod {t₀ : ℝ} {T : ℝ≥0}
    (hφ : φ ∈ timeSlab ν (Ioc t₀ (t₀ + T))) :
    eLpNorm (fun z : ℝ≥0 × E ↦ φ (t₀ + z.1, z.2)) 2 ((Probability.timeMeasure T).prod ν) =
      ‖φ‖ₑ := by
  rw [Lp.eNorm_def, ← eLpNorm_restrict_eq_of_ae_compl_eq_zero (s := Ioc t₀ (t₀ + T) ×ˢ univ)
    ((mem_timeSlab_iff.1 hφ).mono fun z hz h ↦ hz fun h' ↦ h ⟨h', mem_univ _⟩)]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable φ).restrict
    (measurePreserving_add_timeMeasure_prod ν t₀ T)

/-- If one of the two functions is supported in the times `(t₀, t₀ + T]`, the inner product in
`L²(dt ⊗ ν)` is the integral over `(0, T] × E` with times counted from `t₀`. -/
theorem integral_add_timeMeasure_prod_mul {t₀ : ℝ} {T : ℝ≥0}
    (φ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)) (hψ : ψ ∈ timeSlab ν (Ioc t₀ (t₀ + T))) :
    ∫ z, φ (t₀ + z.1, z.2) * ψ (t₀ + z.1, z.2) ∂(Probability.timeMeasure T).prod ν = ⟪φ, ψ⟫ := by
  have h := (measurePreserving_add_timeMeasure_prod ν t₀ T)
  rw [L2.inner_def, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioc t₀ (t₀ + T) ×ˢ univ),
    ← h.map_eq, integral_map h.measurable.aemeasurable]
  · simp [mul_comm]
  · rw [h.map_eq]
    exact ((Lp.aestronglyMeasurable φ).inner (Lp.aestronglyMeasurable ψ)).restrict
  · filter_upwards [mem_timeSlab_iff.1 hψ] with z hz hzs
    rw [hz fun h ↦ hzs ⟨h, mem_univ _⟩, inner_zero_right]

/-- For an interval clipped at the horizon `T`, the function `1_{(t₀ + r, t₀ + r']} ⊗ φ` is
supported in the times `(t₀, t₀ + T]`. -/
theorem timeTensor_min_mem_timeSlab (t₀ : ℝ) (r r' T : ℝ≥0) (φ : Lp ℝ 2 ν) :
    timeTensor ν (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0)) φ ∈
      timeSlab ν (Ioc t₀ (t₀ + T)) :=
  timeSlab_mono (Ioc_subset_Ioc (by simp) (by gcongr; exact min_le_right _ _))
    (timeTensor_mem_timeSlab _ _ _)

/-- The values of `1_{(t₀ + r, t₀ + r']} ⊗ φ` with times counted from `t₀`, for an interval clipped
at the horizon `T`. -/
theorem timeTensor_min_ae_eq (t₀ : ℝ) (r r' T : ℝ≥0) (φ : Lp ℝ 2 ν) :
    ∀ᵐ z ∂(Probability.timeMeasure T).prod ν,
      timeTensor ν (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0)) φ (t₀ + z.1, z.2) =
        (Ioc r r').indicator 1 z.1 * φ z.2 := by
  filter_upwards [(quasiMeasurePreserving_add_timeMeasure_prod ν t₀ T).ae
    (coeFn_timeTensor (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0)) φ),
    Probability.ae_mem_Ioc_timeMeasure_prod ν T] with z hz hzT
  have hiff : t₀ + (z.1 : ℝ) ∈ Ioc (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0)) ↔
      z.1 ∈ Ioc r r' := by
    simp only [mem_Ioc, add_lt_add_iff_left, add_le_add_iff_left, NNReal.coe_lt_coe,
      NNReal.coe_le_coe, min_lt_iff, le_min_iff, hzT.2, hzT.2.not_gt, or_false, and_true]
  rw [hz]
  by_cases hs : z.1 ∈ Ioc r r'
  · simp only [indicator_of_mem hs, indicator_of_mem (hiff.2 hs), Pi.one_apply, one_mul]
  · simp only [indicator_of_notMem hs, indicator_of_notMem (mt hiff.1 hs), zero_mul]

/-- The case of `timeTensor_min_ae_eq` where `φ` is the indicator of a set. -/
theorem timeTensor_min_indicatorConstLp_ae_eq (t₀ : ℝ) (r r' T : ℝ≥0) {A : Set E}
    (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    ∀ᵐ z ∂(Probability.timeMeasure T).prod ν,
      timeTensor ν (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0)) (indicatorConstLp 2 hA hνA 1)
        (t₀ + z.1, z.2) = (Ioc r r').indicator 1 z.1 * A.indicator 1 z.2 := by
  filter_upwards [timeTensor_min_ae_eq t₀ r r' T (indicatorConstLp 2 hA hνA 1),
    Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hνA)
      (c := (1 : ℝ)))] with z hz hzA
  rw [hz, hzA]
  simp only [Pi.one_def]

end ElapsedTime

end TauCeti.WhiteNoise
