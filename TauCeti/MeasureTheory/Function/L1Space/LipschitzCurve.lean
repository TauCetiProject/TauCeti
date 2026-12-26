/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.VectorMeasure
public import TauCeti.MeasureTheory.Function.MetricDerivative.StieltjesMeasure

/-!
# Lipschitz curves and operators on `L¹` of an interval

Let `a ≤ b` and let `X` be a Banach space. Bounded operators `T : L¹(a, b) → X` on scalar `L¹`
are the same as Lipschitz curves `f : [a, b] → X` up to an additive constant, through the
increment formula

  `T 𝟙_(s, t] = f t - f s`  for `a ≤ s ≤ t ≤ b`,

and the operator norm `‖T‖` is the least Lipschitz constant of `f`. With the normalization
`f a = 0` this is a bijection between bounded operators on `L¹(a, b)` and Lipschitz curves on
`[a, b]` vanishing at `a`, isometric for the least Lipschitz constant. The scalars of `L¹` may be
any nontrivially normed field which is a normed `ℝ`-algebra acting compatibly on `X`, such as
`ℝ` or `ℂ`.

* A curve `f` that is `K`-Lipschitz on `[a, b]` defines the operator
  `LipschitzOnWith.incrementCLM`, integration against the finite-horizon Stieltjes vector measure
  of `f`, whose variation is at most `K` times Lebesgue measure. It is the only bounded operator
  with the increments of `f` (`LipschitzOnWith.eq_incrementCLM_iff`), and its norm is the least
  Lipschitz constant of `f` on `[a, b]` (`LipschitzOnWith.isLeast_nnnorm_incrementCLM`).
* Conversely, every bounded operator `T` is the increment operator of its primitive
  `t ↦ T 𝟙_(a, t]` (`ContinuousLinearMap.eq_incrementCLM`), which is Lipschitz with constant
  `‖T‖` on the whole line (`ContinuousLinearMap.lipschitzWith_apply_indicatorConstLp_Ioc`).

## Main declarations

* `LipschitzOnWith.incrementCLM`: the operator on `L¹(a, b)` given by the increments of a curve
  that is Lipschitz on `[a, b]`.
* `LipschitzOnWith.incrementCLM_indicatorConstLp_Ioc`: it sends `𝟙_(s, t]` to `f t - f s`.
* `LipschitzOnWith.toVectorMeasure_incrementCLM`: its vector measure is the finite-horizon
  Stieltjes vector measure of `f`.
* `LipschitzOnWith.eq_incrementCLM_iff`: a bounded operator is the increment operator of `f`
  if and only if it has the increments of `f`.
* `LipschitzOnWith.isLeast_nnnorm_incrementCLM`: the norm of the increment operator is the least
  Lipschitz constant of `f` on `[a, b]`.
* `ContinuousLinearMap.lipschitzWith_apply_indicatorConstLp_Ioc` and
  `ContinuousLinearMap.eq_incrementCLM`: every bounded operator on `L¹(a, b)` is the increment
  operator of its primitive, which is Lipschitz with constant `‖T‖`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Section 2.5 (Lipschitz curves and operators on `L¹`).
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, AMS, 1977,
  Chapter III, §1.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {a b : ℝ} (T : Lp 𝕜 1 (volume.restrict (Ioc a b)) →L[𝕜] X)

/-- The value of a bounded operator on `L¹(a, b)` on `𝟙_(s, t]`, for `s ≤ t`, is the increment of
its primitive `t ↦ T 𝟙_(a, t]`. -/
theorem apply_indicatorConstLp_Ioc_eq_sub {s t : ℝ} (hst : s ≤ t) :
    T (indicatorConstLp 1 measurableSet_Ioc.nullMeasurableSet
        (measure_ne_top (volume.restrict (Ioc a b)) (Ioc s t)) (1 : 𝕜)) =
      T (indicatorConstLp 1 measurableSet_Ioc.nullMeasurableSet
          (measure_ne_top (volume.restrict (Ioc a b)) (Ioc a t)) (1 : 𝕜)) -
        T (indicatorConstLp 1 measurableSet_Ioc.nullMeasurableSet
          (measure_ne_top (volume.restrict (Ioc a b)) (Ioc a s)) (1 : 𝕜)) := by
  rw [← T.toVectorMeasure_apply measurableSet_Ioc, ← T.toVectorMeasure_apply measurableSet_Ioc,
    ← T.toVectorMeasure_apply measurableSet_Ioc]
  rcases le_total a s with has | hsa
  · rw [← Ioc_union_Ioc_eq_Ioc has hst,
      VectorMeasure.of_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc measurableSet_Ioc,
      add_sub_cancel_left]
  · -- For `s ≤ a` the vector measure of `T`, which is carried by `(a, b]`, does not see `(s, a]`.
    have h : Ioc s t ∩ Ioc a b = Ioc a t ∩ Ioc a b := by
      ext x
      simp only [mem_inter_iff, mem_Ioc]
      grind
    rw [Ioc_eq_empty (not_lt.2 hsa), VectorMeasure.empty, sub_zero,
      ← T.restrict_toVectorMeasure measurableSet_Ioc,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc, h]

/-- The primitive `t ↦ T 𝟙_(a, t]` of a bounded operator `T` on `L¹(a, b)` is Lipschitz on the
whole line, with constant `‖T‖`. -/
theorem lipschitzWith_apply_indicatorConstLp_Ioc :
    LipschitzWith ‖T‖₊ fun t ↦ T (indicatorConstLp 1 measurableSet_Ioc.nullMeasurableSet
      (measure_ne_top (volume.restrict (Ioc a b)) (Ioc a t)) (1 : 𝕜)) := by
  intro t s
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm, edist_comm t]
    exact this s t (le_of_not_ge hst)
  -- The increment is the value of the vector measure of `T` on `(a, t] \ (a, s] ⊆ (s, t]`.
  have hsub : Ioc a t \ Ioc a s ⊆ Ioc s t := fun x hx ↦
    ⟨lt_of_not_ge fun hxs ↦ hx.2 ⟨hx.1.1, hxs⟩, hx.1.2⟩
  simp only [eDist_eq_eNorm_sub, ← T.toVectorMeasure_apply measurableSet_Ioc]
  rw [← VectorMeasure.of_sdiff measurableSet_Ioc measurableSet_Ioc
    (Ioc_subset_Ioc_right hst), Real.eNorm_eq_ofReal (sub_nonneg.2 hst), ← Real.volume_Ioc]
  calc ‖T.toVectorMeasure (Ioc a t \ Ioc a s)‖ₑ
      ≤ T.toVectorMeasure.variation (Ioc a t \ Ioc a s) :=
        VectorMeasure.eNorm_measure_le_variation _ _
    _ ≤ (‖T‖₊ • volume.restrict (Ioc a b)) (Ioc a t \ Ioc a s) :=
        T.variation_toVectorMeasure_le _
    _ ≤ ‖T‖₊ * volume (Ioc s t) := by
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
        exact mul_le_mul_right ((Measure.restrict_apply_le _ _).trans (measure_mono hsub)) _

end ContinuousLinearMap

namespace LipschitzOnWith

/-- A curve that is Lipschitz on `[a, b]` is continuous within `[x, b]` at each `x ∈ [a, b]`. -/
private theorem continuousWithinAt_Icc_right {X : Type*} [PseudoEMetricSpace X] {f : ℝ → X}
    {K : ℝ≥0} {a b : ℝ} (hf : LipschitzOnWith K f (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousWithinAt f (Icc x b) x :=
  (hf.continuousOn x hx).mono (Icc_subset_Icc_left hx.1)

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
  {f : ℝ → X} {K : ℝ≥0} {a b : ℝ}

variable (𝕜) in
/-- The bounded operator on `L¹(a, b)` given by the increments of a curve `f` that is
`K`-Lipschitz on `[a, b]`: it sends `𝟙_(s, t]` to `f t - f s` for `a ≤ s ≤ t ≤ b`
(`LipschitzOnWith.incrementCLM_indicatorConstLp_Ioc`), and it is the only bounded operator doing
so (`LipschitzOnWith.eq_incrementCLM_iff`). In particular it does not depend on the constant `K`.
It is integration against the finite-horizon Stieltjes vector measure of `f`. -/
def incrementCLM (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b) :
    Lp 𝕜 1 (volume.restrict (Ioc a b)) →L[𝕜] X :=
  VectorMeasure.integralL1CLM 𝕜 _ (hf.variation_vectorMeasureIcc_le
    ((hf.locallyBoundedVariationOn a b (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)).mono
      (subset_inter subset_rfl subset_rfl)) hab)

/-- The increment operator of `f` sends the indicator of `(s, t]` to `f t - f s`, for
`a ≤ s ≤ t ≤ b`. -/
@[simp]
theorem incrementCLM_indicatorConstLp_Ioc (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    hf.incrementCLM 𝕜 hab (indicatorConstLp 1 measurableSet_Ioc.nullMeasurableSet
      (measure_ne_top (volume.restrict (Ioc a b)) (Ioc s t)) 1) = f t - f s := by
  have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  rw [incrementCLM, VectorMeasure.integralL1CLM_indicatorConstLp _ measurableSet_Ioc, one_smul,
    BoundedVariationOn.vectorMeasureIcc_Ioc _ hab (hf.continuousWithinAt_Icc_right hs)
      (hf.continuousWithinAt_Icc_right ht') hs ht' ht.1]

/-- The vector measure of the increment operator of `f` is the finite-horizon Stieltjes vector
measure of `f`. -/
theorem toVectorMeasure_incrementCLM (hf : LipschitzOnWith K f (Icc a b))
    (hBV : BoundedVariationOn f (Icc a b)) (hab : a ≤ b) :
    (hf.incrementCLM 𝕜 hab).toVectorMeasure = hBV.vectorMeasureIcc hab :=
  VectorMeasure.toVectorMeasure_integralL1CLM _

/-- A bounded operator on `L¹(a, b)` is the increment operator of `f` if and only if it sends
the indicator of `(s, t]` to `f t - f s` whenever `a ≤ s ≤ t ≤ b`. -/
theorem eq_incrementCLM_iff (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b)
    {T : Lp 𝕜 1 (volume.restrict (Ioc a b)) →L[𝕜] X} :
    T = hf.incrementCLM 𝕜 hab ↔ ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      T (indicatorConstLp 1 measurableSet_Ioc.nullMeasurableSet
        (measure_ne_top (volume.restrict (Ioc a b)) (Ioc s t)) 1) = f t - f s := by
  refine ⟨fun h s hs t ht ↦ h ▸ hf.incrementCLM_indicatorConstLp_Ioc hab hs ht, fun h ↦ ?_⟩
  -- Both operators have the finite-horizon Stieltjes measure of `f` as their vector measure.
  refine ContinuousLinearMap.toVectorMeasure_injective ?_
  rw [incrementCLM, VectorMeasure.toVectorMeasure_integralL1CLM]
  refine (BoundedVariationOn.eq_vectorMeasureIcc_iff _ hab
    (fun _ hx ↦ hf.continuousWithinAt_Icc_right hx) _).2
    ⟨T.restrict_toVectorMeasure measurableSet_Ioc, fun x hx ↦ ?_⟩
  rw [T.toVectorMeasure_apply measurableSet_Ioc]
  exact h a (left_mem_Icc.2 hab) x hx

/-- The increment operator of a `K`-Lipschitz curve has norm at most `K`. -/
theorem nnnorm_incrementCLM_le (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b) :
    ‖hf.incrementCLM 𝕜 hab‖₊ ≤ K :=
  VectorMeasure.norm_integralL1CLM_le _

/-- The increment operator of `f` is determined by `f`, not by the Lipschitz constant used to
construct it. -/
theorem incrementCLM_congr {K' : ℝ≥0} (hf : LipschitzOnWith K f (Icc a b))
    (hf' : LipschitzOnWith K' f (Icc a b)) (hab : a ≤ b) :
    hf.incrementCLM 𝕜 hab = hf'.incrementCLM 𝕜 hab :=
  (hf'.eq_incrementCLM_iff hab).2 fun _ hs _ ht ↦ hf.incrementCLM_indicatorConstLp_Ioc hab hs ht

/-- The curve `f` is Lipschitz on `[a, b]` with constant the norm of its increment operator. -/
theorem lipschitzOnWith_nnnorm_incrementCLM (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b) :
    LipschitzOnWith ‖hf.incrementCLM 𝕜 hab‖₊ f (Icc a b) := by
  set T := hf.incrementCLM 𝕜 hab
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [edist_comm, edist_comm s]
    exact this ht hs (le_of_not_ge hst)
  -- Compare the increments of `f` with those of the primitive of `T`, which is `‖T‖`-Lipschitz.
  have hinc := T.apply_indicatorConstLp_Ioc_eq_sub hst
  rw [hf.incrementCLM_indicatorConstLp_Ioc hab hs ⟨hst, ht.2⟩] at hinc
  rw [edist_comm, eDist_eq_eNorm_sub, hinc, ← eDist_eq_eNorm_sub, edist_comm s]
  exact T.lipschitzWith_apply_indicatorConstLp_Ioc.edist_le_mul t s

/-- **Lipschitz curves and operators on `L¹`.** The norm of the increment operator of `f` is the
least Lipschitz constant of `f` on `[a, b]`. -/
theorem isLeast_nnnorm_incrementCLM (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b) :
    IsLeast {k : ℝ≥0 | LipschitzOnWith k f (Icc a b)} ‖hf.incrementCLM 𝕜 hab‖₊ :=
  ⟨hf.lipschitzOnWith_nnnorm_incrementCLM hab, fun _ hk ↦ by
    rw [hf.incrementCLM_congr hk hab]
    exact hk.nnnorm_incrementCLM_le hab⟩

end LipschitzOnWith

namespace ContinuousLinearMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] {a b : ℝ}

/-- Every bounded operator `T` on `L¹(a, b)` is the increment operator of its primitive
`t ↦ T 𝟙_(a, t]`. -/
theorem eq_incrementCLM (T : Lp 𝕜 1 (volume.restrict (Ioc a b)) →L[𝕜] X) (hab : a ≤ b) :
    T = (T.lipschitzWith_apply_indicatorConstLp_Ioc.lipschitzOnWith (s := Icc a b)).incrementCLM
      𝕜 hab :=
  (LipschitzOnWith.eq_incrementCLM_iff _ hab).2 fun _ _ _ ht ↦
    T.apply_indicatorConstLp_Ioc_eq_sub ht.1

end ContinuousLinearMap
