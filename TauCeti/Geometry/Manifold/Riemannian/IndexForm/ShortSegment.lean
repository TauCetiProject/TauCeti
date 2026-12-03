/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Piecewise
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
import TauCeti.Analysis.InnerProductSpace.Young
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Uniqueness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound

/-!
# Positivity of the index form on short segments

Let `W` be a tangent field along a curve `γ` with a continuous piecewise `C¹` lift on `[a, b]` and
`W(a) = 0`. Metric compatibility gives `(‖W‖²)' = 2 ⟪D_t W, W⟫` on each smooth piece, and since
`‖W‖²` is continuous these glue to `‖W(t)‖² = ∫_a^t 2 ⟪D_t W, W⟫`. So for every `ε > 0` and
`t ∈ [a, b]`

`‖W(t)‖² ≤ ε ∫_a^b ‖W‖² + ε⁻¹ ∫_a^b ‖D_t W‖²`.

Integrating over `[a, b]` with `ε = (2 (b - a))⁻¹` gives the **Poincaré inequality along a curve**

`∫_a^b ‖W‖² ≤ 4 (b - a)² ∫_a^b ‖D_t W‖²`,

and then the pointwise bound `‖W(t)‖² ≤ 4 (b - a) ∫_a^b ‖D_t W‖²`. Only one end of the interval
needs to be fixed.

If the curvature term of the index form is bounded by `⟪R(W, γ') γ', W⟫ ≤ C ‖W‖²` with `C ≥ 0`,
the index form is therefore bounded below by `(1 - 4 C (b - a)²) ∫_a^b ‖D_t W‖²`, and it is
positive on every field that does not vanish identically as soon as `4 C (b - a)² < 1`. Along a
`C¹` curve on a compact interval such a constant `C` exists, since the curvature tensor is bounded
on the compact image and the speed is bounded. Hence there is a uniform length `δ > 0` below
which the index form is positive definite on fields vanishing at the initial point of the
subinterval.

This is the positivity input of the finite reduction in the proof of the Morse index theorem:
on a subdivision of mesh less than `δ`, the index form is nonnegative on continuous piecewise `C¹`
fields vanishing at all the nodes. Applied to Jacobi fields, through Jacobi integration by parts,
it also shows that conjugate parameters along a geodesic are uniformly separated on a compact
parameter interval.

## Main results

* `TauCeti.Manifold.norm_sq_sub_norm_sq_eq_integral_inner_alongCurve`: the fundamental theorem of
  calculus for `‖W‖²`.
* `TauCeti.Manifold.norm_sq_le_mul_integral_add_inv_mul_integral_of_eq_zero_left`,
  `TauCeti.Manifold.integral_norm_sq_le_mul_integral_norm_sq_alongCurve_of_eq_zero_left` and
  `TauCeti.Manifold.norm_sq_le_mul_integral_norm_sq_alongCurve_of_eq_zero_left`: the Poincaré
  inequality along a curve, in its parametrized pointwise, integrated and pointwise forms.
* `TauCeti.Manifold.le_indexForm_self_of_inner_curvatureTensor_le` and
  `TauCeti.Manifold.indexForm_self_pos_of_inner_curvatureTensor_le`: the lower bound for the index
  form under a curvature bound, and its positivity on short intervals.
* `TauCeti.Manifold.exists_inner_curvatureTensor_le`: a uniform curvature bound along a `C¹`
  curve on a compact interval.
* `TauCeti.Manifold.exists_pos_forall_indexForm_self_pos` and
  `TauCeti.Manifold.exists_pos_forall_indexForm_self_nonneg`: the index form is positive, and
  nonnegative, on sufficiently short subintervals, uniformly along a `C¹` curve on a compact
  interval.
* `TauCeti.Manifold.exists_pos_forall_indexForm_self_nonneg_of_forall_eq_zero`: the index form
  is nonnegative on fields vanishing at all points of a sufficiently fine subdivision.
* `TauCeti.Manifold.exists_pos_forall_not_isConjugateOn`: along a geodesic, two parameters of a
  compact interval closer than some `δ > 0` are never conjugate.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press (1963),
  §15 (the finite-dimensional approximation of the index form on a fine subdivision).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 10.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {a b t : ℝ}

/-! ### The Poincaré inequality along a curve -/

/-- The pairing of two fields with `C¹` lifts on a closed interval, one of them differentiated
within the interval, is continuous on the interval. -/
private theorem continuousOn_inner_alongCurveWithin {V : ∀ t, TangentSpace I (γ t)} (hab : a < b)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Icc a b)) :
    ContinuousOn (fun r ↦ inner ℝ
      (alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) r) (W r)) (Icc a b) :=
  (ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := γ)
    (h := IsContMDiffRiemannianBundle.of_le (n := ∞) zero_le)
    (contMDiffOn_alongCurveWithin_leviCivitaConnection (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) (uniqueDiffOn_Icc hab) (by simpa using hV)) hW).continuousOn

/-- The pairing of the covariant derivative of a field with a `C¹` lift on `[a, b]` with a field
with a continuous lift on `[a, b]` is integrable on `[a, b]`. -/
private theorem intervalIntegrable_inner_alongCurve {V : ∀ t, TangentSpace I (γ t)} (hab : a < b)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Icc a b)) :
    IntervalIntegrable (fun r ↦ inner ℝ (alongCurve (leviCivitaConnection I M) γ V r) (W r))
      MeasureTheory.volume a b := by
  refine ((continuousOn_inner_alongCurveWithin hab hV hW).intervalIntegrable_of_Icc
    hab.le).congr_uIoo fun r hr ↦ ?_
  rw [uIoo_of_le hab.le] at hr
  simp only [alongCurveWithin_of_mem_nhds _ γ V (Icc_mem_nhds hr.1 hr.2)]

/-- The squared norm of the covariant derivative of a field with a `C¹` lift on `[a, b]` is
integrable on `[a, b]`. -/
private theorem intervalIntegrable_norm_sq_alongCurve (hab : a < b)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Icc a b)) :
    IntervalIntegrable (fun r ↦ ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2)
      MeasureTheory.volume a b := by
  set D := alongCurveWithin (leviCivitaConnection I M) γ W (Icc a b)
  have hDD : ContinuousOn (fun r ↦ ‖D r‖ ^ 2) (Icc a b) :=
    (continuousOn_inner_alongCurveWithin hab hW
      (contMDiffOn_alongCurveWithin_leviCivitaConnection (n := 0) (m := ∞) (k := ∞)
        (by simp) (by simp) (uniqueDiffOn_Icc hab) (by simpa using hW))).congr
      fun r _ ↦ (real_inner_self_eq_norm_sq (D r)).symm
  refine (hDD.intervalIntegrable_of_Icc hab.le).congr_uIoo fun r hr ↦ ?_
  rw [uIoo_of_le hab.le] at hr
  simp only [D, alongCurveWithin_of_mem_nhds _ γ W (Icc_mem_nhds hr.1 hr.2)]

/-- The fundamental theorem of calculus for the squared norm of a field `W` with a `C¹` lift on
`[a, b]`: `‖W(t)‖² - ‖W(a)‖² = ∫_a^t 2 ⟪D_t W, W⟫` for `t ∈ [a, b]`. -/
private theorem norm_sq_sub_norm_sq_eq_integral_inner_alongCurve_of_contMDiffOn
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) (Icc a b))
    (ht : t ∈ Icc a b) :
    ‖W t‖ ^ 2 - ‖W a‖ ^ 2 =
      ∫ r in a..t, 2 * inner ℝ (alongCurve (leviCivitaConnection I M) γ W r) (W r) := by
  rcases ht.1.eq_or_lt with rfl | hat
  · simp
  have hWt := hW.mono (Icc_subset_Icc_right ht.2)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le
    ((contMDiff_norm_sq_bundle I ∞ E _).continuous.comp_continuousOn hWt.continuousOn)
    (fun r hr ↦ ?_)
    ((intervalIntegrable_inner_alongCurve hat hWt (hWt.of_le zero_le_one)).const_mul 2)).symm
  have hnhds := Icc_mem_nhds hr.1 hr.2
  have hWr := (hWt r (Ioo_subset_Icc_self hr)).contMDiffAt hnhds
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
    ((Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (IB := I)).contMDiffAt.comp r
      hWr).mdifferentiableAt one_ne_zero
  have hsec : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ r)) r :=
    (differentiableWithinAt_sectionCoord γ W
      ((hWt r (Ioo_subset_Icc_self hr)).mdifferentiableWithinAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))).differentiableAt hnhds
  have hd := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve hγ hsec hsec
  rw [real_inner_comm (alongCurve (leviCivitaConnection I M) γ W r) (W r), ← two_mul] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
    (real_inner_self_eq_norm_sq (W r)).symm)

/-- The pairing `⟪D_t W, W⟫` of a field `W` with a piecewise `C¹` lift on `[a, b]` is integrable
on `[a, b]`. -/
private theorem intervalIntegrable_inner_alongCurve_self
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b) :
    IntervalIntegrable (fun r ↦ inner ℝ (alongCurve (leviCivitaConnection I M) γ W r) (W r))
      MeasureTheory.volume a b :=
  hW.induction_on
    (fun _ _ huv hW ↦ intervalIntegrable_inner_alongCurve huv hW (hW.of_le zero_le_one))
    fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

/-- The squared norm of the covariant derivative of a field with a piecewise `C¹` lift on
`[a, b]` is integrable on `[a, b]`. -/
private theorem intervalIntegrable_norm_sq_alongCurve_of_isPiecewiseContMDiffOn
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b) :
    IntervalIntegrable (fun r ↦ ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2)
      MeasureTheory.volume a b :=
  hW.induction_on (fun _ _ huv hW ↦ intervalIntegrable_norm_sq_alongCurve huv hW)
    fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

/-- The fundamental theorem of calculus for the squared norm of a field `W` with a piecewise `C¹`
lift on `[a, b]`: `‖W(t)‖² - ‖W(a)‖² = ∫_a^t 2 ⟪D_t W, W⟫` for `t ∈ [a, b]`. -/
theorem norm_sq_sub_norm_sq_eq_integral_inner_alongCurve
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (ht : t ∈ Icc a b) :
    ‖W t‖ ^ 2 - ‖W a‖ ^ 2 =
      ∫ r in a..t, 2 * inner ℝ (alongCurve (leviCivitaConnection I M) γ W r) (W r) := by
  -- Glue the fundamental theorem of calculus on the smooth pieces.
  refine hW.induction_on (P := fun u v ↦
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) u v →
        ∀ t ∈ Icc u v, ‖W t‖ ^ 2 - ‖W u‖ ^ 2 =
          ∫ r in u..t, 2 * inner ℝ (alongCurve (leviCivitaConnection I M) γ W r) (W r))
    (fun _ _ _ hW _ _ ht ↦ norm_sq_sub_norm_sq_eq_integral_inner_alongCurve_of_contMDiffOn hW ht)
    (fun u v w huv hvw h₁ h₂ hW t ht ↦ ?_) hW t ht
  have huv' := hW.mono le_rfl huv hvw.le
  rcases le_or_gt t v with htv | hvt
  · exact h₁ huv' t ⟨ht.1, htv⟩
  have hvt' := hW.mono huv.le hvt ht.2
  rw [← sub_add_sub_cancel _ (‖W v‖ ^ 2), h₂ (hW.mono huv.le hvw le_rfl) t ⟨hvt.le, ht.2⟩,
    h₁ huv' v ⟨huv.le, le_rfl⟩, add_comm,
    intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_inner_alongCurve_self huv').const_mul 2)
      ((intervalIntegrable_inner_alongCurve_self hvt').const_mul 2)]

/-- For a field `W` with a piecewise `C¹` lift on `[a, b]` vanishing at `a`, and every `ε > 0`,
`‖W(t)‖² ≤ ε ∫_a^b ‖W‖² + ε⁻¹ ∫_a^b ‖D_t W‖²` at each `t ∈ [a, b]`. -/
theorem norm_sq_le_mul_integral_add_inv_mul_integral_of_eq_zero_left
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hWa : W a = 0) {ε : ℝ} (hε : 0 < ε) (ht : t ∈ Icc a b) :
    ‖W t‖ ^ 2 ≤ ε * (∫ r in a..b, ‖W r‖ ^ 2) +
      ε⁻¹ * ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2 := by
  rcases ht.1.eq_or_lt with rfl | hat
  · rw [hWa, norm_zero, zero_pow two_ne_zero]
    have hab := ht.2
    have h₁ := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
      fun r _ ↦ sq_nonneg ‖W r‖
    have h₂ := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab fun r _ ↦
      sq_nonneg ‖alongCurve (leviCivitaConnection I M) γ W r‖
    positivity
  have hab : a < b := hat.trans_le ht.2
  set D := alongCurve (leviCivitaConnection I M) γ W
  have hWW : IntervalIntegrable (fun r ↦ ‖W r‖ ^ 2) MeasureTheory.volume a b :=
    ((contMDiff_norm_sq_bundle I ∞ E _).continuous.comp_continuousOn
      hW.continuousOn).intervalIntegrable_of_Icc hab.le
  have hDD := intervalIntegrable_norm_sq_alongCurve_of_isPiecewiseContMDiffOn hW
  have hg := (hWW.const_mul ε).add (hDD.const_mul ε⁻¹)
  -- Bound the integrand `2 ⟪D_t W, W⟫` by `ε ‖W‖² + ε⁻¹ ‖D_t W‖²`, which is nonnegative.
  have hle (r : ℝ) : 2 * inner ℝ (D r) (W r) ≤ ε * ‖W r‖ ^ 2 + ε⁻¹ * ‖D r‖ ^ 2 := by
    simpa [real_inner_comm] using two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ) (W r) (D r) hε
  have hWt := hW.mono le_rfl hat ht.2
  calc ‖W t‖ ^ 2 = ∫ r in a..t, 2 * inner ℝ (D r) (W r) := by
        rw [← norm_sq_sub_norm_sq_eq_integral_inner_alongCurve hW ht, hWa, norm_zero,
          zero_pow two_ne_zero, sub_zero]
    _ ≤ ∫ r in a..t, (ε * ‖W r‖ ^ 2 + ε⁻¹ * ‖D r‖ ^ 2) :=
        intervalIntegral.integral_mono_on hat.le
          ((intervalIntegrable_inner_alongCurve_self hWt).const_mul 2)
          (hg.mono_set (by rw [uIcc_of_le hat.le, uIcc_of_le hab.le]; exact
            Icc_subset_Icc_right ht.2)) fun r _ ↦ hle r
    _ ≤ ∫ r in a..b, (ε * ‖W r‖ ^ 2 + ε⁻¹ * ‖D r‖ ^ 2) :=
        intervalIntegral.integral_mono_interval le_rfl hat.le ht.2
          (Filter.Eventually.of_forall fun r ↦ by positivity) hg
    _ = ε * (∫ r in a..b, ‖W r‖ ^ 2) + ε⁻¹ * ∫ r in a..b, ‖D r‖ ^ 2 := by
        rw [intervalIntegral.integral_add (hWW.const_mul ε) (hDD.const_mul ε⁻¹),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **The Poincaré inequality along a curve.** A field `W` with a piecewise `C¹` lift on `[a, b]`
vanishing at `a` satisfies `∫_a^b ‖W‖² ≤ 4 (b - a)² ∫_a^b ‖D_t W‖²`. -/
theorem integral_norm_sq_le_mul_integral_norm_sq_alongCurve_of_eq_zero_left
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hWa : W a = 0) :
    ∫ r in a..b, ‖W r‖ ^ 2 ≤
      4 * (b - a) ^ 2 * ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2 := by
  have hab := hW.lt
  set A := ∫ r in a..b, ‖W r‖ ^ 2
  set D := ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2
  have hε : 0 < (2 * (b - a))⁻¹ := by have := sub_pos.2 hab; positivity
  have hWW : ContinuousOn (fun r ↦ ‖W r‖ ^ 2) (Icc a b) :=
    (contMDiff_norm_sq_bundle I ∞ E _).continuous.comp_continuousOn hW.continuousOn
  -- Integrate the pointwise bound with `ε = (2 (b - a))⁻¹` over `[a, b]`.
  have hA : A ≤ (b - a) * ((2 * (b - a))⁻¹ * A + (2 * (b - a))⁻¹⁻¹ * D) := by
    have h := intervalIntegral.integral_mono_on hab.le (hWW.intervalIntegrable_of_Icc hab.le)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun t ht ↦
        norm_sq_le_mul_integral_add_inv_mul_integral_of_eq_zero_left hW hWa hε ht
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hA' : (b - a) * ((2 * (b - a))⁻¹ * A + (2 * (b - a))⁻¹⁻¹ * D) =
      A / 2 + 2 * (b - a) ^ 2 * D := by
    field_simp
  linarith

/-- A field `W` with a piecewise `C¹` lift on `[a, b]` vanishing at `a` satisfies
`‖W(t)‖² ≤ 4 (b - a) ∫_a^b ‖D_t W‖²` at each `t ∈ [a, b]`. -/
theorem norm_sq_le_mul_integral_norm_sq_alongCurve_of_eq_zero_left
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hWa : W a = 0) (ht : t ∈ Icc a b) :
    ‖W t‖ ^ 2 ≤
      4 * (b - a) * ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2 := by
  have hab := hW.lt
  have hε : 0 < (2 * (b - a))⁻¹ := by have := sub_pos.2 hab; positivity
  have h := norm_sq_le_mul_integral_add_inv_mul_integral_of_eq_zero_left hW hWa hε ht
  have hA := integral_norm_sq_le_mul_integral_norm_sq_alongCurve_of_eq_zero_left hW hWa
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  calc ‖W t‖ ^ 2 ≤ _ := h
    _ ≤ (2 * (b - a))⁻¹ *
          (4 * (b - a) ^ 2 * ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2) +
        (2 * (b - a))⁻¹⁻¹ *
          ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2 := by gcongr
    _ = _ := by
      field_simp
      ring

/-! ### Positivity of the index form -/

variable [T2Space M]

/-- Under the curvature bound `⟪R(W, γ') γ', W⟫ ≤ C ‖W‖²` on `(a, b)` with `C ≥ 0`, the index form
of a field `W` with a piecewise `C¹` lift on `[a, b]` vanishing at `a` is at least
`(1 - 4 C (b - a)²) ∫_a^b ‖D_t W‖²`. -/
theorem le_indexForm_self_of_inner_curvatureTensor_le
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hWa : W a = 0) {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ t ∈ Ioo a b, inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (W t)
      (curveVelocity I γ t) (curveVelocity I γ t)) (W t) ≤ C * ‖W t‖ ^ 2) :
    (1 - 4 * C * (b - a) ^ 2) *
        ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2 ≤
      indexForm I γ W W a b := by
  have hab := hW.lt
  have hWW : IntervalIntegrable (fun r ↦ ‖W r‖ ^ 2) MeasureTheory.volume a b :=
    ((contMDiff_norm_sq_bundle I ∞ E _).continuous.comp_continuousOn
      hW.continuousOn).intervalIntegrable_of_Icc hab.le
  have hDD := intervalIntegrable_norm_sq_alongCurve_of_isPiecewiseContMDiffOn hW
  have hP := integral_norm_sq_le_mul_integral_norm_sq_alongCurve_of_eq_zero_left hW hWa
  -- Bound the integrand below by `‖D_t W‖² - C ‖W‖²` and apply the Poincaré inequality.
  have hI : ∫ r in a..b, (‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2 - C * ‖W r‖ ^ 2) ≤
      indexForm I γ W W a b := by
    rw [indexForm_def]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le (hDD.sub (hWW.const_mul C))
      (hW.intervalIntegrable_indexFormIntegrand hW) fun t ht ↦ ?_
    rw [indexFormIntegrand_def, real_inner_self_eq_norm_sq]
    linarith [hR t ht]
  rw [intervalIntegral.integral_sub hDD (hWW.const_mul C),
    intervalIntegral.integral_const_mul] at hI
  nlinarith

/-- Under the curvature bound `⟪R(W, γ') γ', W⟫ ≤ C ‖W‖²` on `(a, b)` with `4 C (b - a)² < 1`, the
index form is positive on every field `W` with a piecewise `C¹` lift on `[a, b]`, vanishing at `a`
but not identically zero on `[a, b]`. -/
theorem indexForm_self_pos_of_inner_curvatureTensor_le
    (hW : IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b)
    (hWa : W a = 0) {C : ℝ}
    (hR : ∀ t ∈ Ioo a b, inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (W t)
      (curveVelocity I γ t) (curveVelocity I γ t)) (W t) ≤ C * ‖W t‖ ^ 2)
    (hCab : 4 * C * (b - a) ^ 2 < 1) (ht : t ∈ Icc a b) (hWt : W t ≠ 0) :
    0 < indexForm I γ W W a b := by
  have hab := hW.lt.le
  -- A negative bound may be replaced by `0`.
  have hR' (r : ℝ) (hr : r ∈ Ioo a b) : inner ℝ ((leviCivitaConnection I M).curvatureTensor
      (γ r) (W r) (curveVelocity I γ r) (curveVelocity I γ r)) (W r) ≤ max C 0 * ‖W r‖ ^ 2 :=
    (hR r hr).trans (by gcongr; exact le_max_left C 0)
  have hCab' : 4 * max C 0 * (b - a) ^ 2 < 1 := by
    rcases le_total C 0 with hC | hC
    · simp [max_eq_right hC]
    · rwa [max_eq_left hC]
  have hI := le_indexForm_self_of_inner_curvatureTensor_le hW hWa (le_max_right C 0) hR'
  have hWt' := norm_sq_le_mul_integral_norm_sq_alongCurve_of_eq_zero_left hW hWa ht
  have hpos : 0 < ‖W t‖ ^ 2 := by positivity
  have hD : 0 < ∫ r in a..b, ‖alongCurve (leviCivitaConnection I M) γ W r‖ ^ 2 := by
    by_contra! h
    nlinarith [sub_nonneg.2 hab]
  have := mul_pos (sub_pos.2 hCab') hD
  linarith

/-! ### Uniform positivity along a curve -/

/-- Along a curve with a `C¹` restriction to `[a, b]`, the curvature term of the index form is
bounded uniformly: `⟪R(w, γ'(t)) γ'(t), w⟫ ≤ C ‖w‖²` for one constant `C ≥ 0`, every `t ∈ (a, b)`
and every tangent vector `w` at `γ(t)`. -/
theorem exists_inner_curvatureTensor_le (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo a b, ∀ w : TangentSpace I (γ t),
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) w
        (curveVelocity I γ t) (curveVelocity I γ t)) w ≤ C * ‖w‖ ^ 2 := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨0, le_rfl, fun t ht ↦ absurd (ht.1.trans ht.2) (not_lt.2 hba)⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  -- The curvature tensor is bounded on the compact image, and the speed on the compact interval.
  obtain ⟨K, hK⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) (leviCivitaConnection I M)
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc hab).uniqueMDiffOn)
  refine ⟨max K 0 * B ^ 2, by positivity, fun t ht w ↦ ?_⟩
  have hv : ‖curveVelocity I γ t‖ ≤ B := by
    have h := hB t (Ioo_subset_Icc_self ht)
    rwa [Real.norm_eq_abs, abs_norm, curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      at h
  have hB : 0 ≤ B := (norm_nonneg _).trans hv
  calc inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) w
        (curveVelocity I γ t) (curveVelocity I γ t)) w
      ≤ ‖(leviCivitaConnection I M).curvatureTensor (γ t) w
        (curveVelocity I γ t) (curveVelocity I γ t)‖ * ‖w‖ := real_inner_le_norm _ _
    _ ≤ (K * ‖w‖ * ‖curveVelocity I γ t‖ * ‖curveVelocity I γ t‖) * ‖w‖ := by
        gcongr
        exact hK (γ t) (mem_image_of_mem γ (Ioo_subset_Icc_self ht)) w _ _
    _ ≤ (max K 0 * ‖w‖ * B * B) * ‖w‖ := by
        gcongr
        exact le_max_left K 0
    _ = max K 0 * B ^ 2 * ‖w‖ ^ 2 := by ring

/-- Along a curve with a `C¹` restriction to `[a, b]` there is `δ > 0` such that on every
subinterval `[u, v] ⊆ [a, b]` of length less than `δ`, the index form is positive on every field
with a piecewise `C¹` lift on `[u, v]` that vanishes at `u` but not identically on `[u, v]`. -/
theorem exists_pos_forall_indexForm_self_pos (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ δ > 0, ∀ u v, a ≤ u → v ≤ b → v - u < δ → ∀ W : ∀ t, TangentSpace I (γ t),
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) u v →
      W u = 0 → ∀ t ∈ Icc u v, W t ≠ 0 → 0 < indexForm I γ W W u v := by
  obtain ⟨C, hC, hR⟩ := exists_inner_curvatureTensor_le hγ
  refine ⟨(2 * (C + 1))⁻¹, by positivity, fun u v hau hvb hδ W hW hWu t ht hWt ↦ ?_⟩
  refine indexForm_self_pos_of_inner_curvatureTensor_le hW hWu
    (fun r hr ↦ hR r ⟨hau.trans_lt hr.1, hr.2.trans_le hvb⟩ (W r)) ?_ ht hWt
  -- `4 C (v - u)² < 4 C / (4 (C + 1)²) ≤ 1`.
  have hvu : 0 ≤ v - u := sub_nonneg.2 (ht.1.trans ht.2)
  have hδ' : (v - u) * (2 * (C + 1)) < 1 := by
    rwa [← lt_div_iff₀ (by positivity), one_div]
  nlinarith [mul_nonneg hC hvu, mul_nonneg hvu hvu]

/-- Along a curve with a `C¹` restriction to `[a, b]` there is `δ > 0` such that on every
subinterval `[u, v] ⊆ [a, b]` of length less than `δ`, the index form is nonnegative on every field
with a piecewise `C¹` lift on `[u, v]` that vanishes at `u`. -/
theorem exists_pos_forall_indexForm_self_nonneg (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ δ > 0, ∀ u v, a ≤ u → v ≤ b → v - u < δ → ∀ W : ∀ t, TangentSpace I (γ t),
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) u v →
      W u = 0 → 0 ≤ indexForm I γ W W u v := by
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_forall_indexForm_self_pos hγ
  refine ⟨δ, hδ, fun u v hau hvb hδuv W hW hWu ↦ ?_⟩
  by_cases h : ∃ t ∈ Icc u v, W t ≠ 0
  · obtain ⟨t, ht, hWt⟩ := h
    exact (hpos u v hau hvb hδuv W hW hWu t ht hWt).le
  -- Otherwise `W` vanishes on `[u, v]`, and so does its index form.
  push Not at h
  have h0 (t : ℝ) (ht : t ∈ uIoo u v) : HEq (W t) ((0 : ∀ t, TangentSpace I (γ t)) t) := by
    rw [uIoo_of_lt hW.lt] at ht
    exact heq_of_eq (h t (Ioo_subset_Icc_self ht))
  rw [indexForm_congr (fun _ _ ↦ rfl) h0 h0, indexForm_zero_left]

/-- Along a curve with a `C¹` restriction to `[a, b]` there is `δ > 0` such that, on every
subdivision `a = τ₀ < τ₁ < ⋯ < τ_{k+1} = b` of mesh less than `δ`, the index form is nonnegative
on every field with a piecewise `C¹` lift on `[a, b]` vanishing at all subdivision points. -/
theorem exists_pos_forall_indexForm_self_nonneg_of_forall_eq_zero
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ δ > 0, ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ), StrictMono τ → τ 0 = a →
      τ (Fin.last (k + 1)) = b → (∀ i : Fin (k + 1), τ i.succ - τ i.castSucc < δ) →
      ∀ W : ∀ t, TangentSpace I (γ t),
        IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r)) a b →
        (∀ j, W (τ j) = 0) → 0 ≤ indexForm I γ W W a b := by
  obtain ⟨δ, hδ, hnonneg⟩ := exists_pos_forall_indexForm_self_nonneg hγ
  refine ⟨δ, hδ, fun k τ hτ hτa hτb hmesh W hW hWτ ↦ ?_⟩
  have hmem (j : Fin (k + 2)) : τ j ∈ Icc a b :=
    ⟨hτa ▸ hτ.monotone (Fin.zero_le j), hτb ▸ hτ.monotone (Fin.le_last j)⟩
  have hpiece (i : Fin (k + 1)) :
      IsPiecewiseContMDiffOn I.tangent 1 (fun r ↦ TotalSpace.mk' E (γ r) (W r))
        (τ i.castSucc) (τ i.succ) :=
    hW.mono (hmem _).1 (hτ Fin.castSucc_lt_succ) (hmem _).2
  -- Split the index form over the pieces, each of which is nonnegative.
  rw [← hτa, ← hτb, ← sum_indexForm_adjacent_intervals τ fun i ↦
    (hpiece i).intervalIntegrable_indexFormIntegrand (hpiece i)]
  exact Finset.sum_nonneg fun i _ ↦ hnonneg _ _ (hmem _).1 (hmem _).2 (hmesh i) W (hpiece i)
    (hWτ _)

/-- **Conjugate parameters are uniformly separated.** Along a geodesic on a preconnected parameter
set containing `[a, b]`, there is `δ > 0` such that no two parameters of `[a, b]` at distance
less than `δ` are conjugate. -/
theorem exists_pos_forall_not_isConjugateOn (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (hsub : Icc a b ⊆ s) :
    ∃ δ > 0, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |v - u| < δ → ¬ IsConjugateOn I γ s u v := by
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_forall_indexForm_self_pos
    ((hγ.contMDiffOn.mono hsub).of_le one_le_two)
  -- A Jacobi field vanishing at `u < v` with `v - u < δ` vanishes on `[u, v]`, since its index
  -- form there is `⟪D_t J(v), J(v)⟫ - ⟪D_t J(u), J(u)⟫ = 0`.
  have key (J : ∀ t, TangentSpace I (γ t)) (hJ : IsJacobiFieldOn I γ J s) (u v : ℝ)
      (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) (hδuv : v - u < δ) (hJu : J u = 0)
      (hJv : J v = 0) (r : ℝ) (hr : r ∈ s) : J r = 0 := by
    have huvs : Icc u v ⊆ s := (Icc_subset_Icc hu.1 hv.2).trans hsub
    refine hJ.eq_zero_of_forall_mem_Icc_eq_zero hs huv huvs (fun t ht ↦ ?_) hr
    by_contra hJt
    have hI := hpos u v hu.1 hv.2 hδuv J
      (.of_contMDiffOn huv ((hJ.contMDiffOn.mono huvs).of_le one_le_two)) hJu t ht hJt
    rw [← uIcc_of_le huv.le] at huvs
    rw [hJ.indexForm_eq_inner_sub_inner ((hJ.contMDiffOn.mono huvs).of_le one_le_two) huvs, hJu,
      hJv, inner_zero_right, inner_zero_right, sub_zero] at hI
    exact lt_irrefl 0 hI
  refine ⟨δ, hδ, fun u hu v hv hδuv hc ↦ ?_⟩
  obtain ⟨_, _, huv, J, hJ, hJu, hJv, t, ht, hJt⟩ := isConjugateOn_iff.1 hc
  refine hJt ?_
  rcases huv.lt_or_gt with huv | huv
  · exact key J hJ u v hu hv huv (lt_of_abs_lt hδuv) hJu hJv t ht
  · exact key J hJ v u hv hu huv (by rw [abs_sub_comm] at hδuv; exact lt_of_abs_lt hδuv) hJv
      hJu t ht

end TauCeti.Manifold
