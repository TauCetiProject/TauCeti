/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.Convex.ConcaveDerivative
import TauCeti.Analysis.Convex.Distance
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# The Hersch–Protter inequality

Let `Ω` be an open convex set in a finite-dimensional real inner product space, and suppose that
every open ball contained in `Ω` has radius at most `R`. Then every `C¹` function `φ` with compact
support in `Ω` satisfies
`(π / (2 * R)) ^ 2 * ∫ φ² ≤ ∫ ‖Dφ‖²`
for any additive Haar measure
(`Convex.sq_pi_div_two_mul_mul_integral_sq_le_integral_sq_norm_fderiv`). This bounds the principal
Dirichlet eigenvalue of `Ω` from below. The constant is optimal, as shown by slabs of width `2R`.
Convexity is necessary: the inequality fails for a punctured disc.

The domain may be unbounded. The inequality follows from the concavity of the distance `d` to
the complement of `Ω` by testing against the vector field `c cot(c d) ∇d`, where
`c = π / (2R)`; this use of the vector field is an arrangement specific to this formalization.

## References

* M. H. Protter, *A lower bound for the fundamental frequency of a convex region*,
  Proc. Amer. Math. Soc. 81 (1981), 65–70.
* J. Hersch, *Sur la fréquence fondamentale d'une membrane vibrante: évaluations par défaut et
  principe de maximum*, Z. Angew. Math. Phys. 11 (1960), 387–413.
* L. Brasco, *On principal frequencies and isoperimetric ratios in convex sets*, Theorem 1.2.
-/

public section

open Metric Set MeasureTheory Filter
open scoped NNReal Topology

namespace TauCeti

private theorem hasDerivAt_mul_cos_div_sin {c t : ℝ} (hs : Real.sin (c * t) ≠ 0) :
    HasDerivAt (fun t ↦ c * (Real.cos (c * t) / Real.sin (c * t)))
      (-c ^ 2 - (c * (Real.cos (c * t) / Real.sin (c * t))) ^ 2) t := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  refine ((hlin.cos.div hlin.sin hs).const_mul c).congr_deriv ?_
  field_simp

private theorem trig_bounds {R t α : ℝ} (hR : 0 < R) (hα : 0 < α) (ht : t ∈ Icc α R) :
    0 < Real.sin (Real.pi / (2 * R) * t) ∧ 0 ≤ Real.cos (Real.pi / (2 * R) * t) := by
  have hc : 0 < Real.pi / (2 * R) := by positivity
  have h1 : 0 < Real.pi / (2 * R) * t := mul_pos hc (hα.trans_le ht.1)
  have h2 : Real.pi / (2 * R) * t ≤ Real.pi / 2 := by
    calc Real.pi / (2 * R) * t ≤ Real.pi / (2 * R) * R :=
          mul_le_mul_of_nonneg_left ht.2 hc.le
      _ = Real.pi / 2 := by field_simp
  exact ⟨Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]),
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩⟩

section Deriv

variable {E : Type*} [NormedAddCommGroup E]

/-- Where the distance is positive and away from the lower clamp, clamping does not change it
locally. -/
private theorem clamped_infDist_eventuallyEq {Ω : Set E} {R α : ℝ} (hΩ : IsOpen Ω)
    (hR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R) {x : E} (hx : x ∈ Ω) (hα : α < infDist x Ωᶜ) :
    (fun y ↦ min (max (infDist y Ωᶜ) α) R) =ᶠ[𝓝 x] fun y ↦ infDist y Ωᶜ := by
  have hcont : Continuous (fun y ↦ infDist y Ωᶜ) := (lipschitz_infDist_pt (s := Ωᶜ)).continuous
  filter_upwards [hΩ.mem_nhds hx, hcont.continuousAt.eventually (lt_mem_nhds hα)] with y hy hyα
  rw [max_eq_left hyα.le, min_eq_left (hR y hy)]

private theorem fderiv_clamped_comp_mul_sq [NormedSpace ℝ E] {u φ : E → ℝ} {g : ℝ → ℝ}
    {α R g' : ℝ} {x : E}
    (hux : DifferentiableAt ℝ u x) (hφ : DifferentiableAt ℝ φ x)
    (hg : HasDerivAt g g' (u x))
    (hclamp : (fun y ↦ min (max (u y) α) R) =ᶠ[𝓝 x] u) :
    fderiv ℝ (fun y ↦ g (min (max (u y) α) R) * (φ y * φ y)) x =
      (g' * (φ x * φ x)) • fderiv ℝ u x + (g (u x) * (2 * φ x)) • fderiv ℝ φ x := by
  have h := (hg.comp_hasFDerivAt x hux.hasFDerivAt).mul (hφ.hasFDerivAt.mul hφ.hasFDerivAt)
  have heq : (fun y ↦ g (min (max (u y) α) R) * (φ y * φ y)) =ᶠ[𝓝 x]
      (g ∘ u) * (φ * φ) := hclamp.mono fun y hy ↦ by
        dsimp only at hy
        simp only [Pi.mul_apply, Function.comp_apply, hy]
  rw [heq.fderiv_eq, h.fderiv]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply]
  ring

end Deriv

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sum_fderiv_clamped_le {Ω : Set E} {R α c : ℝ} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (hR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R)
    (hpos : ∀ x ∈ tsupport φ, α < infDist x Ωᶜ)
    (hsin : ∀ x ∈ tsupport φ, Real.sin (c * infDist x Ωᶜ) ≠ 0)
    (hφ : Differentiable ℝ φ) {x : E} (hd : DifferentiableAt ℝ (fun y ↦ infDist y Ωᶜ) x)
    (hxΩ : x ∈ tsupport φ → x ∈ Ω) :
    ∑ k, fderiv ℝ (fun y ↦ c * (Real.cos (c * min (max (infDist y Ωᶜ) α) R) /
          Real.sin (c * min (max (infDist y Ωᶜ) α) R)) * (φ y * φ y)) x
          (stdOrthonormalBasis ℝ E k) *
        fderiv ℝ (fun y ↦ infDist y Ωᶜ) x (stdOrthonormalBasis ℝ E k) ≤
      ‖fderiv ℝ φ x‖ ^ 2 - c ^ 2 * φ x ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  let d : E → ℝ := fun y ↦ infDist y Ωᶜ
  let g : ℝ → ℝ := fun t ↦ c * (Real.cos (c * t) / Real.sin (c * t))
  -- Abbreviate the orthonormal basis, the distance and the cotangent weight by the local
  -- definitions above; folding them into local definitions is definitional.
  change ∑ k, fderiv ℝ (fun y ↦ g (min (max (d y) α) R) * (φ y * φ y)) x (b k) *
      fderiv ℝ d x (b k) ≤ _
  by_cases hx : x ∈ tsupport φ
  · have hnorm : ‖fderiv ℝ d x‖ = 1 := by
      refine norm_fderiv_infDist_eq_one hne ?_ hd
      rw [hΩ.isClosed_compl.closure_eq]
      exact fun h ↦ h (hxΩ hx)
    rw [fderiv_clamped_comp_mul_sq hd (hφ x) (hasDerivAt_mul_cos_div_sin (hsin x hx))
      (clamped_infDist_eventuallyEq hΩ hR (hxΩ hx) (hpos x hx))]
    have hA : ‖fderiv ℝ φ x‖ ^ 2 = ∑ k, fderiv ℝ φ x (b k) ^ 2 := b.norm_dual _
    have hB : ‖fderiv ℝ d x‖ ^ 2 = ∑ k, fderiv ℝ d x (b k) ^ 2 := b.norm_dual _
    rw [hnorm, one_pow] at hB
    have hsq : 0 ≤ ∑ k, (fderiv ℝ φ x (b k) - φ x * g (d x) * fderiv ℝ d x (b k)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hid : (∑ k, fderiv ℝ φ x (b k) ^ 2) - c ^ 2 * φ x ^ 2 *
          (∑ k, fderiv ℝ d x (b k) ^ 2) -
        (∑ k, (((-c ^ 2 - g (d x) ^ 2) * (φ x * φ x)) • fderiv ℝ d x +
          (g (d x) * (2 * φ x)) • fderiv ℝ φ x) (b k) * fderiv ℝ d x (b k)) =
        ∑ k, (fderiv ℝ φ x (b k) - φ x * g (d x) * fderiv ℝ d x (b k)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [← hA, ← hB] at hid
    linarith
  · have hη : x ∉ tsupport (fun y ↦ g (min (max (d y) α) R) * (φ y * φ y)) :=
      fun h ↦ hx ((tsupport_mul_subset_right (g := fun y ↦ φ y * φ y)).trans
        tsupport_mul_subset_left h)
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [fderiv_of_notMem_tsupport ℝ hη, hφ0]

end Inner

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem integrable_fderiv_mul_fderiv
    {η u : E → ℝ} {C D : ℝ≥0} (hη : LipschitzWith C η) (hu : LipschitzWith D u)
    (hηc : HasCompactSupport η) (v : E) :
    Integrable (fun x ↦ fderiv ℝ η x v * fderiv ℝ u x v) μ := by
  let K := tsupport η
  have hK : IsCompact K := hηc
  have hcont (f : E → ℝ) : Measurable (fun x ↦ fderiv ℝ f x v) :=
    measurable_fderiv_apply_const ℝ f v
  refine Integrable.mono' (g := K.indicator fun _ ↦ (C * ‖v‖) * (D * ‖v‖)) ?_ ?_ ?_
  · rw [integrable_indicator_iff hK.measurableSet]
    exact ContinuousOn.integrableOn_compact hK continuousOn_const
  · exact ((hcont η).mul (hcont u)).aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      have h1 : ‖fderiv ℝ η x‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hη
      have h2 : ‖fderiv ℝ u x‖ ≤ D := norm_fderiv_le_of_lipschitz ℝ hu
      gcongr
      · exact ((fderiv ℝ η x).le_opNorm v).trans (by gcongr)
      · exact ((fderiv ℝ u x).le_opNorm v).trans (by gcongr)
    · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx]
      simp

end Integral

section IntegralEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The integral inequality obtained by testing the concavity of the distance against the
auxiliary function. -/
private theorem integral_sq_le_of_clamped {Ω : Set E} {R α c : ℝ} {φ : E → ℝ}
    (hΩc : Convex ℝ Ω) (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty)
    (hR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R)
    (hpos : ∀ x ∈ tsupport φ, α < infDist x Ωᶜ)
    (hsin : ∀ x ∈ tsupport φ, Real.sin (c * infDist x Ωᶜ) ≠ 0)
    (hφ : Differentiable ℝ φ) (hφΩ : tsupport φ ⊆ Ω)
    (hI0 : Integrable (fun x ↦ φ x ^ 2) μ)
    (hI1 : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) μ)
    {η : E → ℝ}
    (hηdef : η = fun y ↦ c * (Real.cos (c * min (max (infDist y Ωᶜ) α) R) /
          Real.sin (c * min (max (infDist y Ωᶜ) α) R)) * (φ y * φ y))
    {C : ℝ≥0} (hηL : LipschitzWith C η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) (hη0 : ∀ x, 0 ≤ η x) :
    c ^ 2 * ∫ x, φ x ^ 2 ∂μ ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  let d : E → ℝ := fun y ↦ infDist y Ωᶜ
  have hdL : LipschitzWith 1 d := lipschitz_infDist_pt (s := Ωᶜ)
  have hId (k) : Integrable (fun x ↦ fderiv ℝ η x (b k) * fderiv ℝ d x (b k)) μ :=
    integrable_fderiv_mul_fderiv hηL hdL hηc (b k)
  have hnonneg : 0 ≤ ∫ x, ∑ k, fderiv ℝ η x (b k) * fderiv ℝ d x (b k) ∂μ := by
    rw [integral_finsetSum _ fun k _ ↦ hId k]
    exact Finset.sum_nonneg fun k _ ↦
      hΩc.concaveOn_infDist_compl.integral_fderiv_mul_fderiv_nonneg hΩ hdL hηL hηc hηΩ hη0 (b k)
  have hle : (∫ x, ∑ k, fderiv ℝ η x (b k) * fderiv ℝ d x (b k) ∂μ) ≤
      ∫ x, ‖fderiv ℝ φ x‖ ^ 2 - c ^ 2 * φ x ^ 2 ∂μ := by
    apply integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hId k)
      (hI1.sub (hI0.const_mul _))
    filter_upwards [hdL.ae_differentiableAt (μ := μ)] with x hx
    subst hηdef
    exact sum_fderiv_clamped_le hΩ hne hR hpos hsin hφ hx (fun h ↦ hφΩ h)
  rw [integral_sub hI1 (hI0.const_mul _), integral_const_mul] at hle
  linarith

end IntegralEstimate

section Construction

variable {E : Type*} [NormedAddCommGroup E]

private theorem exists_lower_clamp {Ω : Set E} {R : ℝ} {φ : E → ℝ}
    (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    (hRpos : 0 < R) :
    ∃ α, 0 < α ∧ α ≤ R ∧ ∀ x ∈ tsupport φ, α < infDist x Ωᶜ := by
  obtain ⟨δ, hδ, hδK⟩ := IsCompact.exists_forall_le' (f := fun x ↦ infDist x Ωᶜ) (a := 0)
    hφc (lipschitz_infDist_pt (s := Ωᶜ)).continuous.continuousOn
    (fun x hx ↦ hΩ.infDist_compl_pos hne (hφΩ hx))
  refine ⟨min δ R / 2, by positivity, ?_, fun x hx ↦ ?_⟩
  · have := min_le_right δ R
    linarith
  · have h1 := min_le_left δ R
    linarith [hδK x hx]

private theorem lipschitzOnWith_mul_cos_div_sin {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    ∃ K, LipschitzOnWith K
      (fun t ↦ Real.pi / (2 * R) *
        (Real.cos (Real.pi / (2 * R) * t) / Real.sin (Real.pi / (2 * R) * t))) (Icc α R) := by
  apply ContDiffOn.exists_lipschitzOnWith (n := 1) _ one_ne_zero (convex_Icc α R) isCompact_Icc
  apply contDiffOn_const.mul
  apply ContDiffOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    exact (trig_bounds hR hα ht).1.ne'

end Construction

end TauCeti

open TauCeti in
/-- **The Hersch–Protter inequality.** Let `Ω` be an open convex set in which every open ball has
radius at most `R`. Then for every `C¹` function `φ` with compact support in `Ω` and every additive
Haar measure `μ`, `((π / (2R))²) ∫ φ² dμ ≤ ∫ ‖Dφ‖² dμ`. -/
theorem Convex.sq_pi_div_two_mul_mul_integral_sq_le_integral_sq_norm_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩc : Convex ℝ Ω) (hΩ : IsOpen Ω) {R : ℝ}
    (hR : ∀ x r, ball x r ⊆ Ω → r ≤ R)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (Real.pi / (2 * R)) ^ 2 * ∫ x, φ x ^ 2 ∂μ ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ∂μ := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hI0 : Integrable (fun x ↦ φ x ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (f := fun x ↦ φ x ^ 2) (hφ.continuous.pow 2)
      (hφc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))
  have hI1 : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (f := fun x ↦ ‖fderiv ℝ φ x‖ ^ 2)
      ((hφ.continuous_fderiv one_ne_zero).norm.pow 2)
      ((hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ ↦ ‖L‖ ^ 2) (by simp))
  rcases (tsupport φ).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · have h0 : ∀ x, φ x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport (by simp [hempty])
    have hl : (∫ x, φ x ^ 2 ∂μ) = 0 := by simp [h0]
    rw [hl, mul_zero]
    exact integral_nonneg fun x ↦ sq_nonneg _
  let d : E → ℝ := fun y ↦ infDist y Ωᶜ
  have hdL : LipschitzWith 1 d := lipschitz_infDist_pt (s := Ωᶜ)
  have hne : Ωᶜ.Nonempty := by
    by_contra h
    have huniv : Ω = univ := compl_empty_iff.1 (not_nonempty_iff_eq_empty.1 h)
    have := hR x₀ (R + 1) (by simp [huniv])
    linarith
  have hdR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R := fun y _ ↦ hR y _ ball_infDist_compl_subset
  have hRpos : 0 < R := (hΩ.infDist_compl_pos hne (hφΩ hx₀)).trans_le (hdR x₀ (hφΩ hx₀))
  obtain ⟨α, hα, hαR, hαK⟩ := exists_lower_clamp hΩ hne hφc hφΩ hRpos
  set c := Real.pi / (2 * R)
  let g : ℝ → ℝ := fun t ↦ c * (Real.cos (c * t) / Real.sin (c * t))
  let e : E → ℝ := fun y ↦ min (max (d y) α) R
  let η : E → ℝ := fun y ↦ g (e y) * (φ y * φ y)
  have hemem (x : E) : e x ∈ Icc α R := ⟨le_min (le_max_right _ _) hαR, min_le_right _ _⟩
  have hηsupp : tsupport η ⊆ tsupport φ :=
    (tsupport_mul_subset_right (g := fun y ↦ φ y * φ y)).trans tsupport_mul_subset_left
  have hηc : HasCompactSupport η := hφc.of_isClosed_subset (isClosed_tsupport η) hηsupp
  have hη0 : ∀ x, 0 ≤ η x := by
    intro x
    obtain ⟨hs, hc⟩ := trig_bounds hRpos hα (hemem x)
    dsimp only [η, g]
    have hc0 : 0 < c := by simp only [c]; positivity
    exact mul_nonneg (mul_nonneg hc0.le (div_nonneg hc hs.le)) (mul_self_nonneg _)
  obtain ⟨K, hK⟩ := lipschitzOnWith_mul_cos_div_sin hRpos hα
  have hsqL : ∃ L, LipschitzWith L (fun x ↦ φ x * φ x) :=
    ContDiff.lipschitzWith_of_hasCompactSupport
      (hφc.comp_left (g := fun t : ℝ ↦ t * t) (by simp)) (hφ.mul hφ) one_ne_zero
  obtain ⟨L, hL⟩ := hsqL
  have he : LipschitzWith 1 e := (hdL.max_const α).min_const R
  have hge : LipschitzOnWith K (fun x ↦ g (e x)) univ := by
    simpa [Function.comp_def] using
      hK.comp he.lipschitzOnWith (s := univ) (fun x _ ↦ hemem x)
  obtain ⟨C, hC⟩ := hge.exists_lipschitzWith_mul_of_hasCompactSupport hL
    (hφc.comp_left (g := fun t : ℝ ↦ t * t) (by simp)) (subset_univ _)
  have hηL : LipschitzWith C η := by
    simpa only [η, mul_comm] using hC
  have hsin : ∀ x ∈ tsupport φ, Real.sin (c * infDist x Ωᶜ) ≠ 0 := fun x hx ↦
    (trig_bounds hRpos hα ⟨(hαK x hx).le, hdR x (hφΩ hx)⟩).1.ne'
  exact integral_sq_le_of_clamped hΩc hΩ hne hdR hαK hsin hφd hφΩ hI0 hI1 rfl hηL hηc
    (hηsupp.trans hφΩ) hη0
