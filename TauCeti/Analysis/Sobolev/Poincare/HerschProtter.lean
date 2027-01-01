/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Lipschitz
import TauCeti.Analysis.Convex.ConcaveDerivative
import TauCeti.Analysis.Convex.Distance
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# The Hersch–Protter inequality

Let `Ω` be an open convex set in a finite-dimensional real inner product space, and suppose that
every open ball contained in `Ω` has radius at most `R`. Then every Lipschitz function `φ` with
compact support in `Ω` satisfies
`(π / (2 * R)) ^ 2 * ∫ φ² ≤ ∫ ‖Dφ‖²`
for any additive Haar measure on the Borel sets
(`Convex.sq_pi_div_two_mul_mul_integral_sq_le_integral_sq_norm_fderiv`). This is a lower bound for
the Dirichlet Rayleigh quotient on a possibly unbounded domain.

The proof tests the weak concavity of the distance `d` to the complement with
`c cot(c clamp(d)) φ²`, where `c = π / (2R)` and the lower clamp is positive and inactive on
the support of `φ`. Summing over orthonormal directions yields the energy inequality.

## References

* M. H. Protter, *A lower bound for the fundamental frequency of a convex region*,
  Proc. Amer. Math. Soc. 81 (1981), 65–70.
* J. Hersch, *Sur la fréquence fondamentale d'une membrane vibrante: évaluations par défaut et
  principe de maximum*, Z. Angew. Math. Phys. 11 (1960), 387–413.
* L. Brasco, *On principal frequencies and inradius in convex sets*, arXiv:1808.09684 (2018),
  Theorem 1.2, p. 3 (at p = 2, π₂ = π by (2.1)).
-/

public section

open Metric Set MeasureTheory Filter
open scoped NNReal Topology

namespace TauCeti

private theorem scaled_angle_mem_Ioc {R t : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    Real.pi / (2 * R) * t ∈ Ioc 0 (Real.pi / 2) := by
  have hR : 0 < R := ht.trans_le htR
  have hc : 0 < Real.pi / (2 * R) := by positivity
  refine ⟨mul_pos hc ht, ?_⟩
  calc Real.pi / (2 * R) * t ≤ Real.pi / (2 * R) * R :=
        mul_le_mul_of_nonneg_left htR hc.le
    _ = Real.pi / 2 := by field_simp

private theorem sin_scaled_angle_pos {R t : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    0 < Real.sin (Real.pi / (2 * R) * t) := by
  have hangle := scaled_angle_mem_Ioc ht htR
  exact Real.sin_pos_of_pos_of_lt_pi hangle.1 (by linarith [hangle.2, Real.pi_pos])

section Deriv

variable {E : Type*} [NormedAddCommGroup E]

private theorem fderiv_clamped_infDist_comp_mul_sq [NormedSpace ℝ E]
    {Ω : Set E} {φ : E → ℝ} {g : ℝ → ℝ} {α R g' : ℝ} {x : E}
    (hd : DifferentiableAt ℝ (fun y ↦ infDist y Ωᶜ) x) (hφ : DifferentiableAt ℝ φ x)
    (hg : HasDerivAt g g' (infDist x Ωᶜ))
    (hclamp : (fun y ↦ min (max (infDist y Ωᶜ) α) R) =ᶠ[𝓝 x] fun y ↦ infDist y Ωᶜ) :
    fderiv ℝ (fun y ↦ g (min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) x =
      (g' * (φ x * φ x)) • fderiv ℝ (fun y ↦ infDist y Ωᶜ) x +
        (g (infDist x Ωᶜ) * (2 * φ x)) • fderiv ℝ φ x := by
  have h := (hg.comp_hasFDerivAt x hd.hasFDerivAt).mul (hφ.hasFDerivAt.mul hφ.hasFDerivAt)
  have heq : (fun y ↦ g (min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) =ᶠ[𝓝 x]
      (g ∘ fun y ↦ infDist y Ωᶜ) * (φ * φ) := hclamp.mono fun y hy ↦ by
        dsimp only at hy
        simp only [Pi.mul_apply, Function.comp_apply, hy]
  rw [heq.fderiv_eq, h.fderiv]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply]
  ring

end Deriv

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Clamping the distance leaves it locally unchanged above the lower clamp when it is bounded
by the upper clamp on the domain. -/
private theorem min_max_infDist_eventuallyEq {X : Type*} [PseudoMetricSpace X]
    {Ω : Set X} {R α : ℝ} (hR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R)
    {x : X} (hx : x ∈ Ω) (hα : α < infDist x Ωᶜ) :
    (fun y ↦ min (max (infDist y Ωᶜ) α) R) =ᶠ[𝓝 x] fun y ↦ infDist y Ωᶜ := by
  have hcont : Continuous (fun y ↦ infDist y Ωᶜ) :=
    (lipschitz_infDist_pt (s := Ωᶜ)).continuous
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hα)] with y hyα
  rw [max_eq_left hyα.le]
  refine min_eq_left ?_
  by_cases hy : y ∈ Ω
  · exact hR y hy
  · rw [infDist_zero_of_mem (show y ∈ Ωᶜ from hy)]
    exact infDist_nonneg.trans (hR x hx)

private theorem sum_fderiv_clamped_le {Ω : Set E} {R α c : ℝ} {φ : E → ℝ}
    (hR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R) {x : E}
    (hpos : x ∈ tsupport φ → α < infDist x Ωᶜ)
    (hsin : x ∈ tsupport φ → Real.sin (c * infDist x Ωᶜ) ≠ 0)
    (hφ : DifferentiableAt ℝ φ x) (hd : DifferentiableAt ℝ (fun y ↦ infDist y Ωᶜ) x) :
    ∑ k, fderiv ℝ (fun y ↦ c * Real.cot (c * min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) x
          (stdOrthonormalBasis ℝ E k) *
        fderiv ℝ (fun y ↦ infDist y Ωᶜ) x (stdOrthonormalBasis ℝ E k) ≤
      ‖fderiv ℝ φ x‖ ^ 2 - c ^ 2 * φ x ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  set d : E → ℝ := fun y ↦ infDist y Ωᶜ with hddef
  set g : ℝ → ℝ := fun t ↦ c * Real.cot (c * t) with hgdef
  have hweight : (fun y ↦ c * Real.cot (c * min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) =
      (fun y ↦ g (min (max (d y) α) R) * (φ y * φ y)) := by
    simp only [hgdef, hddef]
  rw [hweight]
  by_cases hx : x ∈ tsupport φ
  · have hdist : infDist x Ωᶜ ≠ 0 := fun h ↦ hsin hx (by simp [h])
    have hne : Ωᶜ.Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h ↦ hdist (by rw [h, infDist_empty])
    have hclosure : x ∉ closure Ωᶜ := fun h ↦ hdist (infDist_zero_of_mem_closure h)
    have hxΩ : x ∈ Ω := not_not.mp fun h ↦ hclosure (subset_closure h)
    have hnorm := norm_fderiv_infDist_eq_one hne hclosure hd
    have hg : HasDerivAt g (-c ^ 2 - g (d x) ^ 2) (d x) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c (d x) := by
        simpa using (hasDerivAt_id (d x)).const_mul c
      refine (((Real.hasDerivAt_cot (hsin hx)).comp (d x) hlin).const_mul c).congr_deriv ?_
      rw [Real.inv_sin_sq_eq_one_add_cot_sq (hsin hx)]
      simp only [hgdef, hddef]
      ring
    rw [fderiv_clamped_infDist_comp_mul_sq hd hφ hg
      (min_max_infDist_eventuallyEq hR hxΩ (hpos hx))]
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

section IntegralEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The integral inequality obtained by testing the concavity of the distance against the
auxiliary function. -/
private theorem integral_sq_le_of_clamped {Ω : Set E} {R α c : ℝ} {φ : E → ℝ}
    (hΩc : Convex ℝ Ω) (hΩ : IsOpen Ω)
    (hR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R)
    (hpos : ∀ x ∈ tsupport φ, α < infDist x Ωᶜ)
    (hsin : ∀ x ∈ tsupport φ, Real.sin (c * infDist x Ωᶜ) ≠ 0)
    {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hI0 : Integrable (fun x ↦ φ x ^ 2) μ)
    (hI1 : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) μ)
    {η : E → ℝ}
    (hηdef : η = fun y ↦ c * Real.cot (c * min (max (infDist y Ωᶜ) α) R) * (φ y * φ y))
    {C : ℝ≥0} (hηL : LipschitzWith C η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) (hη0 : ∀ x, 0 ≤ η x) :
    c ^ 2 * ∫ x, φ x ^ 2 ∂μ ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  let d : E → ℝ := fun y ↦ infDist y Ωᶜ
  have hdL : LipschitzWith 1 d := lipschitz_infDist_pt (s := Ωᶜ)
  have hId (k) : Integrable (fun x ↦ fderiv ℝ η x (b k) * fderiv ℝ d x (b k)) μ :=
    hηL.integrable_fderiv_apply_mul_fderiv_apply_of_hasCompactSupport hηc hdL (b k) (b k)
  have hnonneg : 0 ≤ ∫ x, ∑ k, fderiv ℝ η x (b k) * fderiv ℝ d x (b k) ∂μ := by
    rw [integral_finsetSum _ fun k _ ↦ hId k]
    exact Finset.sum_nonneg fun k _ ↦
      hΩc.concaveOn_infDist_compl.integral_fderiv_apply_mul_fderiv_apply_nonneg
        hΩ hηL hηc hηΩ hη0 (b k)
  have hle : (∫ x, ∑ k, fderiv ℝ η x (b k) * fderiv ℝ d x (b k) ∂μ) ≤
      ∫ x, ‖fderiv ℝ φ x‖ ^ 2 - c ^ 2 * φ x ^ 2 ∂μ := by
    apply integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hId k)
      (hI1.sub (hI0.const_mul _))
    filter_upwards [hφ.ae_differentiableAt (μ := μ), hdL.ae_differentiableAt (μ := μ)] with
      x hxφ hxd
    subst hηdef
    exact sum_fderiv_clamped_le hR (hpos x) (hsin x) hxφ hxd
  rw [integral_sub hI1 (hI0.const_mul _), integral_const_mul] at hle
  linarith

end IntegralEstimate

section Construction

variable {E : Type*} [PseudoMetricSpace E]

/-- The cotangent weight `c cot(c d) φ²`, with `c = π / (2R)` and the distance `d` to `Ωᶜ`
clamped to `[α, R]`, is a nonnegative Lipschitz function with compact support in `tsupport φ`. -/
private theorem exists_lipschitzWith_cot_weight {Ω : Set E} {R α : ℝ} {Kφ : ℝ≥0}
    {φ η : E → ℝ} (hα : 0 < α) (hαR : α ≤ R) (hφ : LipschitzWith Kφ φ)
    (hφc : HasCompactSupport φ)
    (hηdef : η = fun y ↦ Real.pi / (2 * R) *
      Real.cot (Real.pi / (2 * R) * min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) :
    (∃ C, LipschitzWith C η) ∧ HasCompactSupport η ∧ tsupport η ⊆ tsupport φ ∧
      ∀ x, 0 ≤ η x := by
  subst hηdef
  let g : ℝ → ℝ := fun t ↦ Real.pi / (2 * R) * Real.cot (Real.pi / (2 * R) * t)
  let e : E → ℝ := fun y ↦ min (max (infDist y Ωᶜ) α) R
  -- The ordered clamp endpoints keep all evaluations in the regularity interval.
  have hemem (x : E) : e x ∈ Icc α R := ⟨le_min (le_max_right _ _) hαR, min_le_right _ _⟩
  have hsupp : tsupport (fun y ↦ g (e y) * (φ y * φ y)) ⊆ tsupport φ :=
    (tsupport_mul_subset_right (g := fun y ↦ φ y * φ y)).trans tsupport_mul_subset_left
  refine ⟨?_, hφc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp, fun x ↦ ?_⟩
  · have hLip : ∃ K, LipschitzOnWith K g (Icc α R) := by
      dsimp only [g]
      simp_rw [Real.cot_eq_cos_div_sin]
      apply ContDiffOn.exists_lipschitzOnWith (n := 1) _ one_ne_zero (convex_Icc α R) isCompact_Icc
      apply contDiffOn_const.mul
      apply ContDiffOn.div
      · fun_prop
      · fun_prop
      · intro t ht
        exact (sin_scaled_angle_pos (hα.trans_le ht.1) ht.2).ne'
    obtain ⟨K, hK⟩ := hLip
    obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L (fun x ↦ φ x * φ x) :=
      hφ.lipschitzOnWith.exists_lipschitzWith_mul_of_hasCompactSupport hφ hφc (subset_univ _)
    have he : LipschitzWith 1 e := ((lipschitz_infDist_pt (s := Ωᶜ)).max_const α).min_const R
    have hge : LipschitzOnWith K (fun x ↦ g (e x)) univ := by
      simpa [Function.comp_def] using
        hK.comp he.lipschitzOnWith (s := univ) (fun x _ ↦ hemem x)
    obtain ⟨C, hC⟩ := hge.exists_lipschitzWith_mul_of_hasCompactSupport hL
      (hφc.comp_left (g := fun t : ℝ ↦ t * t) (by simp)) (subset_univ _)
    refine ⟨C, ?_⟩
    convert hC using 1
    funext x
    exact mul_comm _ _
  · have ht := hemem x
    have hangle := scaled_angle_mem_Ioc (hα.trans_le ht.1) ht.2
    have hs := sin_scaled_angle_pos (hα.trans_le ht.1) ht.2
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hangle.1, Real.pi_pos], hangle.2⟩
    have hRpos := hα.trans_le hαR
    have hc0 : 0 < Real.pi / (2 * R) := by positivity
    refine mul_nonneg (mul_nonneg hc0.le ?_) (mul_self_nonneg _)
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg hc hs.le

end Construction

end TauCeti

open TauCeti in
/-- **The Hersch–Protter inequality.** Let `Ω` be an open convex set in a finite-dimensional
real inner product space, and suppose every open ball in `Ω` has radius at most `R`. For every
Lipschitz function `φ` with compact support in `Ω` and every additive Haar measure `μ` on the
Borel sets,
`((π / (2R))²) ∫ φ² dμ ≤ ∫ ‖Dφ‖² dμ`. -/
theorem Convex.sq_pi_div_two_mul_mul_integral_sq_le_integral_sq_norm_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩc : Convex ℝ Ω) (hΩ : IsOpen Ω) {R : ℝ}
    (hR : ∀ x r, ball x r ⊆ Ω → r ≤ R)
    {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    (Real.pi / (2 * R)) ^ 2 * ∫ x, φ x ^ 2 ∂μ ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ∂μ := by
  have hI0 : Integrable (fun x ↦ φ x ^ 2) μ :=
    hφ.continuous.integrable_sq_of_hasCompactSupport hφc
  have hI1 : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) μ :=
    hφ.integrable_norm_fderiv_sq (𝕜 := ℝ) hφc
  rcases (tsupport φ).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · have h0 : ∀ x, φ x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport (by simp [hempty])
    have hl : (∫ x, φ x ^ 2 ∂μ) = 0 := by simp [h0]
    rw [hl, mul_zero]
    exact integral_nonneg fun x ↦ sq_nonneg _
  have hne : Ωᶜ.Nonempty := by
    by_contra h
    have huniv : Ω = univ := compl_empty_iff.1 (not_nonempty_iff_eq_empty.1 h)
    have := hR x₀ (R + 1) (by simp [huniv])
    linarith
  have hdR : ∀ y ∈ Ω, infDist y Ωᶜ ≤ R := fun y _ ↦ hR y _ ball_infDist_compl_subset
  have hRpos : 0 < R := (hΩ.infDist_compl_pos hne (hφΩ hx₀)).trans_le (hdR x₀ (hφΩ hx₀))
  -- Clamp the distance below by some `α > 0` on `tsupport φ` and test with the cotangent weight.
  obtain ⟨δ, hδ, hδK⟩ := hφc.isCompact.exists_pos_forall_le_infDist_compl hΩ hne hφΩ
  let α := min δ R / 2
  have hα : 0 < α := div_pos (lt_min hδ hRpos) (by norm_num)
  have hαR : α ≤ R := by dsimp [α]; linarith [min_le_right δ R]
  have hαK (x : E) (hx : x ∈ tsupport φ) : α < infDist x Ωᶜ := by
    dsimp [α]
    linarith [min_le_left δ R, hδK x hx]
  obtain ⟨⟨C, hηL⟩, hηc, hηsupp, hη0⟩ :=
    exists_lipschitzWith_cot_weight (Ω := Ω) hα hαR hφ hφc rfl
  have hsin : ∀ x ∈ tsupport φ, Real.sin (Real.pi / (2 * R) * infDist x Ωᶜ) ≠ 0 :=
    fun x hx ↦ (sin_scaled_angle_pos (hα.trans (hαK x hx)) (hdR x (hφΩ hx))).ne'
  exact integral_sq_le_of_clamped hΩc hΩ hdR hαK hsin hφ hI0 hI1 rfl hηL hηc
    (hηsupp.trans hφΩ) hη0
