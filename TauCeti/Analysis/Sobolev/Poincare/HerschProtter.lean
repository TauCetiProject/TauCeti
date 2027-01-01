/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Lipschitz
import TauCeti.Analysis.Convex.ConcaveDerivative
import TauCeti.Analysis.Convex.Distance
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent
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

The proof tests the weak concavity of the distance `d` to the complement with a clamped
`curvatureCotangent (c ^ 2)` weight times `φ²`, where `c = π / (2R)`. The positive lower
clamp is inactive on the support of `φ`. Summing over orthonormal directions yields the
energy inequality.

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
    (hsin : x ∈ tsupport φ → curvatureSine (c ^ 2) (infDist x Ωᶜ) ≠ 0)
    (hφ : DifferentiableAt ℝ φ x) (hd : DifferentiableAt ℝ (fun y ↦ infDist y Ωᶜ) x) :
    ∑ k, fderiv ℝ (fun y ↦
          curvatureCotangent (c ^ 2) (min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) x
          (stdOrthonormalBasis ℝ E k) *
        fderiv ℝ (fun y ↦ infDist y Ωᶜ) x (stdOrthonormalBasis ℝ E k) ≤
      ‖fderiv ℝ φ x‖ ^ 2 - c ^ 2 * φ x ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  set d : E → ℝ := fun y ↦ infDist y Ωᶜ
  set g := curvatureCotangent (c ^ 2)
  by_cases hx : x ∈ tsupport φ
  · have hdist : infDist x Ωᶜ ≠ 0 := fun h ↦ hsin hx (by simp [h])
    have hne : Ωᶜ.Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h ↦ hdist (by rw [h, infDist_empty])
    have hclosure : x ∉ closure Ωᶜ := fun h ↦ hdist (infDist_zero_of_mem_closure h)
    have hxΩ : x ∈ Ω := not_not.mp fun h ↦ hclosure (subset_closure h)
    have hnorm := norm_fderiv_infDist_eq_one hne hclosure hd
    have hg : HasDerivAt g (-g (d x) ^ 2 - c ^ 2) (d x) :=
      hasDerivAt_curvatureCotangent (hsin hx)
    rw [fderiv_clamped_infDist_comp_mul_sq hd hφ hg
      (min_max_infDist_eventuallyEq hR hxΩ (hpos hx))]
    have hA : ‖fderiv ℝ φ x‖ ^ 2 = ∑ k, fderiv ℝ φ x (b k) ^ 2 := b.norm_dual _
    have hB : ‖fderiv ℝ d x‖ ^ 2 = ∑ k, fderiv ℝ d x (b k) ^ 2 := b.norm_dual _
    rw [hnorm, one_pow] at hB
    have hsq : 0 ≤ ∑ k, (fderiv ℝ φ x (b k) - φ x * g (d x) * fderiv ℝ d x (b k)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hid : (∑ k, fderiv ℝ φ x (b k) ^ 2) - c ^ 2 * φ x ^ 2 *
          (∑ k, fderiv ℝ d x (b k) ^ 2) -
        (∑ k, (((-g (d x) ^ 2 - c ^ 2) * (φ x * φ x)) • fderiv ℝ d x +
          (g (d x) * (2 * φ x)) • fderiv ℝ φ x) (b k) * fderiv ℝ d x (b k)) =
        ∑ k, (fderiv ℝ φ x (b k) - φ x * g (d x) * fderiv ℝ d x (b k)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [← hA, ← hB] at hid
    linarith
  · have hη : x ∉ tsupport (fun y ↦ g (min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) :=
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
    (hsin : ∀ x ∈ tsupport φ, curvatureSine (c ^ 2) (infDist x Ωᶜ) ≠ 0)
    {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hI0 : Integrable (fun x ↦ φ x ^ 2) μ)
    (hI1 : Integrable (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2) μ)
    {η : E → ℝ}
    (hηdef : η = fun y ↦
      curvatureCotangent (c ^ 2) (min (max (infDist y Ωᶜ) α) R) * (φ y * φ y))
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

/-- For ordered clamp endpoints `α ≤ R` and a compactly supported Lipschitz function `φ`,
the clamped curvature cotangent weight times `φ²` is nonnegative, Lipschitz, and compactly
supported in `tsupport φ` if the curvature sine is nonzero and the curvature cotangent is
nonnegative on `[α, R]`. -/
private theorem exists_lipschitzWith_cot_weight {Ω : Set E} {R α κ : ℝ} {Kφ : ℝ≥0}
    {φ η : E → ℝ} (hαR : α ≤ R)
    (hsin : ∀ t ∈ Icc α R, curvatureSine κ t ≠ 0)
    (hcot : ∀ t ∈ Icc α R, 0 ≤ curvatureCotangent κ t)
    (hφ : LipschitzWith Kφ φ) (hφc : HasCompactSupport φ)
    (hηdef : η = fun y ↦
      curvatureCotangent κ (min (max (infDist y Ωᶜ) α) R) * (φ y * φ y)) :
    (∃ C, LipschitzWith C η) ∧ HasCompactSupport η ∧ tsupport η ⊆ tsupport φ ∧
      ∀ x, 0 ≤ η x := by
  subst hηdef
  let g := curvatureCotangent κ
  let e : E → ℝ := fun y ↦ min (max (infDist y Ωᶜ) α) R
  -- The ordered clamp endpoints keep all evaluations in the regularity interval.
  have hemem (x : E) : e x ∈ Icc α R := ⟨le_min (le_max_right _ _) hαR, min_le_right _ _⟩
  have hsupp : tsupport (fun y ↦ g (e y) * (φ y * φ y)) ⊆ tsupport φ :=
    (tsupport_mul_subset_right (g := fun y ↦ φ y * φ y)).trans tsupport_mul_subset_left
  refine ⟨?_, hφc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp, fun x ↦ ?_⟩
  · have hLip : ∃ K, LipschitzOnWith K g (Icc α R) := by
      have hC := (contDiffOn_curvatureCotangent κ).mono (fun t ht ↦ hsin t ht)
      exact hC.exists_lipschitzOnWith (by simp) (convex_Icc α R) isCompact_Icc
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
  · exact mul_nonneg (hcot _ (hemem x)) (mul_self_nonneg _)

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
  let c := Real.pi / (2 * R)
  have hc : 0 < c := by dsimp [c]; positivity
  have hangle : c * R = Real.pi / 2 := by dsimp [c]; field_simp
  have hsin (t : ℝ) (ht : t ∈ Icc α R) : curvatureSine (c ^ 2) t ≠ 0 := by
    refine (curvatureSine_pos (hα.trans_le ht.1) fun _ ↦ ?_).ne'
    rw [Real.sqrt_sq hc.le, lt_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left ht.2 hc.le, Real.pi_pos]
  have hcot (t : ℝ) (ht : t ∈ Icc α R) : 0 ≤ curvatureCotangent (c ^ 2) t := by
    rcases ht.2.lt_or_eq with hlt | rfl
    · refine (curvatureCotangent_pos (hα.trans_le ht.1) fun _ ↦ ?_).le
      rw [Real.sqrt_sq hc.le, lt_div_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_left hlt hc]
    · rw [curvatureCotangent_of_pos (sq_pos_of_pos hc), Real.sqrt_sq hc.le, hangle,
        Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero]
  obtain ⟨⟨C, hηL⟩, hηc, hηsupp, hη0⟩ :=
    exists_lipschitzWith_cot_weight (Ω := Ω) (κ := c ^ 2) hαR hsin hcot hφ hφc rfl
  have hsin_support (x : E) (hx : x ∈ tsupport φ) :
      curvatureSine (c ^ 2) (infDist x Ωᶜ) ≠ 0 :=
    hsin _ ⟨(hαK x hx).le, hdR x (hφΩ hx)⟩
  exact integral_sq_le_of_clamped hΩc hΩ hdR hαK hsin_support hφ hI0 hI1 rfl hηL hηc
    (hηsupp.trans hφΩ) hη0
