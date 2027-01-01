/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Lipschitz
import TauCeti.Analysis.Convex.Semiconcave.Basic

/-!
# Concave functions have nonpositive distributional second derivatives

Let `u` be concave on an open set `Ω` of a finite-dimensional real normed space. For a
nonnegative Lipschitz test function `η` with compact support in `Ω` and any direction `v`, the
integral of `Dη(v) * Du(v)` is nonnegative (`ConcaveOn.integral_fderiv_mul_fderiv_nonneg`). This
is the weak form of the statement that the second derivative of a concave function is
nonpositive. It requires no second differentiability of `u` and no condition on `u` outside `Ω`,
and applies for instance to the distance to the complement of a convex set.

The finite-difference form, for a continuous function whose second differences are nonpositive
on the support of the test function, is `Continuous.integral_sub_mul_sub_nonneg`.
-/

public section

open Metric Set MeasureTheory Filter
open scoped NNReal Topology

/-- Tested against a nonnegative compactly supported function `η`, the second difference of a
continuous function `u` with step `w` is nonpositive, provided `u (x + w) + u (x - w) ≤ 2 u x`
on the support of `η`. -/
theorem Continuous.integral_sub_mul_sub_nonneg {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant] {u η : E → ℝ}
    (hu : Continuous u) (hηL : Continuous η)
    (hηc : HasCompactSupport η) (hη : ∀ x, 0 ≤ η x) {w : E}
    (hw : ∀ x ∈ tsupport η, u (x + w) + u (x - w) ≤ 2 * u x) :
    0 ≤ ∫ x, (η (x + w) - η x) * (u (x + w) - u x) ∂μ := by
  have hint (g : E → ℝ) (hg : Continuous g) (a : E) :
      Integrable (fun x ↦ η (x + a) * g x) μ :=
    ((hηL.comp (continuous_id.add continuous_const)).mul hg).integrable_of_hasCompactSupport
      (hηc.comp_homeomorph (Homeomorph.addRight a)).mul_right
  have hA : Integrable (fun x ↦ η x * (u (x + w) - u x)) μ := by
    simpa using hint (fun x ↦ u (x + w) - u x) (by fun_prop) 0
  have hB : Integrable (fun x ↦ η x * (u (x + -w) - u x)) μ := by
    simpa using hint (fun x ↦ u (x + -w) - u x) (by fun_prop) 0
  have hB' : Integrable (fun x ↦ η (x + w) * (u x - u (x + w))) μ :=
    hint (fun x ↦ u x - u (x + w)) (by fun_prop) w
  have hpoint (x : E) :
      η x * (u (x + w) - u x) + η x * (u (x + -w) - u x) ≤ 0 := by
    by_cases hx : η x = 0
    · simp [hx]
    · have h := hw x (subset_tsupport η hx)
      rw [sub_eq_add_neg] at h
      have hle : (u (x + w) - u x) + (u (x + -w) - u x) ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hη x) hle]
  have hsum : (∫ x, η x * (u (x + w) - u x) ∂μ) +
      (∫ x, η x * (u (x + -w) - u x) ∂μ) ≤ 0 := by
    rw [← integral_add hA hB]
    exact integral_nonpos hpoint
  have htrans : (∫ x, η (x + w) * (u x - u (x + w)) ∂μ) =
      ∫ x, η x * (u (x + -w) - u x) ∂μ := by
    rw [← integral_add_right_eq_self (fun x ↦ η x * (u (x + -w) - u x)) w]
    simp
  have hdiff : (∫ x, (η (x + w) - η x) * (u (x + w) - u x) ∂μ) =
      -((∫ x, η x * (u (x + w) - u x) ∂μ) +
        ∫ x, η (x + w) * (u x - u (x + w)) ∂μ) := by
    rw [← integral_add hA hB', ← integral_neg]
    congr 1
    funext x
    ring
  rw [hdiff, htrans]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {u η : E → ℝ} {D : ℝ≥0}

/-- **Concave functions have nonpositive weak second derivatives.** Let `u` be concave on an open
set `Ω` of a finite-dimensional space, and let `η` be a nonnegative Lipschitz function with
compact support in `Ω`. Then for every direction `v`, the integral of the product of the
derivatives of `η` and `u` in the direction `v` is nonnegative. -/
theorem ConcaveOn.integral_fderiv_mul_fderiv_nonneg [FiniteDimensional ℝ E]
    (hu : ConcaveOn ℝ Ω u) (hΩ : IsOpen Ω) (hηL : LipschitzWith D η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (hη : ∀ x, 0 ≤ η x) (v : E) :
    0 ≤ ∫ x, fderiv ℝ η x v * fderiv ℝ u x v ∂μ := by
  obtain ⟨δ, hδ, hδΩ⟩ := IsCompact.exists_cthickening_subset_open hηc hΩ hηΩ
  have hK : IsCompact (cthickening δ (tsupport η)) := IsCompact.cthickening hηc
  -- Replace `u` by a globally Lipschitz function `uₑ` that agrees with it near `tsupport η`.
  obtain ⟨C, hC⟩ : ∃ C, LipschitzOnWith C u (cthickening δ (tsupport η)) := by
    exact ((hu.locallyLipschitzOn hΩ).mono hδΩ).exists_lipschitzOnWith_of_compact hK
  obtain ⟨uₑ, huₑL, huₑ⟩ := hC.extend_real
  have hfd (x : E) : fderiv ℝ η x v * fderiv ℝ u x v = fderiv ℝ η x v * fderiv ℝ uₑ x v := by
    by_cases hx : x ∈ tsupport η
    · have hev : u =ᶠ[𝓝 x] uₑ := by
        filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ _ hx)] with y hy
        exact huₑ (thickening_subset_cthickening _ _ hy)
      rw [hev.fderiv_eq]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  simp_rw [hfd]
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ < δ := by
    have hc : Continuous (fun t : ℝ ↦ t * ‖v‖) := by fun_prop
    have : ∀ᶠ t : ℝ in 𝓝 0, t * ‖v‖ < δ :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
    exact nhdsWithin_le_nhds this
  refine ge_of_tendsto
    ((hηL.tendsto_integral_differenceQuotient_mul_differenceQuotient hηc huₑL v).mono_left
      (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) htδ
  have hnorm : ‖t • v‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact htδ.le
  have hmem (x : E) (hx : x ∈ tsupport η) (w : E) (hw : ‖w‖ ≤ δ) :
      x + w ∈ cthickening δ (tsupport η) :=
    mem_cthickening_of_dist_le _ x δ _ hx (by simpa [dist_eq_norm] using hw)
  -- Midpoint concavity of `u` along `t • v` transfers to `uₑ` near `tsupport η`.
  have hmid (x : E) (hx : x ∈ tsupport η) : uₑ (x + t • v) + uₑ (x - t • v) ≤ 2 * uₑ x := by
    have h1 := hmem x hx (t • v) hnorm
    have h2 := hmem x hx (-(t • v)) (by rwa [norm_neg])
    rw [← sub_eq_add_neg] at h2
    have h0 : x ∈ cthickening δ (tsupport η) := self_subset_cthickening _ hx
    have hs : StrongConcaveOn Ω (-(0 : ℝ)) u := by simpa using hu
    have hm := hs.sub_two_mul_add_le (hδΩ h1) (hδΩ h2)
    rw [← huₑ h1, ← huₑ h2, ← huₑ h0]
    simp only [zero_mul] at hm
    linarith
  have hfin := huₑL.continuous.integral_sub_mul_sub_nonneg (μ := μ) hηL.continuous hηc hη hmid
  have heq : (fun x ↦ TauCeti.differenceQuotient η v t x * TauCeti.differenceQuotient uₑ v t x) =
      fun x ↦ (t⁻¹ * t⁻¹) * ((η (x + t • v) - η x) * (uₑ (x + t • v) - uₑ x)) := by
    funext x
    simp only [TauCeti.differenceQuotient_apply, smul_eq_mul]
    ring
  rw [heq, integral_const_mul]
  exact mul_nonneg (mul_self_nonneg _) hfin
