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
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Lipschitz
import TauCeti.Analysis.Convex.Semiconcave.Basic
import TauCeti.MeasureTheory.Group.Integral

/-!
# Concave functions have nonpositive distributional second derivatives

Let `u` be concave on an open set `Ω` of a finite-dimensional real normed space. For a
nonnegative Lipschitz test function `η` with compact support in `Ω` and any direction `v`, the
integral of `Dη(v) * Du(v)` against an additive Haar measure is nonnegative
(`ConcaveOn.integral_fderiv_apply_mul_fderiv_apply_nonneg`). This is the weak form of
nonpositivity of the second derivative. It requires no second differentiability of `u` and no
condition on `u` outside `Ω`,
and applies for instance to the distance to the complement of a convex set. The product of
directional derivatives is integrable
(`LocallyLipschitzOn.integrable_fderiv_apply_mul_fderiv_apply`).

The corresponding finite-difference inequality for an integrable nonnegative test function
and an essentially bounded right difference is
`MeasureTheory.Integrable.integral_sub_mul_sub_nonneg`.
-/

public section

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {u η : E → ℝ} {D : ℝ≥0}

-- A single Lipschitz extension preserves the products needed for both weak-concavity results.
private theorem exists_lipschitzWith_eqOn_cthickening_fderiv_apply_mul_eq [ProperSpace E]
    (hu : LocallyLipschitzOn Ω u) (hΩ : IsOpen Ω) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) :
    ∃ δ > 0, cthickening δ (tsupport η) ⊆ Ω ∧
      ∃ (C : ℝ≥0) (uₑ : E → ℝ), LipschitzWith C uₑ ∧ EqOn u uₑ (cthickening δ (tsupport η)) ∧
        ∀ x v w, fderiv ℝ η x v * fderiv ℝ u x w = fderiv ℝ η x v * fderiv ℝ uₑ x w := by
  obtain ⟨δ, hδ, hδΩ⟩ := IsCompact.exists_cthickening_subset_open hηc hΩ hηΩ
  have hK : IsCompact (cthickening δ (tsupport η)) := IsCompact.cthickening hηc
  obtain ⟨C, hC⟩ : ∃ C, LipschitzOnWith C u (cthickening δ (tsupport η)) := by
    exact (hu.mono hδΩ).exists_lipschitzOnWith_of_compact hK
  obtain ⟨uₑ, huₑL, huₑ⟩ := hC.extend_real
  refine ⟨δ, hδ, hδΩ, C, uₑ, huₑL, huₑ, fun x v w ↦ ?_⟩
  by_cases hx : x ∈ tsupport η
  · have hev : u =ᶠ[𝓝 x] uₑ := by
      filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ _ hx)] with y hy
      exact huₑ (thickening_subset_cthickening _ _ hy)
    rw [hev.fderiv_eq]
  · simp [fderiv_of_notMem_tsupport ℝ hx]

variable [MeasurableSpace E] {μ : Measure E}

/-- The product of directional derivatives of a locally Lipschitz function on an open set
in a proper real normed space and a Lipschitz test function compactly supported in that set is
integrable for a measure finite on compact sets with measurable open sets. The directions can
differ. -/
theorem LocallyLipschitzOn.integrable_fderiv_apply_mul_fderiv_apply [ProperSpace E]
    [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ]
    (hu : LocallyLipschitzOn Ω u) (hΩ : IsOpen Ω) (hηL : LipschitzWith D η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (v w : E) :
    Integrable (fun x ↦ fderiv ℝ η x v * fderiv ℝ u x w) μ := by
  obtain ⟨_, _, _, _, _, huₑL, _, hfd⟩ :=
    exists_lipschitzWith_eqOn_cthickening_fderiv_apply_mul_eq hu hΩ hηc hηΩ
  exact (hηL.integrable_fderiv_apply_mul_fderiv_apply_of_hasCompactSupport hηc huₑL v w).congr
    (Eventually.of_forall fun x ↦ (hfd x v w).symm)

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **Concave functions have nonpositive weak second derivatives.** Let `u` be concave on an open
set `Ω` of a finite-dimensional real normed space, and let `η` be a nonnegative Lipschitz function
with compact support in `Ω`. For every direction `v`, the integral of the product of the
derivatives of `η` and `u` in that direction is nonnegative for any additive Haar measure
on the Borel sets. -/
theorem ConcaveOn.integral_fderiv_apply_mul_fderiv_apply_nonneg [FiniteDimensional ℝ E]
    (hu : ConcaveOn ℝ Ω u) (hΩ : IsOpen Ω) (hηL : LipschitzWith D η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (hη : ∀ x, 0 ≤ η x) (v : E) :
    0 ≤ ∫ x, fderiv ℝ η x v * fderiv ℝ u x v ∂μ := by
  obtain ⟨δ, hδ, hδΩ, C, uₑ, huₑL, huₑ, hfd⟩ :=
    exists_lipschitzWith_eqOn_cthickening_fderiv_apply_mul_eq (hu.locallyLipschitzOn hΩ) hΩ hηc hηΩ
  simp_rw [hfd]
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ < δ := by
    have hc : Continuous (fun t : ℝ ↦ t * ‖v‖) := by fun_prop
    have : ∀ᶠ t : ℝ in 𝓝 0, t * ‖v‖ < δ :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
    exact nhdsWithin_le_nhds this
  refine ge_of_tendsto
    ((hηL.tendsto_integral_differenceQuotient_mul_differenceQuotient hηc huₑL v v).mono_left
      (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) htδ
  have hnorm : ‖t • v‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact htδ.le
  have hmem (x : E) (hx : x ∈ tsupport η) (w : E) (hw : ‖w‖ ≤ δ) :
      x + w ∈ cthickening δ (tsupport η) :=
    mem_cthickening_of_dist_le _ x δ _ hx (by simpa [dist_eq_norm] using hw)
  -- Midpoint concavity of `u` along `t • v` transfers to `uₑ` near `tsupport η`.
  have hmid (x : E) (hx : x ∈ Function.support η) :
      uₑ (x + t • v) + uₑ (x - t • v) ≤ 2 * uₑ x := by
    have hx₀ := subset_tsupport η hx
    have h1 := hmem x hx₀ (t • v) hnorm
    have h2 := hmem x hx₀ (-(t • v)) (by rwa [norm_neg])
    rw [← sub_eq_add_neg] at h2
    have h0 : x ∈ cthickening δ (tsupport η) := self_subset_cthickening _ hx₀
    have hs : StrongConcaveOn Ω (-(0 : ℝ)) u := by simpa using hu
    have hm := hs.sub_two_mul_add_le (hδΩ h1) (hδΩ h2)
    rw [← huₑ h1, ← huₑ h2, ← huₑ h0]
    simp only [zero_mul] at hm
    linarith
  have hdiff : MemLp (fun x ↦ uₑ (x + t • v) - uₑ x) ∞ μ := by
    have hcont : Continuous (fun x ↦ uₑ (x + t • v) - uₑ x) :=
      (huₑL.continuous.comp (continuous_id.add_const _)).sub huₑL.continuous
    exact memLp_top_of_bound hcont.aestronglyMeasurable
      (C * ‖t • v‖) (Eventually.of_forall fun x ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using huₑL.dist_le_mul (x + t • v) x)
  have hηi : Integrable η μ := hηL.continuous.integrable_of_hasCompactSupport hηc
  have hfin := hηi.integral_sub_mul_sub_nonneg hdiff hη hmid
  have heq : (fun x ↦ TauCeti.differenceQuotient η v t x * TauCeti.differenceQuotient uₑ v t x) =
      fun x ↦ (t⁻¹ * t⁻¹) * ((η (x + t • v) - η x) * (uₑ (x + t • v) - uₑ x)) := by
    funext x
    simp only [TauCeti.differenceQuotient_apply, smul_eq_mul]
    ring
  rw [heq, integral_const_mul]
  exact mul_nonneg (mul_self_nonneg _) hfin
