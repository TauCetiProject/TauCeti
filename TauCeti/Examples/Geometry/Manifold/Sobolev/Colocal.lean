/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Colocal.WeakDifferential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Colocal weak derivatives on the line

Two maps `ℝ → ℝ` that show what colocal weak differentiability asks for.

* The map `x ↦ x⁻¹` is colocally weakly differentiable and its colocal weak differential is
  multiplication by `-(x²)⁻¹` (`TauCeti.Examples.hasColocalWeakMFDeriv_inv`), although it is not
  in `W^{1,1}_loc(ℝ)` (`TauCeti.Examples.not_memW1pLocM_inv`): it leaves every compact subset of
  the target near the singularity, where compactly supported functions do not see it.
* The sign function is bounded and has the classical derivative `0` away from the origin, but it is
  not colocally weakly differentiable
  (`TauCeti.Examples.not_isColocallyWeaklyDifferentiable_sign`).
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Manifold Topology

namespace TauCeti.Examples

/-- For a compactly supported `C¹` function `φ`, the function `x ↦ φ x⁻¹`, changed to `0` at the
origin, is `C¹`. -/
private theorem contDiff_update_comp_inv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ContDiff ℝ 1 (Function.update (fun x : ℝ ↦ φ x⁻¹) 0 0) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : ∀ᶠ x : ℝ in 𝓝[≠] 0, φ x⁻¹ = 0 := by
      have h := hφc.isCompact.compl_mem_cocompact
      have ht : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℝ) :=
        tendsto_inv₀_nhdsNE_zero
      rw [Metric.cobounded_eq_cocompact] at ht
      exact (ht.eventually h).mono fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsWithin_iff.1 h0] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [Function.update_of_ne hx0, hx hx0]
  · refine (hφ.contDiffAt.comp x (contDiffAt_inv ℝ hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [Function.update_of_ne hy, Function.comp_apply]

/-- **The inverse on the line.** The map `x ↦ x⁻¹` is colocally weakly differentiable, and its
colocal weak differential at `x` is multiplication by `-(x²)⁻¹`. -/
theorem hasColocalWeakMFDeriv_inv :
    HasColocalWeakMFDeriv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x⁻¹)
      fun x ↦ (-(x ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ := by
  refine hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.2
    ⟨isChartAEMeasurableMap_modelWithCornersSelf_iff.2 measurable_inv.aemeasurable,
      fun φ hφ hφc ↦ hasWeakMFDerivFun_modelWithCornersSelf_iff.2 ?_⟩
  rw [contMDiff_iff_contDiff] at hφ
  have hv := contDiff_update_comp_inv hφ hφc
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  refine ((hv.contDiffOn (s := ((⊤ : Opens ℝ) : Set ℝ))).hasWeakFDerivOn_fderiv
    (μ := volume)).congr_ae ?_ |>.congr_ae_deriv ?_
  · filter_upwards [ae_restrict_of_ae hne] with x hx
    rw [Function.update_of_ne hx, Function.comp_apply]
  · filter_upwards [ae_restrict_of_ae hne] with x hx
    have he : Function.update (fun x : ℝ ↦ φ x⁻¹) 0 0 =ᶠ[𝓝 x] φ ∘ fun x ↦ x⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [Function.update_of_ne hy, Function.comp_apply]
    have hd : HasFDerivAt (φ ∘ fun x ↦ x⁻¹) ((fderiv ℝ φ x⁻¹).comp
        ((-(x ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ)) x := by
      refine (hφ.differentiable one_ne_zero _).hasFDerivAt.comp x ?_
      convert (hasDerivAt_inv hx).hasFDerivAt using 1
      ext
      simp
    rw [he.fderiv_eq, hd.fderiv]
    exact ContinuousLinearMap.ext fun w ↦ ((mvfderiv_eq_fderiv_apply (𝕜 := ℝ) φ _ _).trans
      (congrArg (fderiv ℝ φ x⁻¹)
        (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := ℝ) x⁻¹ _))).symm

/-- The map `x ↦ x⁻¹` is not in `W^{1,1}_loc(ℝ)`: it is not locally integrable at the origin. -/
theorem not_memW1pLocM_inv : ¬ MemW1pLocM 𝓘(ℝ, ℝ) 1 fun x : ℝ ↦ x⁻¹ := by
  intro h
  have hloc := (memLpLoc_one_iff_locallyIntegrableOn (isOpen_univ.isLocallyClosed)).1
    (memW1pLocM_modelWithCornersSelf_iff.1 h).memLpLoc
  have hint : IntegrableOn (fun x : ℝ ↦ x⁻¹) (uIcc (-1) 1) :=
    hloc.integrableOn_compact_subset (subset_univ _) isCompact_uIcc
  have := (intervalIntegrable_inv_iff (a := (-1 : ℝ)) (b := 1)).1
    ((intervalIntegrable_iff' (by simp)).2 hint)
  rcases this with h | h
  · norm_num at h
  · exact h (by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num)

/-- The sign function of the line is not colocally weakly differentiable. -/
theorem not_isColocallyWeaklyDifferentiable_sign :
    ¬ IsColocallyWeaklyDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fun x : ℝ ↦ (SignType.sign x : ℝ) := by
  intro h
  -- A bump function around `1` that vanishes at `-1`.
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb1 : b 1 = 1 := b.eventuallyEq_one.eq_of_nhds
  have hb2 : b (-1) = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq])
  have hW := memW1pLocM_modelWithCornersSelf_iff.1
    (((isColocallyWeaklyDifferentiable_iff.1 h).2 b b.contDiff.contMDiff b.hasCompactSupport))
  obtain ⟨D, hD, -⟩ := hW.exists_hasWeakFDerivOn
  -- The composition takes countably many values, so its weak derivative vanishes.
  have hD0 : ∀ᵐ x ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), D x = 0 := by
    have hC : (b '' (range fun s : SignType ↦ (s : ℝ))).Countable :=
      (finite_range _).countable.image _
    exact (hD.ae_eq_zero_on_preimage hC).mono fun x hx ↦ hx ⟨_, ⟨_, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := (hD.congr_ae_deriv hD0).exists_ae_eq_const isPreconnected_univ
  replace hc : ∀ᵐ x : ℝ, b (SignType.sign x : ℝ) = c := by simpa using hc
  have key {s : Set ℝ} (hs : volume s ≠ 0) : ∃ x ∈ s, b (SignType.sign x : ℝ) = c := by
    by_contra! hcon
    exact hs (measure_mono_null (fun x hx ↦ hcon x hx) (ae_iff.1 hc))
  obtain ⟨x, hx, hxc⟩ := key (s := Ioi 0) (by simp)
  obtain ⟨y, hy, hyc⟩ := key (s := Iio 0) (by simp)
  rw [sign_pos hx, SignType.coe_one, hb1] at hxc
  rw [sign_neg hy, SignType.coe_neg_one, hb2] at hyc
  exact zero_ne_one (hyc.trans hxc.symm)

end TauCeti.Examples
