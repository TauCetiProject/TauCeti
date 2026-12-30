/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.LaplaceTransform.Decay

/-!
# Decay of the first-order Dirac scattering term

The first-order term in the reflection function is a finite-interval Laplace integral with
spectral parameter `-2iz`. It vanishes at infinity in the closed upper half-plane.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

/-- For an integrable potential, the first-order Dirac scattering integral tends to zero as the
spectral parameter escapes to infinity in the closed upper half-plane. -/
theorem tendsto_diracScattering_firstOrder_cocompact {q : ℝ → ℂ} {t : ℝ}
    (ht : 0 ≤ t) (hq : IntegrableOn q (Icc 0 t)) :
    Tendsto (fun z : ℂ ↦ ∫ s in (0 : ℝ)..t, q s * exp (2 * I * (s * z)))
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) := by
  let c : ℂ := -2 * I
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hCocompact : Tendsto (fun z : ℂ ↦ c * z) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.mulLeft₀ c hc).isClosedEmbedding.tendsto_cocompact
  have hmap : Tendsto (fun z : ℂ ↦ c * z)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}) := by
    refine tendsto_inf.mpr ⟨hCocompact.mono_left inf_le_left, tendsto_principal.mpr ?_⟩
    apply mem_inf_of_right
    refine mem_principal.mpr fun z hz ↦ ?_
    have hz' : 0 ≤ z.im := by simpa only [mem_ofPred_eq] using hz
    have hre : (c * z).re = 2 * z.im := by simp [c, mul_re, mul_im]
    simpa only [mem_ofPred_eq, hre] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz'
  have h := tendsto_intervalIntegral_smul_cexp_neg_mul_cocompact ht
    (hq.mono_set Ioc_subset_Icc_self) 0
  refine (h.comp hmap).congr ?_
  intro z
  simp only [Function.comp_apply]
  apply intervalIntegral.integral_congr
  intro s _
  have he : -(c * z) * (s : ℂ) = 2 * I * (s * z) := by
    dsimp only [c]
    ring
  simp only [smul_eq_mul, he]
  exact mul_comm _ _

end TauCeti
