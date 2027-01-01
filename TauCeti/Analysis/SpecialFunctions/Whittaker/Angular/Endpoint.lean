/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Angular.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Endpoints of the angular Whittaker primitive

The primitive is uniformly bounded by a positive sine power. This controls both
boundary terms in the angular integration by parts.
-/

public section

open Complex Filter Set
open scoped Topology

namespace TauCeti

/-- On a compact set of parameters (ε, μ, s, t) with positive time and 0 < σ ≤ Re s,
the angular primitive on (0, π) is bounded by a constant times sin(θ)^σ. -/
theorem exists_norm_whittakerAngularPrimitive_le_mul_sin_rpow
    {K : Set (ℂ × ℂ × ℂ × ℝ)} (hK : IsCompact K) {σ : ℝ} (hσ : 0 < σ)
    (ht : ∀ p ∈ K, 0 < p.2.2.2) (hs : ∀ p ∈ K, σ ≤ p.2.2.1.re) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ θ ∈ Ioo 0 Real.pi,
      ‖whittakerAngularPrimitive p.1 p.2.1 p.2.2.1 p.2.2.2 θ‖ ≤ C * Real.sin θ ^ σ := by
  obtain ⟨C, hC, hB⟩ := exists_norm_iteratedDeriv_whittakerAngularKernel_le hK hσ ht hs
  refine ⟨C, hC, ?_⟩
  intro p hp θ hθ
  have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hB₀ := hB p hp θ hθ 0 (by decide)
  rw [iteratedDeriv_zero] at hB₀
  calc
    _ = ‖whittakerAngularKernel p.1 p.2.1 p.2.2.1 p.2.2.2 θ‖ * Real.sin θ := by
      rw [whittakerAngularKernel_def, norm_div, Complex.norm_of_nonneg hu.le]
      exact (div_mul_cancel₀ _ hu.ne').symm
    _ ≤ (C * Real.sin θ ^ (σ - 1)) * Real.sin θ :=
      mul_le_mul_of_nonneg_right hB₀ hu.le
    _ = _ := by rw [mul_assoc, ← Real.rpow_add_one hu.ne', sub_add_cancel]

/-- For δ ∈ (0, π), the primitive scaled by 2εi/t at δ and π − δ
is uniformly bounded by a constant times δ^σ on compact parameter sets with
positive time and 0 < σ ≤ Re s. -/
theorem exists_norm_const_mul_whittakerAngularPrimitive_cutoff_le
    {K : Set (ℂ × ℂ × ℂ × ℝ)} (hK : IsCompact K) {σ : ℝ} (hσ : 0 < σ)
    (ht : ∀ p ∈ K, 0 < p.2.2.2) (hs : ∀ p ∈ K, σ ≤ p.2.2.1.re) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ δ ∈ Ioo 0 Real.pi,
      ∀ θ ∈ ({δ, Real.pi - δ} : Set ℝ),
        ‖(2 * p.1 * I / (p.2.2.2 : ℂ)) *
          whittakerAngularPrimitive p.1 p.2.1 p.2.2.1 p.2.2.2 θ‖ ≤ C * δ ^ σ := by
  let A (p : ℂ × ℂ × ℂ × ℝ) : ℂ := 2 * p.1 * I / (p.2.2.2 : ℂ)
  have hc : ContinuousOn A K := by
    have hu : Continuous (fun p : ℂ × ℂ × ℂ × ℝ ↦ 2 * p.1 * I) := by fun_prop
    have hv : Continuous (fun p : ℂ × ℂ × ℂ × ℝ ↦ (p.2.2.2 : ℂ)) := by fun_prop
    exact hu.continuousOn.div hv.continuousOn fun p hp ↦ ofReal_ne_zero.mpr (ht p hp).ne'
  obtain ⟨B, hA⟩ := (hK.image_of_continuousOn hc.norm).bddAbove
  obtain ⟨C, hC, hB⟩ := exists_norm_whittakerAngularPrimitive_le_mul_sin_rpow hK hσ ht hs
  have hB₀ : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max B 1 * C, mul_pos hB₀ hC, ?_⟩
  intro p hp δ hδ θ hθ
  have hθ' : θ = δ ∨ θ = Real.pi - δ := by simpa using hθ
  have hI : θ ∈ Ioo 0 Real.pi := by
    rcases hθ' with rfl | rfl
    · exact hδ
    · exact ⟨sub_pos.mpr hδ.2, sub_lt_self _ hδ.1⟩
  have hsin : Real.sin θ = Real.sin δ := by
    rcases hθ' with rfl | rfl
    · rfl
    · exact Real.sin_pi_sub δ
  have hpow : Real.sin θ ^ σ ≤ δ ^ σ := by
    rw [hsin]
    exact Real.rpow_le_rpow (Real.sin_nonneg_of_nonneg_of_le_pi hδ.1.le hδ.2.le)
      (Real.sin_le hδ.1.le) hσ.le
  have hnormA : ‖A p‖ ≤ max B 1 := (hA ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have hG := (hB p hp θ hI).trans (mul_le_mul_of_nonneg_left hpow hC.le)
  rw [norm_mul, mul_assoc (max B 1) C]
  exact mul_le_mul hnormA hG (norm_nonneg _) hB₀.le

/-- For positive time and positive real part of s, the angular primitive tends to zero
along a filter converging to a zero of the sine and eventually in (0, π). -/
theorem tendsto_whittakerAngularPrimitive_of_eventually_mem_Ioo
    {ε μ s : ℂ} {t x : ℝ} (hs : 0 < s.re) (ht : 0 < t)
    (hx : Real.sin x = 0) {l : Filter ℝ} (hl : l ≤ 𝓝 x)
    (hI : ∀ᶠ θ in l, θ ∈ Ioo 0 Real.pi) :
    Tendsto (whittakerAngularPrimitive ε μ s t) l (𝓝 0) := by
  let p : ℂ × ℂ × ℂ × ℝ := (ε, μ, s, t)
  have htime (q : ℂ × ℂ × ℂ × ℝ) (hq : q ∈ ({p} : Set _)) : 0 < q.2.2.2 := by
    simpa only [mem_singleton_iff.mp hq] using ht
  have hreal (q : ℂ × ℂ × ℂ × ℝ) (hq : q ∈ ({p} : Set _)) : s.re ≤ q.2.2.1.re := by
    simp only [mem_singleton_iff.mp hq, p, le_refl]
  obtain ⟨C, _, hB⟩ := exists_norm_whittakerAngularPrimitive_le_mul_sin_rpow
    isCompact_singleton hs htime hreal
  have hc : Continuous (fun θ : ℝ ↦ C * Real.sin θ ^ s.re) :=
    continuous_const.mul (Real.continuous_sin.rpow_const fun _ ↦ Or.inr hs.le)
  refine squeeze_zero_norm' (hI.mono fun θ hθ ↦ hB p (mem_singleton p) θ hθ) ?_
  simpa only [hx, Real.zero_rpow hs.ne', mul_zero] using (hc.tendsto x).mono_left hl

end TauCeti
