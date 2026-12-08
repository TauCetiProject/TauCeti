/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Weakly continuous families of densities

Let `ρ t` be a family of real densities on a measure space `(E, μ)`, indexed by time. It is weakly
continuous on a set `S` of times when `t ↦ ∫ ρ t g` is continuous on `S` for every test function
`g` in some class. This file records two consequences.

* If `ρ t` is bounded in `L¹` on a compact set `S` and weakly continuous against continuous
  compactly supported functions, then `t ↦ ∫ ρ t G t` is continuous on `S` for a test function
  `G t` that moves continuously in time inside a fixed compact set
  (`TauCeti.continuousOn_integral_mul`).
* A bound on `|∫ ρ t g|` at almost every time of `(a, b)` passes to every time of `[a, b]` for a
  family weakly continuous on `[a, b]` and equal to `ρ` at almost every time
  (`TauCeti.abs_integral_mul_le_of_ae`).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- **Time continuity of pairings.** Let `ρ t` be bounded in `L¹` on a compact set `S` of times and
weakly continuous against continuous compactly supported functions. If `G` is continuous on
`S × E` and vanishes off a fixed compact set, then `t ↦ ∫ ρ t G t` is continuous on `S`. -/
theorem continuousOn_integral_mul {ρ : ℝ → E → ℝ} {G : ℝ → E → ℝ} {S : Set ℝ} (hS : IsCompact S)
    {A : ℝ} (hρ : ∀ t ∈ S, Integrable (ρ t) μ) (hA : ∀ t ∈ S, ∫ x, ‖ρ t x‖ ∂μ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x ∂μ) S)
    {Kc : Set E} (hK : IsCompact Kc) (hG : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) (S ×ˢ univ))
    (hGK : ∀ t ∈ S, ∀ x ∉ Kc, G t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, ρ t x * G t x ∂μ) S := by
  intro t₀ ht₀
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA t₀ ht₀)
  have hGt (t : ℝ) (ht : t ∈ S) : Continuous (G t) :=
    continuousOn_univ.1 (hG.comp (f := fun x : E ↦ (t, x))
      (Continuous.prodMk_right t).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩)
  have hGs (t : ℝ) (ht : t ∈ S) : HasCompactSupport (G t) :=
    HasCompactSupport.intro hK fun x hx ↦ hGK t ht x hx
  have hGi (t : ℝ) (ht : t ∈ S) (t' : ℝ) (ht' : t' ∈ S) :
      Integrable (fun x ↦ ρ t' x * G t x) μ :=
    (hρ t' ht').mul_of_top_left ((hGt t ht).memLp_top_of_hasCompactSupport (hGs t ht) μ)
  have huc := (hS.prod hK).uniformContinuousOn_of_continuous
    (hG.mono (prod_mono subset_rfl (subset_univ _)))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set ε' := ε / (2 * (A + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousWithinAt_iff.1
    (hρc (G t₀) (hGt t₀ ht₀) (hGs t₀ ht₀) t₀ ht₀) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdt ↦ ?_⟩
  have hpt (x : E) : ‖G t x - G t₀ x‖ ≤ ε' := by
    by_cases hx : x ∈ Kc
    · have := hδ₁' (t, x) ⟨ht, hx⟩ (t₀, x) ⟨ht₀, hx⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdt.trans_le (min_le_left _ _))
      rw [← dist_eq_norm]; exact this.le
    · simp [hGK t ht x hx, hGK t₀ ht₀ x hx, hε'.le]
  have h1 : ‖∫ x, ρ t x * G t x ∂μ - ∫ x, ρ t x * G t₀ x ∂μ‖ ≤ A * ε' := by
    rw [← integral_sub (hGi t ht t ht) (hGi t₀ ht₀ t ht)]
    calc ‖∫ x, (ρ t x * G t x - ρ t x * G t₀ x) ∂μ‖ ≤ ∫ x, ‖ρ t x‖ * ε' ∂μ :=
          norm_integral_le_of_norm_le ((hρ t ht).norm.mul_const _) (ae_of_all _ fun x ↦ by
            rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left (hpt x) (norm_nonneg _))
      _ ≤ A * ε' := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hA t ht) hε'.le
  have h2 := hδ₂' ht (hdt.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h2 ⊢
  have hAε : A * ε' < ε / 2 := by
    rw [show A * ε' = ε / 2 * (A / (A + 1)) by simp only [ε']; field_simp]
    exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by linarith)).2 (by linarith))
  calc ‖∫ x, ρ t x * G t x ∂μ - ∫ x, ρ t₀ x * G t₀ x ∂μ‖
      ≤ ‖∫ x, ρ t x * G t x ∂μ - ∫ x, ρ t x * G t₀ x ∂μ‖ +
          ‖∫ x, ρ t x * G t₀ x ∂μ - ∫ x, ρ t₀ x * G t₀ x ∂μ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

omit [NormedAddCommGroup E] [BorelSpace E] in
/-- A bound on `|∫ ρ t g|` valid at almost every time of `(a, b)` passes to every time of
`[a, b]` for a family `ρ'` that is weakly continuous in `L²` on `[a, b]` and equal to `ρ` at almost
every time. -/
theorem abs_integral_mul_le_of_ae {ρ ρ' : ℝ → E → ℝ} {a b : ℝ} (hab : a < b)
    (hρ' : ∀ᵐ t ∂volume.restrict (Ioo a b), ρ' t =ᵐ[μ] ρ t)
    (hc : ∀ g : E → ℝ, MemLp g 2 μ → ContinuousOn (fun t ↦ ∫ x, ρ' t x * g x ∂μ) (Icc a b))
    {g : E → ℝ} (hg : MemLp g 2 μ) {C : ℝ}
    (hC : ∀ᵐ t ∂volume.restrict (Ioo a b), |∫ x, ρ t x * g x ∂μ| ≤ C) {t : ℝ}
    (ht : t ∈ Icc a b) : |∫ x, ρ' t x * g x ∂μ| ≤ C :=
  (hc g hg).abs.le_of_ae_restrict_Ioo hab (by
    filter_upwards [hρ', hC] with s hs hsC
    have : ∫ x, ρ' s x * g x ∂μ = ∫ x, ρ s x * g x ∂μ :=
      integral_congr_ae (hs.mono fun x hx ↦ by simp only [hx])
    rwa [this]) t ht

end TauCeti
