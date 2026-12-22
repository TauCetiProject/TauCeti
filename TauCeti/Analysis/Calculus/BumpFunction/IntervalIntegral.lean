/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Basic

/-!
# Testing a function against bumps on an interval

The local fundamental lemma of the calculus of variations tests a function `g : ℝ → ℝ`
with smooth bumps supported near `t₀`. For distinct endpoints `a ≠ b` and `t₀ ∈ uIcc a b`,
continuity of the localized products on `uIcc a b` and vanishing of their integrals
for bumps supported in `uIoo a b` give `g t₀ = 0`
(`TauCeti.eq_zero_of_intervalIntegral_contDiffBump_mul_eq_zero`).
For ordered endpoints `a < b`, nonpositive integrals give `g t₀ ≤ 0`
(`TauCeti.nonpos_of_intervalIntegral_contDiffBump_mul_nonpos`).

Only the bumps near `t₀` are tested, and `g` is only assumed continuous near `t₀` through these
products, so the lemma applies to a function `g` that is only meaningful near `t₀`, such as the
pairing of a curve's velocity with a vector field in one chart. This is the final step of the
first variation arguments showing that the critical points of action functionals solve their
Euler–Lagrange equations.

-/

public section

open Set Metric Filter

namespace TauCeti

/-- If localized bump products are continuous and their integrals against bumps supported
in the interval interior are nonpositive, then the point value is nonpositive. -/
theorem nonpos_of_intervalIntegral_contDiffBump_mul_nonpos {g : ℝ → ℝ} {a b t₀ δ : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ Icc a b) (hδ : 0 < δ)
    (hcont : ∀ {c : ℝ} (φ : ContDiffBump c), tsupport φ ⊆ ball t₀ δ →
      ContinuousOn (fun t ↦ φ t * g t) (Icc a b))
    (hint : ∀ {c : ℝ} (φ : ContDiffBump c), tsupport φ ⊆ ball t₀ δ ∩ Ioo a b →
      ∫ t in a..b, φ t * g t ≤ 0) :
    g t₀ ≤ 0 := by
  by_contra! hg₀
  obtain ⟨ψ, hψ⟩ := exists_contDiffBump_tsupport_subset_ball t₀ hδ
  have hgcont := ψ.continuousWithinAt_of_mul (hcont ψ hψ t₀ ht₀)
  obtain ⟨ε, hε, hεg⟩ := Metric.mem_nhdsWithin_iff.mp (hgcont.eventually (lt_mem_nhds hg₀))
  -- an interior time `t₁` near `t₀`, and a ball around it inside `(a, b)` where `g > 0`
  obtain ⟨t₁, ht₁, ht₁₀⟩ : ∃ t₁ ∈ Ioo a b, dist t₀ t₁ < min δ ε :=
    Metric.mem_closure_iff.mp (by rwa [closure_Ioo hab.ne]) _ (lt_min hδ hε)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter isOpen_ball) t₁
    ⟨ht₁, by rwa [mem_ball, dist_comm]⟩
  obtain ⟨φ, hφ⟩ := exists_contDiffBump_tsupport_subset_ball t₁ hr
  have hφJ : tsupport φ ⊆ ball t₀ δ ∩ Ioo a b := fun t ht ↦
    ⟨ball_subset_ball (min_le_left _ _) (hrsub (hφ ht)).2, (hrsub (hφ ht)).1⟩
  have hg : ∀ t ∈ ball t₁ r, 0 < g t := fun t ht ↦
    hεg ⟨ball_subset_ball (min_le_right _ _) (hrsub ht).2, Ioo_subset_Icc_self (hrsub ht).1⟩
  -- `φ g` is nonnegative, as `g > 0` on the support of `φ`, and `φ g = g > 0` at `t₁`
  refine (intervalIntegral.integral_pos hab (hcont φ fun t ht ↦ (hφJ ht).1)
    (fun t _ ↦ ?_) ⟨t₁, Ioo_subset_Icc_self ht₁, ?_⟩).not_ge (hint φ hφJ)
  · by_cases hφt : φ t = 0
    · rw [hφt, zero_mul]
    · exact mul_nonneg φ.nonneg (hg t (hφ (subset_tsupport _ hφt))).le
  · rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), one_mul]
    exact hg t₁ (mem_ball_self hr)

/-- For distinct endpoints, continuity of localized bump products and vanishing of their
oriented integrals for bumps supported in the interval interior force the point value to
vanish. -/
theorem eq_zero_of_intervalIntegral_contDiffBump_mul_eq_zero {g : ℝ → ℝ} {a b t₀ δ : ℝ}
    (hab : a ≠ b) (ht₀ : t₀ ∈ uIcc a b) (hδ : 0 < δ)
    (hcont : ∀ {c : ℝ} (φ : ContDiffBump c), tsupport φ ⊆ ball t₀ δ →
      ContinuousOn (fun t ↦ φ t * g t) (uIcc a b))
    (hint : ∀ {c : ℝ} (φ : ContDiffBump c), tsupport φ ⊆ ball t₀ δ ∩ uIoo a b →
      ∫ t in a..b, φ t * g t = 0) :
    g t₀ = 0 := by
  have hlt : min a b < max a b := min_lt_max.mpr hab
  have hordered {c : ℝ} (φ : ContDiffBump c)
      (hφ : tsupport φ ⊆ ball t₀ δ ∩ uIoo a b) :
      ∫ t in min a b..max a b, φ t * g t = 0 := by
    apply norm_eq_zero.mp
    rw [intervalIntegral.norm_integral_min_max, hint φ hφ, norm_zero]
  refine le_antisymm (nonpos_of_intervalIntegral_contDiffBump_mul_nonpos hlt ht₀ hδ
    hcont (fun φ hφ ↦ (hordered φ hφ).le)) ?_
  have := nonpos_of_intervalIntegral_contDiffBump_mul_nonpos (g := -g) hlt ht₀ hδ
    (fun φ hφ ↦ by simp only [Pi.neg_apply, mul_neg]; exact (hcont φ hφ).neg)
    (fun φ hφ ↦ by simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg,
      hordered φ hφ, neg_zero, le_rfl])
  simpa only [Pi.neg_apply, neg_nonpos] using this

end TauCeti
