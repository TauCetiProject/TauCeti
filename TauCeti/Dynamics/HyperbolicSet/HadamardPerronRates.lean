/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Effective rates for the Hadamard–Perron theorem

A strict initial gap between unstable expansion and the larger of one and the stable rate
persists for all sufficiently small positive graph slopes and sufficiently small remainders.
The explicit estimates also supply cone invariance and graph-transform contraction.
-/

public section

open scoped NNReal

namespace TauCeti.HadamardPerron

/-- The complementary cone increment rate after a derivative perturbation. -/
@[expose]
noncomputable def stableRate (lam : ℝ) (γ δ : ℝ≥0) : ℝ :=
  lam + (1 + (γ : ℝ)⁻¹) * δ

/-- The reduced unstable expansion rate after a perturbation and cone conversion. -/
@[expose]
noncomputable def unstableRate (μ : ℝ) (γ δ : ℝ≥0) : ℝ :=
  (μ - (1 + (γ : ℝ)) * δ) / (1 + (γ : ℝ))

/-- Rate inequalities for one graph slope and derivative perturbation bound. -/
structure RateConditions (μ lam : ℝ) (γ δ : ℝ≥0) : Prop where
  slope_pos : 0 < γ
  slope_le_one : γ ≤ 1
  cone_gap : δ * (1 + γ) ^ 2 ≤ (γ : ℝ) * (μ - lam)
  rate_gap : max 1 (stableRate lam γ δ) < unstableRate μ γ δ

/-- The horizontal increment bound is strictly above one. -/
theorem RateConditions.one_lt_expansion {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) : 1 < μ - (1 + (γ : ℝ)) * δ := by
  have hγ : 0 ≤ (γ : ℝ) := γ.coe_nonneg
  have ht := (lt_div_iff₀ (by positivity : 0 < 1 + (γ : ℝ))).mp
    (show 1 < unstableRate μ γ δ from (le_max_left ..).trans_lt h.rate_gap)
  linarith

/-- Converting the coordinate estimate to a cone estimate can only decrease the rate. -/
theorem RateConditions.unstableRate_le_expansion {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) : unstableRate μ γ δ ≤ μ - (1 + (γ : ℝ)) * δ :=
  div_le_self (le_trans zero_le_one h.one_lt_expansion.le) (le_add_of_nonneg_right γ.coe_nonneg)

/-- The horizontal increment dominates the weighted vertical distortion. -/
theorem RateConditions.weighted_gap {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions μ lam γ δ) :
    lam + δ * (1 + γ) < μ - (1 + (γ : ℝ)) * δ := by
  have hγ₀ : (0 : ℝ) < γ := by exact_mod_cast h.slope_pos
  have hγ₁ : (γ : ℝ) ≤ 1 := by exact_mod_cast h.slope_le_one
  have hinv : 1 ≤ (γ : ℝ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hγ₀).2
    simpa only [one_mul] using hγ₁
  have hs : lam + δ * (1 + (γ : ℝ)) ≤ stableRate lam γ δ := by
    change lam + δ * (1 + (γ : ℝ)) ≤ lam + (1 + (γ : ℝ)⁻¹) * δ
    rw [mul_comm (δ : ℝ)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (add_le_add_right (hγ₁.trans hinv) 1) δ.coe_nonneg) lam
  exact hs.trans_lt (((le_max_right ..).trans_lt h.rate_gap).trans_le h.unstableRate_le_expansion)

/-- For any rate gap at zero perturbation, choose the perturbation threshold for one positive
slope at most one. -/
theorem exists_remainder_threshold {μ lam : ℝ} {γ : ℝ≥0}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hbase : (1 + (γ : ℝ)) * max 1 lam < μ) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀, RateConditions μ lam γ δ := by
  let M := max (1 : ℝ) lam
  let g : ℝ := γ
  let a := (1 + g) * (2 + g⁻¹)
  let c := (1 + g)^2
  let d := μ - (1 + g) * M
  have hg : 0 < g := by exact_mod_cast hγ
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := sub_pos.mpr hbase
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left ..)
  have hM' : M ≤ (1 + g) * M := by
    nlinarith [mul_nonneg hg.le hM]
  have hμlam : 0 < μ - lam := sub_pos.mpr
    (((le_max_right (1 : ℝ) lam).trans hM').trans_lt hbase)
  have hb : 0 < min (d/a) (g*(μ-lam)/c) :=
    lt_min (div_pos hd ha) (div_pos (mul_pos hg hμlam) hc)
  refine ⟨⟨_, hb.le⟩, by exact_mod_cast hb, ?_⟩
  intro δ hδ
  have hδ' : (δ : ℝ) < min (d/a) (g*(μ-lam)/c) := hδ
  have hδa : (δ : ℝ) * a < d := (lt_div_iff₀ ha).1 (lt_min_iff.mp hδ').1
  have hδc : (δ : ℝ) * c < g * (μ - lam) := (lt_div_iff₀ hc).1 (lt_min_iff.mp hδ').2
  refine ⟨hγ, hγ₁, hδc.le, ?_⟩
  change max 1 (lam + (1 + g⁻¹) * δ) < (μ - (1 + g) * δ) / (1 + g)
  apply (lt_div_iff₀ (by positivity : 0 < 1 + g)).2
  have hmax : max 1 (lam + (1 + g⁻¹) * δ) ≤ M + (1 + g⁻¹) * δ := by
    apply max_le
    · exact (le_max_left ..).trans (le_add_of_nonneg_right (by positivity))
    · exact add_le_add_left (le_max_right ..) _
  calc
    _ ≤ (M + (1 + g⁻¹) * δ) * (1 + g) :=
      mul_le_mul_of_nonneg_right hmax (by positivity)
    _ < _ := by dsimp [a, d] at hδa; nlinarith

/-- One slope threshold works uniformly, with a positive remainder threshold for each smaller
positive slope. -/
theorem exists_slope_threshold {μ lam : ℝ} (hμ : max 1 lam < μ) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ < γ₀ →
      ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀, RateConditions μ lam γ δ := by
  let M := max (1 : ℝ) lam
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  have hpos : 0 < min 1 ((μ-M)/M) := lt_min one_pos (div_pos (sub_pos.mpr hμ) hM)
  refine ⟨⟨_, hpos.le⟩, by exact_mod_cast hpos, ?_⟩
  intro γ hγ hγ₀
  have he : (γ : ℝ) < min 1 ((μ-M)/M) := hγ₀
  obtain ⟨hγ₁, hγμ⟩ := lt_min_iff.mp he
  have hm : (γ : ℝ) * M < μ - M := (lt_div_iff₀ hM).1 hγμ
  exact exists_remainder_threshold hγ (by exact_mod_cast hγ₁.le) (by linarith)

end TauCeti.HadamardPerron
