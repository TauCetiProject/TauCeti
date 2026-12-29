/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Gaussian area and Colding–Minicozzi entropy

The dimension in the Gaussian normalization is independent of the ambient space.
We use distance so the Euclidean formulas of Colding–Minicozzi (0.5)–(0.6) also
apply to pseudometric spaces. In dimension zero the Gaussian areas tend to the
total mass at large scales, even for infinite measures.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Real
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Gaussian area in dimension `k`, centred at `y` with time parameter `t`.
Only positive times are used for entropy. -/
def gaussianArea (k : ℕ) (μ : Measure X) (y : X) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2)) *
    ∫⁻ x, ENNReal.ofReal (exp (-(dist x y ^ 2) / (4 * t))) ∂μ

/-- Colding–Minicozzi entropy in dimension `k`, over all centres and positive times. -/
def entropy (k : ℕ) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (y : X) (t : ℝ) (_ : 0 < t), gaussianArea k μ y t

variable (k : ℕ) (μ ν : Measure X) (y : X) (t : ℝ)

/-- Gaussian area is additive in the measure. -/
theorem gaussianArea_add :
    gaussianArea k (μ + ν) y t = gaussianArea k μ y t + gaussianArea k ν y t := by
  simp only [gaussianArea, lintegral_add_measure, mul_add]

/-- Gaussian area scales with multiplicity. -/
theorem gaussianArea_smul (c : ℝ≥0∞) :
    gaussianArea k (c • μ) y t = c * gaussianArea k μ y t := by
  simp only [gaussianArea, lintegral_smul_measure, smul_eq_mul, mul_left_comm c]

/-- Increasing the measure increases every Gaussian area. -/
theorem gaussianArea_mono {μ ν : Measure X} (h : μ ≤ ν) :
    gaussianArea k μ y t ≤ gaussianArea k ν y t :=
  mul_le_mul_right (lintegral_mono' h le_rfl) _

/-- Each positive-time Gaussian area is bounded by entropy. -/
theorem gaussianArea_le_entropy {t : ℝ} (ht : 0 < t) :
    gaussianArea k μ y t ≤ entropy k μ :=
  le_iSup_of_le y <| le_iSup_of_le t <| le_iSup_of_le ht le_rfl

/-- Entropy is monotone in the measure. -/
theorem entropy_mono {μ ν : Measure X} (h : μ ≤ ν) : entropy k μ ≤ entropy k ν :=
  iSup_mono fun y => iSup_mono fun t => iSup_mono fun _ => gaussianArea_mono k y t h

/-- Entropy is subadditive since the maximizing centres and times may differ. -/
theorem entropy_add_le : entropy k (μ + ν) ≤ entropy k μ + entropy k ν := by
  refine iSup_le fun y => iSup_le fun t => iSup_le fun ht => ?_
  rw [gaussianArea_add]
  exact add_le_add (gaussianArea_le_entropy k μ y ht) (gaussianArea_le_entropy k ν y ht)

/-- Entropy scales with multiplicity, including infinite multiplicity. -/
theorem entropy_smul (c : ℝ≥0∞) : entropy k (c • μ) = c * entropy k μ := by
  simp only [entropy, gaussianArea_smul, ENNReal.mul_iSup]

/-- In dimension zero each Gaussian factor is at most one at nonnegative times. -/
theorem gaussianArea_zero_le {t : ℝ} (ht : 0 ≤ t) :
    gaussianArea 0 μ y t ≤ μ Set.univ := by
  simp only [gaussianArea, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]
  refine (lintegral_mono (g := fun _ => 1) fun x => ?_).trans (by simp)
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- At large times the dimension-zero area recovers total mass, by Fatou's lemma. -/
theorem tendsto_gaussianArea_zero [OpensMeasurableSpace X] :
    Tendsto (gaussianArea 0 μ y) atTop (𝓝 (μ Set.univ)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_of_le (by isBoundedDefault) ?_)
  · let f := fun (s : ℝ) (x : X) => ENNReal.ofReal (exp (-(dist x y ^ 2) / (4 * s)))
    have hf (x : X) : liminf (fun s => f s x) atTop = 1 := by
      have h := (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 by norm_num)).const_div_atTop
        (-(dist x y ^ 2))
      simpa [f] using (ENNReal.tendsto_ofReal h.rexp).liminf_eq
    have hm (s : ℝ) : Measurable (f s) := by
      unfold f
      exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous
        (fun x => exp (-(dist x y ^ 2) / (4 * s)))).measurable
    have hfat := lintegral_liminf_le (μ := μ) (u := atTop) hm
    simp_rw [hf] at hfat
    change μ Set.univ ≤ liminf (fun s => gaussianArea 0 μ y s) atTop
    simpa [gaussianArea, f] using hfat
  · exact (eventually_ge_atTop 0).mono fun _ ht => gaussianArea_zero_le μ y ht

/-- Dimension-zero entropy equals total mass. In particular two unit atoms have entropy two. -/
theorem entropy_zero_dim [OpensMeasurableSpace X] : entropy 0 μ = μ Set.univ := by
  refine le_antisymm (iSup_le fun z => iSup_le fun _ => iSup_le fun ht =>
    gaussianArea_zero_le μ z ht.le) ?_
  cases isEmpty_or_nonempty X with
  | inl h =>
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    exact bot_le
  | inr h =>
    obtain ⟨z⟩ := h
    exact le_of_tendsto (tendsto_gaussianArea_zero μ z)
      ((eventually_gt_atTop 0).mono fun _ ht => gaussianArea_le_entropy 0 μ z ht)

end TauCeti
