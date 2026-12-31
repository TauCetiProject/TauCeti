/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.ConvergenceFromBelow

/-!
# Gaussian area and Colding–Minicozzi entropy

The dimension in the Gaussian normalization is independent of the ambient space.
We use distance so the Euclidean formulas of Colding–Minicozzi (0.5)–(0.6) also
apply to pseudometric spaces. When open sets are measurable, the dimension-zero areas
tend to total mass at large scales, even for infinite measures, and in every dimension the
Gaussian area bounds the masses of the balls about its centre.

## References

* T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*,
  Annals of Mathematics, equations (0.5)–(0.6).
-/

public noncomputable section

open Filter MeasureTheory Real
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Gaussian area in dimension `k`, centred at `y` with time parameter `t`.
Only positive times are used for entropy. -/
def gaussianArea (μ : Measure X) (k : ℕ) (y : X) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2)) *
    ∫⁻ x, ENNReal.ofReal (exp (-(dist x y ^ 2) / (4 * t))) ∂μ

/-- Colding–Minicozzi entropy in dimension `k`, over all centres and positive times. -/
def coldingMinicozziEntropy (μ : Measure X) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (y : X) (t : ℝ) (_ : 0 < t), gaussianArea μ k y t

variable (μ ν : Measure X) (k : ℕ) (y : X) (t : ℝ)

/-- Integral formula for Gaussian area. -/
theorem gaussianArea_def :
    μ.gaussianArea k y t = ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2)) *
      ∫⁻ x, ENNReal.ofReal (exp (-(dist x y ^ 2) / (4 * t))) ∂μ := (rfl)

/-- Entropy is the supremum over centres and positive times. -/
theorem coldingMinicozziEntropy_def :
    μ.coldingMinicozziEntropy k = ⨆ (z : X) (s : ℝ) (_ : 0 < s), μ.gaussianArea k z s := (rfl)

/-- The zero measure has zero Gaussian area. -/
@[simp]
theorem gaussianArea_zero : (0 : Measure X).gaussianArea k y t = 0 := by
  simp [gaussianArea_def]

/-- The zero measure has zero entropy. -/
@[simp]
theorem coldingMinicozziEntropy_zero : (0 : Measure X).coldingMinicozziEntropy k = 0 := by
  simp [coldingMinicozziEntropy_def]

/-- A uniform bound on positive-time Gaussian areas is equivalent to an entropy bound. -/
theorem coldingMinicozziEntropy_le_iff {C : ℝ≥0∞} :
    μ.coldingMinicozziEntropy k ≤ C ↔ ∀ z s, 0 < s → μ.gaussianArea k z s ≤ C := by
  simp only [coldingMinicozziEntropy_def, iSup_le_iff]

variable {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]

/-- Gaussian area is additive in the measure. -/
@[simp]
theorem gaussianArea_add :
    gaussianArea (μ + ν) k y t = gaussianArea μ k y t + gaussianArea ν k y t := by
  simp only [gaussianArea, lintegral_add_measure, mul_add]

/-- Gaussian area scales with multiplicity. -/
@[simp]
theorem gaussianArea_smul (c : R) :
    gaussianArea (c • μ) k y t = c • gaussianArea μ k y t := by
  rw [gaussianArea_def, gaussianArea_def, lintegral_smul_measure,
    mul_comm, smul_mul_assoc, mul_comm]

/-- Increasing the measure increases every Gaussian area. -/
theorem gaussianArea_mono {μ ν : Measure X} (h : μ ≤ ν) :
    gaussianArea μ k y t ≤ gaussianArea ν k y t :=
  mul_le_mul_right (lintegral_mono' h le_rfl) _

/-- Each positive-time Gaussian area is bounded by entropy. -/
theorem gaussianArea_le_coldingMinicozziEntropy {t : ℝ} (ht : 0 < t) :
    gaussianArea μ k y t ≤ coldingMinicozziEntropy μ k :=
  le_iSup_of_le y <| le_iSup_of_le t <| le_iSup_of_le ht le_rfl

/-- Entropy is monotone in the measure. -/
theorem coldingMinicozziEntropy_mono {μ ν : Measure X} (h : μ ≤ ν) :
    coldingMinicozziEntropy μ k ≤ coldingMinicozziEntropy ν k :=
  iSup_mono fun y => iSup_mono fun t => iSup_mono fun _ => gaussianArea_mono k y t h

/-- Entropy is subadditive in the measure. At each centre and positive time,
the two Gaussian areas are bounded by their respective suprema. -/
theorem coldingMinicozziEntropy_add_le :
    coldingMinicozziEntropy (μ + ν) k ≤
      coldingMinicozziEntropy μ k + coldingMinicozziEntropy ν k := by
  refine (coldingMinicozziEntropy_le_iff _ _).2 fun y t ht => ?_
  rw [gaussianArea_add]
  exact add_le_add (gaussianArea_le_coldingMinicozziEntropy μ k y ht)
    (gaussianArea_le_coldingMinicozziEntropy ν k y ht)

/-- Entropy scales with multiplicity, including infinite multiplicity. -/
@[simp]
theorem coldingMinicozziEntropy_smul (c : R) :
    coldingMinicozziEntropy (c • μ) k = c • coldingMinicozziEntropy μ k := by
  simp only [coldingMinicozziEntropy, gaussianArea_smul, ENNReal.smul_iSup]

/-- The Gaussian area bounds the masses of balls: on the ball of radius `R` about the centre the
weight is at least `exp (-R² / (4t))`. -/
theorem ofReal_mul_measure_closedBall_le_gaussianArea [OpensMeasurableSpace X] (R : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2) * exp (-(R ^ 2) / (4 * t))) *
      μ (Metric.closedBall y R) ≤ μ.gaussianArea k y t := by
  rw [gaussianArea_def, ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul_right ((TauCeti.mul_measure_le_setLIntegral₀
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet fun x hx ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)) _
  gcongr
  exact hx

/-- Dimension-zero Gaussian area is at most total mass at nonnegative times. -/
theorem gaussianArea_zero_dim_le {t : ℝ} (ht : 0 ≤ t) :
    μ.gaussianArea 0 y t ≤ μ Set.univ := by
  simpa [gaussianArea_def] using
    (lintegral_mono (μ := μ) (g := fun _ => 1) fun x =>
      ENNReal.ofReal_exp_neg_sq_div_le_one (dist x y) (mul_nonneg (by norm_num) ht))

/-- At large times the dimension-zero area recovers total mass. -/
theorem tendsto_gaussianArea_zero_dim [OpensMeasurableSpace X] :
    Tendsto (μ.gaussianArea 0 y) atTop (𝓝 (μ Set.univ)) := by
  let f := fun (s : ℝ) (x : X) => ENNReal.ofReal (exp (-(dist x y ^ 2) / (4 * s)))
  have hm (s : ℝ) : Measurable (f s) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous
      (fun x => exp (-(dist x y ^ 2) / (4 * s)))).measurable
  have hf (x : X) : Tendsto (fun s => f s x) atTop (𝓝 1) := by
    have h := (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 by norm_num)).const_div_atTop
      (-(dist x y ^ 2))
    simpa [f] using ENNReal.tendsto_ofReal h.rexp
  have h := TauCeti.tendsto_lintegral_of_eventually_le_of_tendsto
    (μ := μ) (f := f) (g := fun _ => 1) (l := atTop)
    (Eventually.of_forall fun s => (hm s).aemeasurable)
    ((eventually_ge_atTop 0).mono fun _ hs =>
      Eventually.of_forall fun x =>
        ENNReal.ofReal_exp_neg_sq_div_le_one (dist x y) (mul_nonneg (by norm_num) hs))
    (Eventually.of_forall hf)
  have he : μ.gaussianArea 0 y = fun s => ∫⁻ x, f s x ∂μ := by
    funext s
    simp [gaussianArea_def, f]
  rw [he]
  simpa using h

/-- Dimension-zero entropy equals total mass. In particular two unit atoms have entropy two. -/
@[simp]
theorem coldingMinicozziEntropy_zero_dim [OpensMeasurableSpace X] :
    coldingMinicozziEntropy μ 0 = μ Set.univ := by
  refine le_antisymm ((coldingMinicozziEntropy_le_iff _ _).2 fun z _ ht =>
    gaussianArea_zero_dim_le μ z ht.le) ?_
  cases isEmpty_or_nonempty X with
  | inl h =>
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    exact bot_le
  | inr h =>
    obtain ⟨z⟩ := h
    exact le_of_tendsto (tendsto_gaussianArea_zero_dim μ z)
      ((eventually_gt_atTop 0).mono fun _ ht =>
        gaussianArea_le_coldingMinicozziEntropy μ 0 z ht)

end MeasureTheory.Measure
