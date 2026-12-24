/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.HermiteBiehler
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Checks for inner functions of the upper half-plane

* The Hermite–Biehler function `e^{-itz}`, `t > 0`, gives the meromorphic inner function
  `e^{2itz}`.
* The Hermite–Biehler function `z + i` gives the Blaschke factor `(z - i) / (z + i)`.
* `e^{-iz}` is not inner, since it is unbounded on the upper half-plane.
* `e^{-i/z}` is inner but not meromorphic inner: its meromorphic extension in normal form would be
  continuous at `0` with a value of modulus `1`, while `e^{-i/z} → 0` as `z → 0` along the
  imaginary axis.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti.Examples.MeromorphicInner

/-- For `H = e^{-itz}` the quotient `H# / H` is `e^{2itz}`. -/
theorem conj_cexp_div_cexp (t : ℝ) (z : ℂ) :
    conj (cexp (-I * t * conj z)) / cexp (-I * t * z) = cexp (I * (2 * t : ℝ) * z) := by
  rw [← exp_conj, ← exp_sub]
  congr 1
  simp
  ring

/-- For `H = z + i` the quotient `H# / H` is `(z - i) / (z + i)`, a meromorphic inner function. -/
theorem isMeromorphicInner_sub_I_div_add_I : IsMeromorphicInner fun z ↦ (z - I) / (z + I) := by
  simpa using isMeromorphicInner_sub_div_sub_conj (l := I) (by simp)

/-- The function `e^{-iz}` is not inner, since `|e^{-iz}| = e^{Im z}`. -/
theorem not_isUpperHalfPlaneInner_cexp_neg_I_mul :
    ¬ IsUpperHalfPlaneInner fun z ↦ cexp (-I * z) := by
  have h := isUpperHalfPlaneInner_cexp_iff (c := -1)
  simp only [ofReal_neg, ofReal_one, mul_neg, mul_one] at h
  rw [h]
  norm_num

/-- `|e^{-i/z}| = e^{-Im z / |z|²}`. -/
theorem norm_cexp_neg_I_div (z : ℂ) : ‖cexp (-I / z)‖ = Real.exp (-(z.im / normSq z)) := by
  rw [norm_exp, div_re]
  simp [neg_div]

/-- The function `e^{-i/z}` is inner. -/
theorem isUpperHalfPlaneInner_cexp_neg_I_div : IsUpperHalfPlaneInner fun z ↦ cexp (-I / z) := by
  have hd (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (fun z ↦ cexp (-I / z)) z := by
    fun_prop (disch := exact hz)
  refine isUpperHalfPlaneInner_of_ae_continuousWithinAt (S := 1) (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_
  · refine (hd z ?_).differentiableWithinAt
    rintro rfl
    simp at hz
  · rw [norm_cexp_neg_I_div, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (le_of_lt hz) (normSq_nonneg z)
  · filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with x hx
    exact ⟨(hd x (by exact_mod_cast hx)).continuousAt.continuousWithinAt,
      by simp [norm_cexp_neg_I_div]⟩

/-- The function `e^{-i/z}` is not meromorphic inner: it has an essential singularity at `0`. -/
theorem not_isMeromorphicInner_cexp_neg_I_div :
    ¬ IsMeromorphicInner fun z ↦ cexp (-I / z) := by
  intro h
  obtain ⟨Θ, ⟨hΘ, hθΘ⟩, -⟩ := h.existsUnique_meromorphicNFOn
  have hi := (isUpperHalfPlaneInner_congr hθΘ).1 h.isUpperHalfPlaneInner
  -- Along `z = iy`, `y → 0⁺`, the extension tends to `0`, but it is continuous at `0`.
  have hc : Tendsto (fun y : ℝ ↦ ‖Θ (y * I)‖) (𝓝[>] 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun y : ℝ ↦ ‖Θ (y * I)‖) 0 :=
      (ContinuousAt.comp (f := fun y : ℝ ↦ (y : ℂ) * I)
        (by simpa using (hi.analyticAt hΘ (z := 0) (by simp)).continuousAt) (by fun_prop)).norm
    have h1 : ‖Θ 0‖ = 1 := by simpa using hi.norm_ofReal_eq_one hΘ 0
    simpa [h1] using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun y : ℝ ↦ ‖Θ (y * I)‖) (𝓝[>] 0) (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [← hθΘ (x := (y : ℂ) * I) (by simpa using hy), norm_cexp_neg_I_div]
    simp
  exact one_ne_zero (tendsto_nhds_unique hc hz)

end TauCeti.Examples.MeromorphicInner
