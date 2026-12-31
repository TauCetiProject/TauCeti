/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative

/-!
# Square-root interpolation between square-integrable functions

Let `X` and `Y` be square-integrable functions on a finite measure space with values in a real
normed space. The path `√s X + √(1 - s) Y`, `s ∈ [0, 1]`, joins `Y` to `X`; if `X` and `Y` are
independent centred random vectors, then its covariance is the convex combination of theirs, which
is why this path is used to compare their laws (Gaussian interpolation, the smart path method of
Stein's method). For a test function `f` this file proves that `s ↦ ∫ f (√s X + √(1 - s) Y)` is
continuous on `[0, 1]` when `f` has at most quadratic growth, and differentiable on `(0, 1)`, with
the derivative taken under the integral sign, when `f` is `C²` with bounded second derivative.

## Main results

* `ContDiff.integrable_comp_of_memLp_two`: for `f` of class `C²` with bounded second derivative and
  `Z ∈ L²`, `f ∘ Z` is integrable.
* `ContDiff.integrable_fderiv_comp_apply_of_memLp_two`: for such `f` and `Z, V ∈ L²`, the function
  `ω ↦ f' (Z ω) (V ω)` is integrable.
* `TauCeti.hasDerivAt_integral_sqrt_smul_add_sqrt_smul`: the derivative of the interpolated
  integral.
* `TauCeti.continuousOn_integral_sqrt_smul_add_sqrt_smul`: its continuity on `[0, 1]`.
-/

public section

open MeasureTheory Filter Topology

namespace TauCeti

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {X Y : Ω → E}

/-- A quadratic polynomial in the norms of a square-integrable function is integrable. -/
private theorem integrable_quadratic_norm {G : Type*} [NormedAddCommGroup G] {n : Ω → G}
    (hn : MemLp n 2 μ) (a b c : ℝ) :
    Integrable (fun ω ↦ a + b * ‖n ω‖ + c * ‖n ω‖ ^ 2) μ :=
  ((integrable_const a).add ((hn.integrable one_le_two).norm.const_mul b)).add
    ((hn.integrable_norm_pow two_ne_zero).const_mul c)

/-- If `f` is of class `C²` with bounded second derivative and `Z` is square-integrable on a finite
measure space, then `f ∘ Z` is integrable. -/
theorem _root_.ContDiff.integrable_comp_of_memLp_two (hf : ContDiff ℝ 2 f)
    (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) {Z : Ω → E} (hZ : MemLp Z 2 μ) :
    Integrable (fun ω ↦ f (Z ω)) μ := by
  obtain ⟨C, hC⟩ := hf₂
  exact (integrable_quadratic_norm hZ ‖f 0‖ ‖fderiv ℝ f 0‖ C).mono'
    (hf.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ hf.norm_le_of_norm_iteratedFDeriv_two_le hC (Z ω))

/-- If `f` is of class `C²` with bounded second derivative and `Z`, `V` are square-integrable on a
finite measure space, then `ω ↦ f' (Z ω) (V ω)` is integrable. -/
theorem _root_.ContDiff.integrable_fderiv_comp_apply_of_memLp_two (hf : ContDiff ℝ 2 f)
    (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) {Z V : Ω → E} (hZ : MemLp Z 2 μ)
    (hV : MemLp V 2 μ) : Integrable (fun ω ↦ fderiv ℝ f (Z ω) (V ω)) μ := by
  obtain ⟨C, hC⟩ := hf₂
  have hcont : Continuous fun p : E × E ↦ fderiv ℝ f p.1 p.2 :=
    ((hf.continuous_fderiv two_ne_zero).comp continuous_fst).clm_apply continuous_snd
  refine (((hV.integrable one_le_two).norm.const_mul ‖fderiv ℝ f 0‖).add
    ((hZ.norm.integrable_mul hV.norm).const_mul C)).mono'
    (hcont.comp_aestronglyMeasurable (hZ.aestronglyMeasurable.prodMk hV.aestronglyMeasurable))
    (ae_of_all _ fun ω ↦ ?_)
  calc ‖fderiv ℝ f (Z ω) (V ω)‖ ≤ ‖fderiv ℝ f (Z ω)‖ * ‖V ω‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ f 0‖ + C * ‖Z ω‖) * ‖V ω‖ := by
        gcongr
        exact hf.norm_fderiv_le_of_norm_iteratedFDeriv_two_le hC _
    _ = _ := by simp only [Pi.add_apply, Pi.mul_apply]; ring

/-- A linear combination of `x` and `y` with coefficients of absolute value at most `K` has norm at
most `K (‖x‖ + ‖y‖)`. -/
private theorem norm_smul_add_smul_le {a b K : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ K) (x y : E) :
    ‖a • x + b • y‖ ≤ K * (‖x‖ + ‖y‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  gcongr

/-- For `s ∈ [0, 1]` the path `√s x + √(1 - s) y` has norm at most `‖x‖ + ‖y‖`. -/
private theorem norm_sqrt_smul_add_sqrt_smul_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x y : E) :
    ‖√s • x + √(1 - s) • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_smul_add_smul_le ?_ ?_ x y).trans_eq (one_mul _) <;>
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one] <;> linarith [hs.1, hs.2]

/-- The coefficients of the derivative of `s ↦ √s • x + √(1 - s) • y` stay bounded on
`[t / 2, (1 + t) / 2]`. -/
private theorem abs_inv_two_mul_sqrt_le {t s : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs : s ∈ Set.Icc (t / 2) ((1 + t) / 2)) :
    |(2 * √s)⁻¹| ≤ (2 * √(t / 2))⁻¹ + (2 * √((1 - t) / 2))⁻¹ ∧
      |-(2 * √(1 - s))⁻¹| ≤ (2 * √(t / 2))⁻¹ + (2 * √((1 - t) / 2))⁻¹ := by
  have hs₁ : (1 - t) / 2 ≤ 1 - s := by linarith [hs.2]
  have := Real.sqrt_pos.2 (show 0 < t / 2 by linarith)
  have := Real.sqrt_pos.2 (show 0 < (1 - t) / 2 by linarith)
  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  constructor
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr
    exact hs.1
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    gcongr

/-- **Differentiation of the square-root interpolation.** If `f` is of class `C²` with bounded
second derivative and `X`, `Y` are square-integrable on a finite measure space, then
`s ↦ ∫ f (√s X + √(1 - s) Y)` has at every `t ∈ (0, 1)` the derivative
`∫ f' (√t X + √(1 - t) Y) ((2 √t)⁻¹ X - (2 √(1 - t))⁻¹ Y)`. -/
theorem hasDerivAt_integral_sqrt_smul_add_sqrt_smul (hf : ContDiff ℝ 2 f)
    (hf₂ : ∃ C, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ ∫ ω, f (√s • X ω + √(1 - s) • Y ω) ∂μ)
      (∫ ω, fderiv ℝ f (√t • X ω + √(1 - t) • Y ω)
        ((2 * √t)⁻¹ • X ω + (-(2 * √(1 - t))⁻¹) • Y ω) ∂μ) t := by
  obtain ⟨C, hC⟩ := hf₂
  obtain ⟨ht₀, ht₁⟩ := ht
  set K := (2 * √(t / 2))⁻¹ + (2 * √((1 - t) / 2))⁻¹
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hcomb (a b : ℝ) : MemLp (fun ω ↦ a • X ω + b • Y ω) 2 μ :=
    (hX.const_smul a).add (hY.const_smul b)
  -- `N` dominates the path and, up to the factor `K`, its derivative.
  let N (ω : Ω) : ℝ := ‖X ω‖ + ‖Y ω‖
  have hN : MemLp N 2 μ := hX.norm.add hY.norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s ω ↦ fderiv ℝ f (√s • X ω + √(1 - s) • Y ω)
      ((2 * √s)⁻¹ • X ω + (-(2 * √(1 - s))⁻¹) • Y ω))
    (bound := fun ω ↦ 0 + (‖fderiv ℝ f 0‖ * K) * ‖N ω‖ + (C * K) * ‖N ω‖ ^ 2)
    (Icc_mem_nhds (by linarith : t / 2 < t) (by linarith : t < (1 + t) / 2))
    (.of_forall fun s ↦ hf.continuous.comp_aestronglyMeasurable (hcomb _ _).aestronglyMeasurable)
    (hf.integrable_comp_of_memLp_two ⟨C, hC⟩ (hcomb _ _))
    (hf.integrable_fderiv_comp_apply_of_memLp_two ⟨C, hC⟩ (hcomb _ _)
      (hcomb _ _)).aestronglyMeasurable
    (ae_of_all _ fun ω s hs ↦ ?_) (integrable_quadratic_norm hN _ _ _)
    (ae_of_all _ fun ω s hs ↦ ?_)).2
  · have hNω : ‖N ω‖ = ‖X ω‖ + ‖Y ω‖ := Real.norm_of_nonneg (by positivity)
    rw [hNω]
    calc _ ≤ (‖fderiv ℝ f 0‖ + C * (‖X ω‖ + ‖Y ω‖)) * (K * (‖X ω‖ + ‖Y ω‖)) := by
          refine ((fderiv ℝ f _).le_opNorm _).trans ?_
          have hK := abs_inv_two_mul_sqrt_le ht₀ ht₁ hs
          gcongr
          · refine (hf.norm_fderiv_le_of_norm_iteratedFDeriv_two_le hC _).trans ?_
            gcongr
            exact norm_sqrt_smul_add_sqrt_smul_le
              ⟨by linarith [hs.1], by linarith [hs.2]⟩ (X ω) (Y ω)
          · exact norm_smul_add_smul_le hK.1 hK.2 _ _
      _ = _ := by ring
  · have hs₀ : 0 < s := by linarith [hs.1]
    have hs₁ : 0 < 1 - s := by linarith [hs.2]
    have hP := (Real.hasDerivAt_sqrt hs₀.ne').smul_const (X ω)
    have hQ := ((Real.hasDerivAt_sqrt hs₁.ne').comp s
      ((hasDerivAt_id s).const_sub 1)).smul_const (Y ω)
    have hpath : HasDerivAt (fun x ↦ √x • X ω + √(1 - x) • Y ω)
        ((2 * √s)⁻¹ • X ω + (-(2 * √(1 - s))⁻¹) • Y ω) s := by
      convert hP.add hQ using 2
      all_goals simp [one_div]
    exact (hf.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt s hpath

/-- **Continuity of the square-root interpolation.** If `f` is continuous of at most quadratic
growth and `X`, `Y` are square-integrable on a finite measure space, then
`s ↦ ∫ f (√s X + √(1 - s) Y)` is continuous on `[0, 1]`. -/
theorem continuousOn_integral_sqrt_smul_add_sqrt_smul (hf : Continuous f) {a b c : ℝ}
    (hfq : ∀ x, ‖f x‖ ≤ a + b * ‖x‖ + c * ‖x‖ ^ 2) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ContinuousOn (fun s ↦ ∫ ω, f (√s • X ω + √(1 - s) • Y ω) ∂μ) (Set.Icc 0 1) := by
  let N (ω : Ω) : ℝ := ‖X ω‖ + ‖Y ω‖
  have hN : MemLp N 2 μ := hX.norm.add hY.norm
  refine continuousOn_of_dominated (bound := fun ω ↦ |a| + |b| * ‖N ω‖ + |c| * ‖N ω‖ ^ 2)
    (fun s _ ↦ hf.comp_aestronglyMeasurable
      ((hX.const_smul _).add (hY.const_smul _)).aestronglyMeasurable)
    (fun s hs ↦ ae_of_all _ fun ω ↦ ?_) (integrable_quadratic_norm hN _ _ _)
    (ae_of_all _ fun ω ↦ by fun_prop)
  have hp : ‖√s • X ω + √(1 - s) • Y ω‖ ≤ ‖N ω‖ :=
    (norm_sqrt_smul_add_sqrt_smul_le hs _ _).trans (Real.le_norm_self _)
  refine (hfq _).trans (add_le_add_three (le_abs_self a) ?_ ?_)
  · exact (mul_le_mul_of_nonneg_right (le_abs_self b) (norm_nonneg _)).trans (by gcongr)
  · exact (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans (by gcongr)

end TauCeti
