/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The characteristic function of a measure with a density

On a finite-dimensional real inner product space `V`, the characteristic function of the measure
`volume.withDensity g` is the Fourier integral of the density, read at a rescaled frequency:

`charFun (volume.withDensity g) t = 𝓕 (fun x ↦ (g x).toReal) (-(2π)⁻¹ • t)`

(`MeasureTheory.charFun_withDensity_eq_fourier`), since Mathlib's characteristic function uses the
phase `exp (i ⟪x, t⟫)` and its Fourier integral the phase `exp (-2πi ⟪x, ξ⟫)`.

Plancherel's theorem on `L¹ ∩ L²` (`MeasureTheory.Integrable.memLp_fourier_two`) then shows that
a finite measure with a square-integrable density has a square-integrable characteristic function,
and in particular so does a finite measure with a bounded density. On the line this is the
converse half of the smoothing condition of the local limit theorem for densities: a sum of
independent identically distributed summands with a bounded density has a characteristic
function `φⁿ` whose square `|φ|²ⁿ` is integrable.

## Main results

* `MeasureTheory.AEMeasurable.charFun_withDensity_ofReal`: the characteristic function for an
  almost everywhere nonnegative measurable real density against an arbitrary measure.
* `MeasureTheory.charFun_withDensity_one_add_cos`: the characteristic function of a finite measure
  weighted by `1 + cos ⟪x, q₀⟫`.
* `MeasureTheory.charFun_withDensity_eq_fourier`: the characteristic function of a measure with a
  density is the Fourier integral of the density at `-(2π)⁻¹ • t`.
* `MeasureTheory.memLp_charFun_withDensity_two`: a finite measure with a square-integrable density
  has a square-integrable characteristic function.
* `MeasureTheory.memLp_charFun_withDensity_two_of_ae_le`: the same for a bounded density.
* `MeasureTheory.integrable_norm_charFun_withDensity_ofReal_sq`: for a real density bounded above,
  the square of the modulus of the characteristic function is integrable, which is the smoothing
  condition with exponent `2`.

The real-density identity is adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/RandomFields/Spectral.lean`.

## References

* Sergey G. Bobkov and Arnaud Marsiglietti, *Asymptotic behavior of Rényi entropy in the central
  limit theorem*, arXiv:1802.10212, §2, the paragraph after (2.1).
-/

public section

open Complex
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E] [Inner ℝ E]

/-- The characteristic function of `F` with an almost everywhere nonnegative measurable real
density `k` is the Fourier integral of `k` against `F`. -/
theorem AEMeasurable.charFun_withDensity_ofReal {F : Measure E} {k : E → ℝ}
    (hk : AEMeasurable k F) (hk0 : ∀ᵐ ω ∂F, 0 ≤ k ω) (t : E) :
    charFun (F.withDensity fun ω ↦ ENNReal.ofReal (k ω)) t =
      ∫ ω, (k ω : ℂ) * exp ((⟪ω, t⟫ : ℂ) * I) ∂F := by
  rw [charFun_apply, TauCeti.MeasureTheory.integral_withDensity_ofReal hk hk0]
  simp_rw [Complex.real_smul]

/-- A finite measure `P` weighted by `1 + cos ⟪x, q₀⟫` has the characteristic function
`φ(t) + (φ(t + q₀) + φ(t - q₀)) / 2`. -/
theorem charFun_withDensity_one_add_cos {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (P : Measure E)
    [IsFiniteMeasure P] (q₀ t : E) :
    charFun (P.withDensity fun x ↦ ENNReal.ofReal (1 + Real.cos ⟪x, q₀⟫)) t =
      charFun P t + (charFun P (t + q₀) + charFun P (t - q₀)) / 2 := by
  have hi (v : E) := TauCeti.integrable_exp_inner_mul_I (μ := P) v
  have hn (x : E) : 0 ≤ 1 + Real.cos ⟪x, q₀⟫ := by linarith [Real.neg_one_le_cos ⟪x, q₀⟫]
  rw [charFun_apply, TauCeti.MeasureTheory.integral_withDensity_ofReal (μ := P)
    (ρ := fun x ↦ 1 + Real.cos ⟪x, q₀⟫) (by fun_prop) (.of_forall hn), charFun_apply,
    charFun_apply, charFun_apply,
    ← integral_add (hi _) (hi _), ← integral_div,
    ← integral_add (hi _) (by exact ((hi _).add (hi _)).div_const 2)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [real_smul, ofReal_add, ofReal_one, ofReal_cos,
    Complex.cos, inner_add_right, inner_sub_right, ofReal_sub, add_mul, sub_mul, Complex.exp_add,
    Complex.exp_sub, neg_mul, Complex.exp_neg]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {g : V → ℝ≥0∞}

/-- The characteristic function of `volume.withDensity g`, for an almost everywhere finite density
`g`, is the Fourier integral of the density at `-(2π)⁻¹ • t`. -/
theorem charFun_withDensity_eq_fourier (hg : AEMeasurable g) (hg_lt : ∀ᵐ x, g x < ∞) (t : V) :
    charFun (volume.withDensity g) t = 𝓕 (fun x ↦ ((g x).toReal : ℂ)) (-(2 * π)⁻¹ • t) := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀ hg hg_lt, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h : -2 * π * inner ℝ x (-(2 * π)⁻¹ • t) = inner ℝ x t := by
    rw [inner_smul_right]
    field_simp
  simp only
  rw [h, smul_eq_mul, Complex.real_smul, mul_comm]

/-- **Plancherel for characteristic functions.** A measure `volume.withDensity g` whose density
`g` is square integrable has a square-integrable characteristic function. (If the measure is not
finite, its characteristic function is zero.) -/
theorem memLp_charFun_withDensity_two (hg : AEMeasurable g)
    (hg₂ : MemLp (fun x ↦ (g x).toReal) 2) :
    MemLp (charFun (volume.withDensity g)) 2 := by
  by_cases hfin : IsFiniteMeasure (volume.withDensity g)
  swap
  · rw [TauCeti.charFun_of_not_isFiniteMeasure hfin]
    exact MemLp.zero
  have hlt : ∫⁻ x, g x ≠ ∞ := isFiniteMeasure_withDensity_iff.mp hfin
  have hint : Integrable (fun x ↦ ((g x).toReal : ℂ)) :=
    (integrable_toReal_of_lintegral_ne_top hg hlt).ofReal
  have hF := hint.memLp_fourier_two hg₂.ofReal
  have hc : (-(2 * π) : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have heq : charFun (volume.withDensity g) =
      fun t ↦ 𝓕 (fun x ↦ ((g x).toReal : ℂ)) ((-(2 * π))⁻¹ • t) := by
    ext t
    rw [charFun_withDensity_eq_fourier hg (ae_lt_top' hg hlt), inv_neg]
  rw [heq, memLp_iff_eLpNorm_of_ne_zero two_ne_zero, Measure.eLpNorm_comp_inv_smul volume _ hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top

/-- A measure `volume.withDensity g` with an almost everywhere bounded density has a
square-integrable characteristic function. (If the measure is not finite, its characteristic
function is zero.) -/
theorem memLp_charFun_withDensity_two_of_ae_le (hg : AEMeasurable g) {C : ℝ≥0}
    (hgC : ∀ᵐ x, g x ≤ C) : MemLp (charFun (volume.withDensity g)) 2 := by
  by_cases hfin : IsFiniteMeasure (volume.withDensity g)
  swap
  · rw [TauCeti.charFun_of_not_isFiniteMeasure hfin]
    exact MemLp.zero
  refine memLp_charFun_withDensity_two hg ?_
  have hint := integrable_toReal_of_lintegral_ne_top hg (isFiniteMeasure_withDensity_iff.mp hfin)
  refine (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).2 <|
    (hint.const_mul C).mono' (hint.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hgC] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_coe_of_le_coe hx) ENNReal.toReal_nonneg

/-- A measure with an almost everywhere bounded real density satisfies the smoothing condition with
exponent `2`: the square of the modulus of its characteristic function is integrable. -/
theorem integrable_norm_charFun_withDensity_ofReal_sq {f : V → ℝ} (hf : AEMeasurable f) {C : ℝ}
    (hC : ∀ᵐ x, f x ≤ C) :
    Integrable fun t ↦ ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) t‖ ^ 2 := by
  have h := memLp_charFun_withDensity_two_of_ae_le hf.ennreal_ofReal (C := C.toNNReal)
    (hC.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

end MeasureTheory
