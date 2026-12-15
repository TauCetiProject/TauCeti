/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Normed.Algebra.Exponential.Spectrum

/-!
# The half-line integral solution of the Sylvester equation

Let `A` and `B` be bounded operators on complex Banach spaces `E` and `F`, and suppose that a
vertical line `re z = c` separates their spectra: every spectral value of `A` has real part
greater than `c` and every spectral value of `B` has real part less than `c`. Then the operator
function `t ↦ exp (-t A) C exp (t B)` is integrable on `(0, ∞)`, and its integral over
`(0, ∞)` solves the Sylvester equation `A X - X B = C`.

The proof differentiates `E t = exp (-t A) C exp (t B)`, whose derivative is
`-(A E t - E t B)`, and applies the fundamental theorem of calculus on `(0, ∞)`; the Sylvester
operator commutes with the integral. Integrability follows from exponential bounds on both
factors, which come from `TauCeti.exists_norm_exp_smul_le_of_re_lt`.

## Main results

* `ContinuousLinearMap.sylvester_integral`: `t ↦ exp (-t A) C exp (t B)` is integrable on
  `(0, ∞)`, and its integral `X` satisfies `A X - X B = C`.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer, 2015: Lemma 15.1,
  (15.3), and Remark 15.2, p. 370, for `A X + X B = C` (here with `B` replaced by `-B`).

The route of the proof is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`
(`integrableOn_exp_mul_exp_and_tendsto_zero`, `sylvester_integral_spec`).
-/

public section

open MeasureTheory NormedSpace Set

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The derivative of `z ↦ exp (-z A) C exp (z B)` along the real line is
`-(A.sylvester B)` of its value. -/
private theorem hasDerivAt_exp_comp_comp_exp (A : E →L[ℂ] E) (B : F →L[ℂ] F) (C : F →L[ℂ] E)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (-(s : ℂ) • A) ∘L C ∘L exp ((s : ℂ) • B))
      (-A.sylvester B (exp (-(t : ℂ) • A) ∘L C ∘L exp ((t : ℂ) • B))) t := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  -- The complex derivative, by the product rule for composition.
  have hP : HasDerivAt (fun z : ℂ ↦ exp (-z • A)) (-A * exp (-(t : ℂ) • A)) (t : ℂ) := by
    simpa only [smul_neg, neg_smul] using hasDerivAt_exp_smul_const' (-A) (t : ℂ)
  have hQ := hasDerivAt_exp_smul_const B (t : ℂ)
  have h := hP.clm_comp ((hasDerivAt_const (t : ℂ) C).clm_comp hQ)
  -- Restrict to the real line.
  have h' := h.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h'
  refine h'.congr_deriv ?_
  simp only [mul_def, neg_comp, zero_comp, zero_add, comp_assoc, sylvester_apply, neg_sub]
  abel

/-- **The half-line solution of the Sylvester equation.** Let `A` and `B` be operators on complex
Banach spaces whose spectra are separated by the vertical line `re z = c`: `c < re μ` on the
spectrum of `A` and `re ν < c` on that of `B`. Then `t ↦ exp (-t A) C exp (t B)` is integrable on
`(0, ∞)`, and its integral `X` solves the Sylvester equation `A X - X B = C`. -/
theorem sylvester_integral (A : E →L[ℂ] E) (B : F →L[ℂ] F) (C : F →L[ℂ] E) {c : ℝ}
    (hA : ∀ μ ∈ spectrum ℂ A, c < μ.re) (hB : ∀ ν ∈ spectrum ℂ B, ν.re < c) :
    IntegrableOn (fun t : ℝ ↦ exp (-(t : ℂ) • A) ∘L C ∘L exp ((t : ℂ) • B)) (Ioi 0) ∧
      A.sylvester B (∫ t in Ioi (0 : ℝ), exp (-(t : ℂ) • A) ∘L C ∘L exp ((t : ℂ) • B)) = C := by
  set f : ℝ → F →L[ℂ] E := fun t ↦ exp (-(t : ℂ) • A) ∘L C ∘L exp ((t : ℂ) • B)
  have hderiv (t : ℝ) := hasDerivAt_exp_comp_comp_exp A B C t
  -- Exponential bounds for both factors, from the spectral half-planes.
  obtain ⟨K, α, -, hα, hKA⟩ := TauCeti.exists_norm_exp_smul_le_of_re_lt (-A) (c := -c)
    fun μ hμ ↦ by
      rw [← spectrum.neg_eq, Set.mem_neg] at hμ
      linarith [hA _ hμ, Complex.neg_re μ]
  obtain ⟨L, β, -, hβ, hLB⟩ := TauCeti.exists_norm_exp_smul_le_of_re_lt B hB
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖f t‖ ≤ K * ‖C‖ * L * Real.exp (-(α + β) * t) := by
    have hKA' := hKA t ht
    rw [smul_neg, ← neg_smul] at hKA'
    calc ‖f t‖ ≤ ‖exp (-(t : ℂ) • A)‖ * (‖C‖ * ‖exp ((t : ℂ) • B)‖) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ K * Real.exp ((-c - α) * t) * (‖C‖ * (L * Real.exp ((c - β) * t))) := by
          gcongr
          · exact (norm_nonneg _).trans hKA'
          · exact hLB t ht
      _ = K * ‖C‖ * L * Real.exp ((-c - α) * t + (c - β) * t) := by rw [Real.exp_add]; ring
      _ = K * ‖C‖ * L * Real.exp (-(α + β) * t) := by ring_nf
  have hint : IntegrableOn f (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 (add_pos hα hβ)).const_mul _).mono'
      (continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hbound t (le_of_lt ht))
  refine ⟨hint, ?_⟩
  -- The fundamental theorem of calculus on `(0, ∞)`.
  have hsint : IntegrableOn (fun t ↦ -A.sylvester B (f t)) (Ioi 0) :=
    ((A.sylvester B).integrable_comp hint).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hsint
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ ↦ hderiv t) hsint hint)
  rw [integral_neg, zero_sub, neg_inj, (A.sylvester B).integral_comp_comm hint] at hftc
  rw [hftc]
  simp [one_def]

end ContinuousLinearMap
