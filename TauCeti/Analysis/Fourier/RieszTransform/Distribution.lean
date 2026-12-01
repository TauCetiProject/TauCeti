/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Compositions of two Riesz transforms, in distributions

For `g ∈ L²(E, F)`, the composition of two Riesz transforms solves `Δ (R_v R_w g) = -∂_v ∂_w g` in
distributions, with no regularity of `g`
(`TauCeti.integral_laplacian_smul_rieszTransform_rieszTransform`). Each Riesz transform commutes
with complex conjugation (`TauCeti.star_rieszTransform_apply`), so `R_v R_w` maps real functions to
real functions (`TauCeti.ofRealCLM_compLp_reCLM_compLp_rieszTransform_rieszTransform`).

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §1.
-/

public section

open InnerProductSpace Laplacian LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions ENNReal SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **`Δ (R_v R_w g) = -∂_v ∂_w g` in distributions**, for every `g ∈ L²(E, F)`. -/
theorem integral_laplacian_smul_rieszTransform_rieszTransform (v w : E)
    (g : Lp F 2 (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • rieszTransform F v (rieszTransform F w g) x =
      -∫ x, (∂_{v} (∂_{w} φ)) x • g x := by
  -- The pairing of a Schwartz function `χ • c` with `f ∈ L²` is that of `c` with `∫ χ • f`.
  have hpair (χ : 𝓓((⊤ : Opens E), ℝ)) (c : F) (u : 𝓢(E, F)) (hu : ∀ x, u x = χ x • c)
      (f : Lp F 2 (volume : Measure E)) : inner ℂ (u.toLp 2) f = inner ℂ c (∫ x, χ x • f x) := by
    rw [← integral_inner (χ.integrable_smul_of_memLp (Lp.memLp f)) c, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [u.coeFn_toLp 2 volume] with x hx
    rw [hx, hu, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  refine ext_inner_left ℂ fun c ↦ ?_
  let L := ContinuousLinearMap.toSpanSingleton ℝ c
  let u : 𝓢(E, F) := TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM L φ)
  have hΔ := hpair (laplacianCLM ℝ E _ φ) c (Δ u) fun x ↦ by
    rw [SchwartzMap.laplacian_apply, TestFunction.laplacianCLM_apply,
      TestFunction.coe_toSchwartzMapCLM, TestFunction.postcompCLM_apply,
      (φ.contDiff.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left]
    simp [L]
  have hD := hpair (∂_{v} (∂_{w} φ)) c (∂_{w} (∂_{v} u)) fun x ↦ by
    simp only [u, ← TestFunction.toSchwartzMapCLM_lineDerivOp, TestFunction.lineDerivOp_comm φ v w]
    simp only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_postcompCLM]
    simp [L]
  simp only [TestFunction.laplacianCLM_apply] at hΔ
  -- Move both Riesz transforms to `Δ u`.
  rw [← hΔ, inner_neg_right, ← hD, u.toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform,
    inner_neg_left, neg_neg, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_rieszTransform, adjoint_rieszTransform]
  simp

/-- **`R_v R_w` maps real functions to real functions**: for `f ∈ L²(E, ℝ)`, the function
`R_v (R_w f)` equals its real part. -/
theorem ofRealCLM_compLp_reCLM_compLp_rieszTransform_rieszTransform (v w : E)
    (f : Lp ℝ 2 (volume : Measure E)) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp
      (rieszTransform ℂ v (rieszTransform ℂ w (Complex.ofRealCLM.compLp f)))) =
      rieszTransform ℂ v (rieszTransform ℂ w (Complex.ofRealCLM.compLp f)) := by
  set G := rieszTransform ℂ v (rieszTransform ℂ w (Complex.ofRealCLM.compLp f))
  have hG : star G = G := by
    simp only [G, star_rieszTransform_apply,
      Lp.star_eq_self_of_ae_eq_ofReal (Complex.ofRealCLM.coeFn_compLp f)]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star G, Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp G),
    Complex.reCLM.coeFn_compLp G] with x h₁ h₂ h₃
  rw [hG] at h₁
  rw [h₂, h₃]
  exact Complex.conj_eq_iff_re.1 h₁.symm

end TauCeti
