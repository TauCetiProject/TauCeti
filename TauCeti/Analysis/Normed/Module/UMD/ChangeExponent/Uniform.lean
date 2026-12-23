/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Duality
public import TauCeti.Analysis.Normed.Module.UMD.Predictable.Martingale

/-!
# Uniform comparison of UMD constants at different exponents

For real or complex Banach spaces and `1 < p, q < ∞`, the optimal UMD constants satisfy
`βₚ ≤ 226 p p′ βq`, where `p′ = p / (p - 1)`. The coefficient is independent of the
source exponent `q`. The estimate includes infinite constants and the zero space.
It also controls predictable scalar contractions on general filtrations, including the
initial value, without requiring global integrability of the martingale.

The general transform estimate in `TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic`
gives the comparison directly when `p ≤ q`. In the opposite order, apply that estimate
to the dual space at the conjugate exponents and use equality of the primal and dual
UMD constants. No reflexivity is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 3.5.4 and 4.2.7, and Proposition 4.2.17.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

section OrderedExponents

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [CompleteSpace E]

private theorem beta_le_mul_conjExponent_of_le {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    beta 𝕜 E (.ofReal p) ≤
      ENNReal.ofReal (226 * p * Real.conjExponent p) * beta 𝕜 E (.ofReal q) := by
  refine (beta_le_mul_of_exponent (hp.trans_le hpq).le hp).trans (mul_le_mul' ?_ le_rfl)
  apply ENNReal.ofReal_le_ofReal
  have hdiv : p / q ≤ 1 := (div_le_one (by linarith)).2 hpq
  rw [Real.conjExponent]
  calc
    113 * p * (1 + p / q) * (p / (p - 1)) ≤ 113 * p * 2 * (p / (p - 1)) := by
      gcongr
      linarith
    _ = 226 * p * (p / (p - 1)) := by ring

end OrderedExponents

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- The optimal UMD constant at exponent `p > 1` is at most `226 p p′` times its value
at any exponent `q > 1`. The coefficient is independent of `q`, and both infinite
constants and zero spaces are included. No reflexivity is assumed. -/
theorem beta_le_mul_conjExponent {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    beta 𝕜 E (.ofReal p) ≤
      ENNReal.ofReal (226 * p * Real.conjExponent p) * beta 𝕜 E (.ofReal q) := by
  rcases le_total p q with hpq | hqp
  · exact beta_le_mul_conjExponent_of_le hp hpq
  · have hpc := Real.HolderConjugate.conjExponent hp
    have hqc := Real.HolderConjugate.conjExponent hq
    let := hpc.symm.ennrealOfReal
    let := hqc.symm.ennrealOfReal
    have hconj : Real.conjExponent p ≤ Real.conjExponent q := by
      rw [Real.conjExponent, Real.conjExponent]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith
    have h := beta_le_mul_conjExponent_of_le (𝕜 := 𝕜) (E := StrongDual 𝕜 E)
      hpc.symm.lt hconj
    rw [beta_dual (p := .ofReal p), beta_dual (p := .ofReal q)] at h
    simpa only [hpc.symm.conjExponent_eq, mul_right_comm] using h

/-- An admissible cube bound at any exponent `q > 1` gives a bound at `p > 1`
with loss `226 p p′`, independently of `q`. -/
theorem CubeBound.change_exponent_uniform {p q : ℝ} {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal q) C) (hp : 1 < p) (hq : 1 < q) :
    CubeBound 𝕜 E (.ofReal p) ((226 * p * Real.conjExponent p).toNNReal * C) := by
  apply cubeBound_iff_beta_le.mpr
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal, ENNReal.ofReal] using
    (beta_le_mul_conjExponent (𝕜 := 𝕜) (E := E) hp hq).trans
      (mul_le_mul' le_rfl hC.beta_le)

/-- At every exponent `p > 1`, a cube bound at `q > 1` controls predictable scalar
contractions with loss `226 p p′`, independently of `q`. Only the initial conditioning
level must be sigma-finite. Coefficients and their bounds are required only through the
terminal time, including the initial coefficient; no terminal Lᵖ assumption is needed. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_mul_conjExponent
    {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
    [SigmaFinite (μ.trim (F.le 0))] {f : ℕ → Ω → E} {p q : ℝ} {C : ℝ≥0}
    (hC : CubeBound 𝕜 E (.ofReal q) C) (hp : 1 < p) (hq : 1 < q)
    (hf : MartingaleOnCover f F μ) (n : ℕ) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v f n) (.ofReal p) μ ≤
      ENNReal.ofReal (226 * p * Real.conjExponent p) * C * eLpNorm (f n) (.ofReal p) μ := by
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal, ENNReal.ofReal, mul_assoc] using
    (hC.change_exponent_uniform hp hq).eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover
      hf (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top v hv hB

end TauCeti.UMD
