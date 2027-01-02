/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.GelfandWidth.L1Ball.Basic
public import TauCeti.Analysis.Normed.Operator.SNumbers.Duality
import TauCeti.Analysis.Approximation.GelfandWidth.L1Ball.LowerBound
import TauCeti.Analysis.Approximation.GelfandWidth.L1Ball.UpperBound
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Data.ENNReal.Holder

/-!
# Kolmogorov numbers of the inclusion into ℓ∞

The Kolmogorov numbers of the coordinate inclusion from ℓᵖ into ℓ∞ are the Gelfand widths of
the ℓ¹ ball in ℓᵖ′, where p′ is the Hölder conjugate of p. For `2 ≤ p ≤ ∞`, the bounds on these
Gelfand widths give the order `min(1, log(eN/m)/m) ^ (1/p)` for the index `0 < m < N`.

The comparison uses `TauCeti.kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose` and
`PiLp.gelfandWidth_l1Ball_eq_gelfandNumber`. The two quantitative estimates come from
`PiLp.le_gelfandWidth_l1Ball` and `PiLp.gelfandWidth_l1Ball_le`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Theorems 10.14 and 10.16, pp. 323–324.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- The Kolmogorov numbers of the real coordinate inclusion from ℓᵖ into ℓ∞ equal the Gelfand
widths of the ℓ¹ ball measured in the conjugate ℓᵖ′ norm. -/
theorem kolmogorovNumber_matrixCLM_one_top_eq_gelfandWidth_l1Ball
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) {q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (m : ℕ) :
    ((matrixCLM p ∞ (1 : Matrix ι ι ℝ)).kolmogorovNumber m : ℝ≥0∞) =
      gelfandWidth (PiLp.l1Ball q ι) m := by
  rw [kolmogorovNumber_matrixCLM_eq_gelfandNumber_transpose (p' := q) (q' := 1),
    Matrix.transpose_one, PiLp.gelfandWidth_l1Ball_eq_gelfandNumber]
  have he :
      matrixCLM 1 q (1 : Matrix ι ι ℝ) =
        ((PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)).trans
          (PiLp.continuousLinearEquiv q ℝ (fun _ : ι ↦ ℝ)).symm).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ by
      simp [matrixCLM_apply, PiLp.coe_continuousLinearEquiv]
  rw [he]

/-- For `1 ≤ p ≤ ∞` and `m < N`, the `m`-th Kolmogorov number of the real coordinate inclusion
from ℓᵖ into ℓ∞ is bounded below by `min(1, log(eN/m)/m) ^ (1/p) / 50`. -/
theorem le_kolmogorovNumber_matrixCLM_one_top (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {m N : ℕ} (hmN : m < N) :
    min 1 (Real.log (Real.exp 1 * N / m) / m) ^ (1 / p.toReal) / 50 ≤
      ((matrixCLM p ∞ (1 : Matrix (Fin N) (Fin N) ℝ)).kolmogorovNumber m : ℝ) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hlower := PiLp.le_gelfandWidth_l1Ball p.conjExponent hmN
  rw [← kolmogorovNumber_matrixCLM_one_top_eq_gelfandWidth_l1Ball p,
    ENNReal.toReal_inv, ENNReal.inv_toReal_conjExponent (Fact.out : 1 ≤ p),
    sub_sub_cancel] at hlower
  simpa only [one_div] using ENNReal.ofReal_le_coe.mp hlower

/-- **Kashin–Garnaev–Gluskin bounds.** For `2 ≤ p ≤ ∞` and `0 < m < N`, the `m`-th
Kolmogorov number of the real coordinate inclusion from ℓᵖ to ℓ∞ lies between
`min(1, log(eN/m)/m) ^ (1/p) / 50` and `128 * min(1, log(eN/m)/m) ^ (1/p)`.
The constants are uniform in the exponent, dimension and index. -/
theorem kolmogorovNumber_matrixCLM_one_top_bounds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    {m N : ℕ} (hm : 0 < m) (hmN : m < N) :
    min 1 (Real.log (Real.exp 1 * N / m) / m) ^ (1 / p.toReal) / 50 ≤
        ((matrixCLM p ∞ (1 : Matrix (Fin N) (Fin N) ℝ)).kolmogorovNumber m : ℝ) ∧
      ((matrixCLM p ∞ (1 : Matrix (Fin N) (Fin N) ℝ)).kolmogorovNumber m : ℝ) ≤
        128 * min 1 (Real.log (Real.exp 1 * N / m) / m) ^ (1 / p.toReal) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hp' : p.conjExponent ≤ 2 := by
    simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2)] using
      ENNReal.conjExponent_le_conjExponent hp
  have hexp : 1 - p.conjExponent⁻¹.toReal = 1 / p.toReal := by
    rw [ENNReal.toReal_inv, ENNReal.inv_toReal_conjExponent (Fact.out : 1 ≤ p), sub_sub_cancel,
      one_div]
  have hupper := PiLp.gelfandWidth_l1Ball_le p.conjExponent hp' hm (N := N)
  rw [← kolmogorovNumber_matrixCLM_one_top_eq_gelfandWidth_l1Ball p, hexp] at hupper
  have hlog : 0 ≤ Real.log (Real.exp 1 * N / m) :=
    zero_le_one.trans (Real.one_le_log_exp_one_mul_div (by exact_mod_cast hm)
      (by exact_mod_cast hmN.le))
  refine ⟨le_kolmogorovNumber_matrixCLM_one_top p hmN, ?_⟩
  simpa only [ENNReal.coe_toReal] using ENNReal.toReal_le_of_le_ofReal (by positivity) hupper

end TauCeti
