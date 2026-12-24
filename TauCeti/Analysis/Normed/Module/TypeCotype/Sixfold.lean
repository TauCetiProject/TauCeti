/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Coefficients
public import TauCeti.Analysis.Normed.Module.TypeCotype.LargerCotype
public import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
public import TauCeti.Probability.RandomSums.Norm.Synthesis
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparing a symmetric coefficient law with units at the same cotype exponent

Let `1 ≤ q`, let `ν` be a nonzero symmetric probability law with finite `6q`-moment `M`,
and let `u` be the unit probability law. If `ν`-cotype at exponent and moment `q` is bounded by
`C`, then
`lawNorm ν q x ≤ 24 C M² lawNorm u q x` for every finite tuple. Thus the two coefficient
laws give finite cotype at exactly the same exponents. The lower comparison is the first
absolute moment of `ν` times the unit random norm.

The proof uses the function-coefficient estimate in the Bochner space `L^q(u; E)`. Its
coordinate generators absorb fresh unit rotations without changing their norm, so the
larger cotype exponent `2q` does not incur a change-of-moment multiplier.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.8, pp. 82–83.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

private theorem sixfold_coefficient_factor_le {q : ℝ} (hq : 1 ≤ q) :
    (2 * q) ^ (1 / (2 * q)) * lorentzEmbeddingConstant (2 * q) (6 * q) ≤ 6 := by
  have hpow : (2 * q) ^ (1 / (2 * q)) ≤ 3 := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    rw [mul_one_div, div_le_one (by positivity)]
    exact Real.log_le_self (by positivity)
  have hL : lorentzEmbeddingConstant (2 * q) (6 * q) ≤ 2 := by
    refine (lorentzEmbeddingConstant_le (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * q) (1 / (2 * q))]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν u : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure u] {q : ℝ}

private theorem sixfold_larger_cotype_le (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u)
    (hq : 1 ≤ q) (hmem : MemLp id (.ofReal (6 * q)) ν)
    (h0 : eLpNorm id (.ofReal (6 * q)) ν ≠ 0) :
    cot E u (.ofReal (2 * q)) (.ofReal (2 * q)) ≤
      4 * eLpNorm id (.ofReal (6 * q)) ν * cot E ν (.ofReal q) (.ofReal q) := by
  have hq0 : 0 < q := by linarith
  have hqr : ENNReal.ofReal q < .ofReal (2 * q) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq0.le).mpr (by linarith)
  have hexp : 3 * ENNReal.ofReal (2 * q) * .ofReal q /
      (.ofReal (2 * q) - .ofReal q) = .ofReal (6 * q) := by
    rw [← ENNReal.ofReal_sub _ hq0.le, show 2 * q - q = q by ring,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top]
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hratio : (ENNReal.ofReal (2 * q) + .ofReal q) /
      (.ofReal (2 * q) - .ofReal q) = 3 := by
    rw [← ENNReal.ofReal_add (by positivity) hq0.le,
      ← ENNReal.ofReal_sub _ hq0.le, ← ENNReal.ofReal_div_of_pos (by linarith)]
    have : (2 * q + q) / (2 * q - q) = 3 := by field_simp; ring
    rw [this, ENNReal.ofReal_ofNat]
  have h := cot_le_mul_eLpNorm_mul_cot (E := E) hν hu
    (ENNReal.one_le_ofReal.mpr hq) hqr ENNReal.ofReal_ne_top (hexp ▸ hmem) (hexp ▸ h0)
  rw [hexp, hratio, ENNReal.toReal_ofReal (by positivity)] at h
  refine h.trans (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl)
  have hp : (3 : ℝ≥0∞) ^ (2 * q)⁻¹ ≤ 2 := by
    rw [ENNReal.rpow_inv_le_iff (by positivity)]
    calc (3 : ℝ≥0∞) ≤ 2 ^ (2 : ℝ) := by norm_num
         _ ≤ 2 ^ (2 * q) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (2 : ℝ≥0∞) * 3 ^ (2 * q)⁻¹ ≤ 2 * 2 := mul_le_mul' le_rfl hp
       _ = 4 := by norm_num

private theorem sixfold_lift_bound {ι : Type*} [Fintype ι] [Fact (1 ≤ ENNReal.ofReal q)]
    (hν : SymmetricLaw 𝕜 id ν)
    (hu : IsUnitLaw u) {K : ℝ≥0}
    (hK : cot (Lp E (.ofReal q) (Measure.pi fun _ : ι ↦ u)) u
      (.ofReal (2 * q)) (.ofReal (2 * q)) ≤ K) (x : ι → E) :
    lawNorm ν (.ofReal q) x ≤
      ENNReal.ofReal ((2 * q) ^ (1 / (2 * q))) * K *
        ENNReal.ofReal (lorentzEmbeddingConstant (2 * q) (6 * q)) *
          lawNorm u (.ofReal q) x * eLpNorm id (.ofReal (6 * q)) ν := by
  classical
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
  have : Fact (1 ≤ ENNReal.ofReal (2 * q)) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let S := synthesisLp (fun i ↦ (hu.memLp_id (.ofReal q)).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ u) i)) (X := E)
  let y (i : ι) := S (Pi.single i (x i))
  have hy (z : ι → 𝕜) : lawNorm u (.ofReal (2 * q)) (fun i ↦ z i • y i) =
      lawNorm u (.ofReal q) (fun i ↦ z i • x i) := by
    simpa [y, S, Pi.single_smul] using hu.lawNorm_synthesisLp_single
      (p := .ofReal q) (s := .ofReal (2 * q)) (by positivity) (fun i ↦ z i • x i)
  have hy0 : lawNorm u (.ofReal (2 * q)) y = lawNorm u (.ofReal q) x :=
    hu.lawNorm_synthesisLp_single (by positivity) x
  have h := eLpNorm_lawNorm_smul_le (μ := Measure.pi fun _ : ι ↦ ν)
    (q := .ofReal (2 * q)) hu
    (r := .ofReal (6 * q)) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    ENNReal.ofReal_ne_top hK y (fun i (z : ι → 𝕜) ↦ z i)
  simp_rw [hy, hy0] at h
  simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * q),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 6 * q)] at h
  have hcoord (i : ι) : eLpNorm (fun z : ι → 𝕜 ↦ z i) (.ofReal (6 * q))
      (Measure.pi fun _ ↦ ν) = eLpNorm id (.ofReal (6 * q)) ν :=
    eLpNorm_comp_measurePreserving aestronglyMeasurable_id (measurePreserving_eval _ i)
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hν hu.ae_norm_eq_one x]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans
    (h.trans (mul_le_mul' le_rfl (iSup_le fun i ↦ (hcoord i).le)))

/-- **Sixfold-moment comparison.** A nonzero symmetric law with finite `6q`-moment `M` and
`ν`-cotype constant at most `C` has random norm at moment `q` bounded by `24 C M²` times
the unit random norm at that same moment. This holds over both scalar fields and includes
the zero vector space. -/
theorem lawNorm_le_twentyFour_mul_of_sixfold {ι : Type*} [Fintype ι]
    (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u) (hq : 1 ≤ q)
    (hmem : MemLp id (.ofReal (6 * q)) ν) (h0 : eLpNorm id (.ofReal (6 * q)) ν ≠ 0)
    {C : ℝ≥0} (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    lawNorm ν (.ofReal q) x ≤
      24 * C * eLpNorm id (.ofReal (6 * q)) ν ^ 2 * lawNorm u (.ofReal q) x := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  let M := eLpNorm id (.ofReal (6 * q)) ν
  let K : ℝ≥0 := 4 * M.toNNReal * C
  have hKcoe : (K : ℝ≥0∞) = 4 * M * C := by
    simp only [K, ENNReal.coe_mul, ENNReal.coe_ofNat]
    rw [ENNReal.coe_toNNReal (show M ≠ ∞ from hmem.eLpNorm_ne_top)]
  have hmemq := hmem.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 6 * q))
  have hBochner : cot (Lp E (.ofReal q) (Measure.pi fun _ : ι ↦ u)) ν
      (.ofReal q) (.ofReal q) ≤ C := by
    simpa only [max_self] using (hmemq.cot_Lp_le ENNReal.ofReal_ne_top le_rfl).trans hC
  have hK : cot (Lp E (.ofReal q) (Measure.pi fun _ : ι ↦ u)) u
      (.ofReal (2 * q)) (.ofReal (2 * q)) ≤ K := by
    rw [hKcoe]
    exact (sixfold_larger_cotype_le hν hu hq hmem h0).trans
      (mul_le_mul' le_rfl hBochner)
  have h := sixfold_lift_bound hν hu hK x
  rw [hKcoe] at h
  have hfactor : ENNReal.ofReal ((2 * q) ^ (1 / (2 * q))) *
      ENNReal.ofReal (lorentzEmbeddingConstant (2 * q) (6 * q)) ≤ 6 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact_mod_cast ENNReal.ofReal_le_ofReal (sixfold_coefficient_factor_le hq)
  calc
    _ ≤ (ENNReal.ofReal ((2 * q) ^ (1 / (2 * q))) *
        ENNReal.ofReal (lorentzEmbeddingConstant (2 * q) (6 * q))) *
          (4 * C * M ^ 2 * lawNorm u (.ofReal q) x) := h.trans_eq (by ring)
    _ ≤ 6 * (4 * C * M ^ 2 * lawNorm u (.ofReal q) x) := mul_le_mul' hfactor le_rfl
    _ = _ := by ring

/-- Under a finite nonzero `6q`-moment, the unit cotype constant at `q` is bounded using
the symmetric-law cotype constant at that same exponent, with multiplier `24 C M²`. -/
theorem cot_le_twentyFour_mul_cot_of_sixfold (hν : SymmetricLaw 𝕜 id ν)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hmem : MemLp id (.ofReal (6 * q)) ν)
    (h0 : eLpNorm id (.ofReal (6 * q)) ν ≠ 0) {C : ℝ≥0}
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    cot E u (.ofReal q) (.ofReal q) ≤
      (24 * C * eLpNorm id (.ofReal (6 * q)) ν ^ 2) * cot E ν (.ofReal q) (.ofReal q) := by
  have hmemq := hmem.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 6 * q))
  have hfinite := ne_top_of_le_ne_top ENNReal.coe_ne_top hC
  rw [cot_def]
  refine iSup_le fun n ↦ ?_
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
  calc
    _ ≤ cot E ν (.ofReal q) (.ofReal q) * lawNorm ν (.ofReal q) x :=
      hmemq.ofReal_norm_toLp_le_cot_mul hfinite x
    _ ≤ cot E ν (.ofReal q) (.ofReal q) *
        (24 * C * eLpNorm id (.ofReal (6 * q)) ν ^ 2 * lawNorm u (.ofReal q) x) :=
      mul_le_mul' le_rfl (lawNorm_le_twentyFour_mul_of_sixfold hν hu hq hmem h0 hC x)
    _ = _ := by ring

/-- A nonzero symmetric law with finite `6q`-moment has finite cotype at `q` exactly when
the unit law does. The exponent is unchanged. -/
theorem cot_lt_top_iff_of_sixfold (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u)
    (hq : 1 ≤ q) (hmem : MemLp id (.ofReal (6 * q)) ν)
    (h0 : eLpNorm id (.ofReal (6 * q)) ν ≠ 0) :
    cot E ν (.ofReal q) (.ofReal q) < ∞ ↔ cot E u (.ofReal q) (.ofReal q) < ∞ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  constructor
  · intro h
    have hC : cot E ν (.ofReal q) (.ofReal q) ≤
        (cot E ν (.ofReal q) (.ofReal q)).toNNReal := by
      rw [ENNReal.coe_toNNReal h.ne]
    exact (cot_le_twentyFour_mul_cot_of_sixfold hν hu hq hmem h0 hC).trans_lt
      (ENNReal.mul_lt_top (by finiteness) h)
  · intro h
    have hm : eLpNorm id (.ofReal q) ν ≠ 0 := by
      intro hz
      exact h0 ((eLpNorm_eq_zero_iff (by positivity)).mpr ((eLpNorm_eq_zero_iff hq0).mp hz))
    have hb := (eLpNorm_mul_cot_le_cot (E := E) hν hu.ae_norm_eq_one
      (ENNReal.one_le_ofReal.mpr hq)).trans_lt h
    exact ENNReal.lt_top_of_mul_ne_top_right hb.ne hm

end TauCeti.TypeCotype
