/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.LargerCotype
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Module.TypeCotype.Coefficients
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.CountableFamily
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Logarithmic comparison of symmetric and unit random sums

Let a symmetric coefficient law `ν` give cotype `q` with constant `C`, and let `M` bound
`‖ξ‖_{9q/2}` from above. In particular one may take `M = ‖ξ‖_{6q}`. At moment `q`, the
random norm for `ν` is bounded by the one for uniform units times
`6 ‖ξ‖_{4q log(32CM)}`. This is useful for laws such as
the Gaussian, whose moments grow slowly.

The main estimate is deterministic. A single probability on the indices controls all
changes of coefficients by their weighted norm of order `4q log(32CM)`. Apply Pisier
domination to the synthesis operator into the Bochner space of the unit randomization,
using cotype `3q` there and the Lorentz embedding at `4q`. This costs at most `32CM`.
Cutting the coefficients at three times their higher norm absorbs that factor on the
tail, while contraction controls the bounded part. Averaging over independent copies
of `ν` then preserves the original random moment.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.19 and 7.2.6 and the comparison in §7.2, pp. 82–84.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section LogBound

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜}
  {M C : ℝ≥0}

/-- On a nontrivial space, if `C` bounds the cotype constant at sequence exponent `p ≠ 0`
and moment `s`, and `M` bounds the scalar `Lˢ` norm of `ν`, then `1 ≤ log (32 C M)`. -/
theorem one_le_log_of_cot_le [Nontrivial E] {p s : ℝ≥0∞} (hp : p ≠ 0)
    (hM : eLpNorm id s ν ≤ M) (hC : cot E ν p s ≤ C) :
    1 ≤ Real.log (32 * (C : ℝ) * M) := by
  have hi : (M : ℝ≥0∞)⁻¹ ≤ C :=
    (ENNReal.inv_le_inv' hM).trans ((inv_eLpNorm_le_cot hp).trans hC)
  have hc : (1 : ℝ≥0∞) ≤ M * (C : ℝ≥0∞) :=
    (ENNReal.inv_le_iff_le_mul (by simp) (by simp)).mp hi
  have hcm : (1 : ℝ) ≤ M * (C : ℝ) := by exact_mod_cast hc
  exact (Real.one_lt_log_of_three_le (by nlinarith)).le

end LogBound

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] {ν u : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure u]
  {q : ℝ} {M C : ℝ≥0}

/-- Passing to `3q` uses only the moment of order `9q/2`. -/
private theorem cot_three_mul_le (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u)
    (hq : 1 ≤ q) (hM : eLpNorm id (.ofReal (9 * q / 2)) ν ≤ M)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) :
    cot E u (.ofReal (3 * q)) (.ofReal (3 * q)) ≤
      2 * (2 : ℝ≥0∞) ^ (3 * q)⁻¹ * M * C := by
  rcases subsingleton_or_nontrivial E with h | h
  · simp
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hratio : (ENNReal.ofReal (3 * q) + .ofReal q) / (.ofReal (3 * q) - .ofReal q) = 2 := by
    rw [← ENNReal.ofReal_add (by positivity) hq0.le, ← ENNReal.ofReal_sub _ hq0.le,
      ← ENNReal.ofReal_div_of_pos (by linarith)]
    rw [show (3 * q + q) / (3 * q - q) = 2 by field_simp; ring, ENNReal.ofReal_ofNat]
  have hs : 3 * ENNReal.ofReal (3 * q) * .ofReal q / (.ofReal (3 * q) - .ofReal q) =
      ENNReal.ofReal (9 * q / 2) := by
    rw [← ENNReal.ofReal_sub _ hq0.le, ← ENNReal.ofReal_ofNat (n := 3),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by linarith)]
    congr 1
    field_simp
    ring
  have h0 : eLpNorm id (.ofReal (9 * q / 2)) ν ≠ 0 := by
    have h := (ENNReal.inv_le_inv' (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 9 * q / 2)))).trans
        ((inv_eLpNorm_le_cot (zero_lt_one.trans_le hq1).ne').trans hC)
    exact fun he ↦ by simp [he] at h
  have h := cot_le_mul_eLpNorm_mul_cot (E := E) hν hu hq1
    (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * q) |>.2 (by linarith))
    ENNReal.ofReal_ne_top (by
      rw [hs, memLp_iff_eLpNorm_of_isFiniteMeasure]
      exact hM.trans_lt ENNReal.coe_lt_top) (by rwa [hs])
  rw [hratio, hs, ENNReal.toReal_ofReal (by positivity)] at h
  exact h.trans (mul_le_mul' (mul_le_mul' le_rfl hM) hC)

/-- The three factors are the cost of increasing cotype, Pisier domination and the
Lorentz embedding, respectively. -/
private theorem comparison_cost_le (hq : 1 ≤ q) :
    2 * (2 : ℝ) ^ (3 * q)⁻¹ * (3 * q) ^ (1 / (3 * q)) *
      lorentzEmbeddingConstant (3 * q) (4 * q) ≤ 32 := by
  have : 0 < q := by linarith
  have hL : lorentzEmbeddingConstant (3 * q) (4 * q) ≤ 4 := by
    refine (lorentzEmbeddingConstant_le (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hr : (2 * (3 * q)) ^ (3 * q)⁻¹ ≤ (4 : ℝ) := by
    refine le_trans ?_ (Real.exp_one_lt_three.le.trans (by norm_num))
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * q), Real.log_two_le_one]
  rw [mul_assoc 2, one_div, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans (by nlinarith)

/-- The probability in Pisier domination at `3q` gives a weighted `4q` estimate. -/
private theorem exists_measure_four_mul [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u)
    (hq : 1 ≤ q) (hM : eLpNorm id (.ofReal (9 * q / 2)) ν ≤ M)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    ∃ ρ : Measure ι, IsProbabilityMeasure ρ ∧ ∀ a : ι → 𝕜,
      lawNorm u (.ofReal q) (a • x) ≤ 32 * (C : ℝ≥0∞) * M *
        eLpNorm a (.ofReal (4 * q)) ρ * lawNorm u (.ofReal q) x := by
  have : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hm : MemLp id (.ofReal q) ν := memLp_iff_eLpNorm_of_isFiniteMeasure.mpr
    ((eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal
      (by linarith : q ≤ 9 * q / 2))).trans_lt (hM.trans_lt ENNReal.coe_lt_top))
  let F := Lp E (.ofReal q) (Measure.pi fun _ : ι ↦ u)
  let B := 2 * (2 : ℝ≥0) ^ (3 * q)⁻¹ * M * C
  have hB : cot F u (.ofReal (3 * q)) (.ofReal (3 * q)) ≤ B := by
    have hc : cot F ν (.ofReal q) (.ofReal q) ≤ C := by
      simpa only [max_self] using (hm.cot_Lp_le (E := E) (μ := Measure.pi fun _ : ι ↦ u)
        (q := .ofReal q) ENNReal.ofReal_ne_top le_rfl).trans hC
    simpa only [B, ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_rpow_of_nonneg _ (by positivity : 0 ≤ (3 * q)⁻¹)] using
        cot_three_mul_le hν hu hq hM hc
  obtain ⟨ρ, hρ, ha⟩ := exists_isProbabilityMeasure_lawNorm_smul_le_of_cot_Lp_le
    hu.symmetricLaw (hu.ae_norm_eq_one.mono fun _ hz ↦ hz.le) (by linarith) hB x
  refine ⟨ρ, hρ, fun a ↦ (ha a).trans ?_⟩
  have hL := setLIntegral_measure_rpow_le_lorentzEmbeddingConstant_mul_eLpNorm
    (μ := ρ) (f := a) (by positivity : 0 < 3 * q) (by linarith : 3 * q < 4 * q) (by linarith)
  refine (mul_le_mul' le_rfl hL).trans ?_
  have hcost := ENNReal.ofReal_le_ofReal (comparison_cost_le hq)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hcost
  simp only [B, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.ofReal_ofNat,
    ENNReal.coe_rpow_of_nonneg _ (by positivity : 0 ≤ (3 * q)⁻¹)] at hcost ⊢
  refine le_trans (le_of_eq ?_) (mul_le_mul' (mul_le_mul' (mul_le_mul'
    (mul_le_mul' hcost le_rfl) le_rfl) le_rfl) le_rfl)
  ring

section Truncate

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {ρ : Measure ι}
  [IsProbabilityMeasure ρ] {D : ℝ≥0}

/-- Truncating at three times the higher norm reduces the domination constant to six. -/
private theorem lawNorm_smul_le_six_mul (hu : IsUnitLaw u) (hq : 1 ≤ q)
    (hD : 1 ≤ Real.log D) (x : ι → E)
    (h : ∀ a : ι → 𝕜, lawNorm u (.ofReal q) (a • x) ≤
      D * eLpNorm a (.ofReal (4 * q)) ρ * lawNorm u (.ofReal q) x) (a : ι → 𝕜) :
    lawNorm u (.ofReal q) (a • x) ≤
      6 * eLpNorm a (.ofReal (4 * q * Real.log D)) ρ * lawNorm u (.ofReal q) x := by
  have hq1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have : 0 < q := by linarith
  let b := Real.log D
  set H := eLpNorm a (.ofReal (4 * q * b)) ρ
  have hH : H ≠ ∞ := MemLp.of_discrete.eLpNorm_ne_top
  let t := 3 * H.toNNReal
  let A := {i | ‖a i‖ ≤ (t : ℝ)}
  have ht : (t : ℝ≥0∞) = 3 * H := by simp [t, ENNReal.coe_toNNReal hH]
  have htail : D * eLpNorm (Aᶜ.indicator a) (.ofReal (4 * q)) ρ ≤ 3 * H := by
    have hsmall := rpow_mul_eLpNorm_indicator_norm_gt_le (P := ρ) a (.ofReal (4 * q)) t hD
    rw [ENNReal.ofReal_coe_nnreal, ht, ← ENNReal.ofReal_mul (by positivity)] at hsmall
    by_cases h0 : H = 0
    · have hle : eLpNorm (Aᶜ.indicator a) (.ofReal (4 * q)) ρ ≤ H :=
        (eLpNorm_indicator_le _ (Set.to_countable _).measurableSet.nullMeasurableSet).trans
          (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal
            (le_mul_of_one_le_right (by positivity) hD)))
      rw [nonpos_iff_eq_zero.mp (hle.trans_eq h0), mul_zero]
      exact zero_le
    have hd : (D : ℝ≥0∞) ≤ 3 ^ b := by
      have hd' : (D : ℝ) ≤ 3 ^ b := Real.le_rpow_of_log_le (by norm_num)
        (le_mul_of_one_le_right (zero_le_one.trans hD) (Real.one_lt_log_of_three_le le_rfl).le)
      simpa [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3)] using
        ENNReal.ofReal_le_ofReal hd'
    have hb := sub_nonneg.mpr hD
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hH
      (p := b - 1)).ne' (ENNReal.rpow_ne_top_of_nonneg hb hH)).mp
    rw [ENNReal.mul_rpow_of_nonneg _ _ hb] at hsmall
    have he (z : ℝ≥0∞) : z ^ (b - 1) * z = z ^ b := by
      rw [mul_comm, ← ENNReal.rpow_eq_mul_rpow_sub_one _ hD]
    rw [mul_left_comm _ 3 H, he]
    refine (mul_le_mul' le_rfl (mul_le_mul' hd le_rfl)).trans ?_
    rw [← he 3]
    exact (le_of_eq (by ring)).trans (mul_le_mul' le_rfl hsmall)
  have hlo := lawNorm_smul_le_of_forall_norm_le hu.symmetricLaw hq1
    (M := t) (norm_indicator_setOf_norm_le_le a t.coe_nonneg) x
  rw [ht] at hlo
  conv_lhs => rw [← A.indicator_self_add_compl a, add_smul]
  exact (lawNorm_add_le hq1 _ _).trans ((add_le_add hlo
    ((h _).trans (mul_le_mul' htail le_rfl))).trans_eq (by unfold H b; ring))

end Truncate

/-- **Weighted logarithmic domination.** Suppose `ν` is symmetric, `M` bounds its
`9q/2`-moment norm and `C` bounds its cotype constant at `q ≥ 1`. For each tuple `x` one
probability on the indices controls every rescaling of the unit random sum by the
weighted norm of the scalars at exponent `4q log(32CM)`, with multiplier six. -/
theorem exists_isProbabilityMeasure_lawNorm_smul_le_six_mul [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u)
    (hq : 1 ≤ q) (hM : eLpNorm id (.ofReal (9 * q / 2)) ν ≤ M)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    ∃ ρ : Measure ι, IsProbabilityMeasure ρ ∧ ∀ a : ι → 𝕜,
      lawNorm u (.ofReal q) (a • x) ≤
        6 * eLpNorm a (.ofReal (4 * q * Real.log (32 * C * M))) ρ * lawNorm u (.ofReal q) x := by
  obtain ⟨ρ, hρ, ha⟩ := exists_measure_four_mul hν hu hq hM hC x
  refine ⟨ρ, hρ, ?_⟩
  rcases subsingleton_or_nontrivial E with h | h
  · simp [Subsingleton.elim x 0]
  have hm : eLpNorm id (.ofReal q) ν ≤ M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans hM
  have hD : 1 ≤ Real.log ((32 * C * M : ℝ≥0) : ℝ) := by
    simpa using one_le_log_of_cot_le (ENNReal.ofReal_pos.mpr (by linarith)).ne' hm hC
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
    lawNorm_smul_le_six_mul (ρ := ρ) hu hq hD x (by simpa using ha)

/-- **Logarithmic comparison at the same cotype exponent.** A symmetric law `ν` with
`‖ξ‖_{9q/2} ≤ M` and cotype constant at most `C` at `q ≥ 1` has random norm at moment `q`
at most `6 ‖ξ‖_{4q log(32CM)}` times the random norm for uniform units. -/
theorem lawNorm_le_six_mul_eLpNorm_mul_of_cot_le (hν : SymmetricLaw 𝕜 id ν)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hM : eLpNorm id (.ofReal (9 * q / 2)) ν ≤ M)
    (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    lawNorm ν (.ofReal q) x ≤
      6 * eLpNorm id (.ofReal (4 * q * Real.log (32 * C * M))) ν * lawNorm u (.ofReal q) x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  rcases subsingleton_or_nontrivial E with h | h
  · simp [Subsingleton.elim x 0]
  let : MeasurableSpace ι := ⊤
  obtain ⟨ρ, hρ, ha⟩ :=
    exists_isProbabilityMeasure_lawNorm_smul_le_six_mul hν hu hq hM hC x
  let r := ENNReal.ofReal (4 * q * Real.log (32 * C * M))
  have hm : eLpNorm id (.ofReal q) ν ≤ M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans hM
  have hqr : ENNReal.ofReal q ≤ r := ENNReal.ofReal_le_ofReal
    (by nlinarith [one_le_log_of_cot_le (ENNReal.ofReal_pos.mpr (by linarith)).ne' hm hC])
  let P := Measure.pi fun _ : ι ↦ ν
  have havg : eLpNorm (fun z : ι → 𝕜 ↦ eLpNorm z r ρ) r P ≤ eLpNorm id r ν := by
    refine (eLpNorm_eLpNorm_le_iSup ρ (fun i (z : ι → 𝕜) ↦ z i)).trans (iSup_le fun i ↦ ?_)
    exact (eLpNorm_comp_measurePreserving aestronglyMeasurable_id
      (measurePreserving_eval (fun _ : ι ↦ ν) i)).le
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hν hu.ae_norm_eq_one, mul_right_comm]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (measurable_lawNorm_smul x).aestronglyMeasurable
    (g := fun z ↦ eLpNorm z r ρ) (.of_forall fun z ↦ ?_)).trans
      (mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_of_exponent_le hqr).trans havg))
  rw [eNorm_eq_self, mul_right_comm 6]
  exact ha z

end TauCeti.TypeCotype
