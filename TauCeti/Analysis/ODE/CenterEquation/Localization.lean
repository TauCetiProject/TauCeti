/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.ODE.CenterEquation.WeightedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.LinePartition

/-!
# Splicing estimates for operators between the weighted spaces of a degenerate end

Let `σ` and `P` be the weight and the operator family of a `TauCeti.DegenerateEndWeight`, with
spaces `W_u` and `L_u`, and let `B` be a smooth family of bounded operators. Suppose that the
operator `D = ∂_s + B` satisfies the estimate `‖ξ‖_{W_u} ≤ C ‖D ξ‖_{L_u}` for the test functions
`ξ` supported in a neighbourhood `(-∞, b)` of `-∞`, and also for those supported in a neighbourhood
`(b', ∞)` of `+∞`. This file splices the two estimates into an estimate on the whole line,

`‖x‖_{W_u} ≤ M (‖D x‖_{L_u} + ‖σ^{1/2} x‖_{L^q((-T, T))})` for all `x` in `W_u`, for some `M`
and `T`

(`TauCeti.DegenerateEndWeight.exists_forall_norm_le_mul_norm_add_norm_windowCLM`). The error term is
the norm of the restriction of `σ^{1/2} x` to a bounded window, the operator
`TauCeti.DegenerateEndWeight.windowCLM`. No growth or decay of the weight, of `P` or of `B` is
assumed: their behaviour at the two ends enters only through the two estimates there.

The proof uses a smooth partition of unity `1 = ρ₋ + χ + ρ₊` on the line, with `ρ₋` and `ρ₊`
supported near the two ends and `χ` supported in `(-T, T)`.

* **The ends.** The hypotheses apply to `ρ± ξ`, and `D (ρ ξ) = ρ D ξ + ρ' ξ`, where `ρ'` vanishes
  off `(-T, T)`. So `‖D (ρ ξ)‖_{L_u}` is at most `‖D ξ‖_{L_u}` and a multiple of the error term.
* **The compact piece.** The derivative of `ξ` is `D ξ - B ξ`, so the `W_u` norm of `χ ξ` is at
  most `‖D ξ‖_{L_u}` and a multiple of the error term, since `σ`, `P`, `P'` and `B` are bounded on
  `[-T, T]`.

This proves the estimate for test functions, and they are dense in `W_u`.

## Main definitions

* `TauCeti.DegenerateEndWeight.windowCLM`: the restriction of `σ^{1/2} x`, for `x` in `W_u`, to a
  subset of the line.

## Main results

* `TauCeti.DegenerateEndWeight.exists_forall_norm_le_mul_norm_add_norm_windowCLM`: estimates near
  the two ends of the line give an estimate on `W_u` with an error term on a bounded window.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §3 (splicing estimates near the ends with an error on a bounded interval).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

/-- The class in `L^q(ℝ, E)` of a test function. -/
local notation:max "toLpℝ" q:max => TestFunction.ambientToLp ℝ q (volume : Measure ℝ)

/-! ### The restriction to a window -/

/-- **The restriction to a window.** The continuous linear map sending `x` in `W_u` to the
restriction to `S` of its first component `σ^{1/2} x`, in `L^q(S, E)`. -/
def windowCLM (S : Set ℝ) : w.weightedSobolev q →L[ℝ] Lp E q (volume.restrict S) :=
  LpToLpRestrictCLM ℝ E ℝ volume q S ∘L
    PiLp.proj 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 0 ∘L (w.weightedSobolev q).subtypeL

/-- The restriction to a window is almost everywhere the first component on the window. -/
theorem coeFn_windowCLM (S : Set ℝ) (x : w.weightedSobolev q) :
    w.windowCLM q S x =ᵐ[volume.restrict S] (x : PiLp 1 fun _ : Fin 3 ↦ Lp E q volume) 0 :=
  LpToLpRestrictCLM_coeFn ℝ S _

/-- The restriction to a window of a test function `ξ` is almost everywhere `σ^{1/2} ξ`. -/
theorem coeFn_windowCLM_toWeightedSobolev (S : Set ℝ) (ξ : 𝓓ℝ) :
    w.windowCLM q S (w.toWeightedSobolev q ξ) =ᵐ[volume.restrict S]
      fun s ↦ √(w.weight s) • ξ s := by
  refine (w.coeFn_windowCLM q S _).trans ?_
  rw [coe_toWeightedSobolev, weightedSobolevEmbedding_apply_zero, ← coe_sqrtWeightSMul]
  exact ae_restrict_of_ae (TestFunction.coeFn_ambientToLp _)

/-- The norm of the restriction to a window of a test function `ξ` is `‖σ^{1/2} ξ‖_{L^q(S)}`. -/
theorem norm_windowCLM_toWeightedSobolev (S : Set ℝ) (ξ : 𝓓ℝ) :
    ‖w.windowCLM q S (w.toWeightedSobolev q ξ)‖ =
      (eLpNorm (fun s ↦ √(w.weight s) • ξ s) q (volume.restrict S)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (w.coeFn_windowCLM_toWeightedSobolev q S ξ)]

/-! ### Terms supported in a window -/

/-- A term bounded pointwise by `g σ^{1/2} ‖ξ‖`, for a continuous `g` vanishing off `(-T, T)`,
costs a multiple of the norm of the restriction of `ξ` to `(-T, T)`. The multiple depends only on
`g`. -/
private theorem exists_forall_norm_ambientToLp_le {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ}
    (hg0 : ∀ s ∉ Ioo (-T) T, g s = 0) :
    ∃ c, 0 ≤ c ∧ ∀ φ ψ ξ : 𝓓ℝ, (∀ s, ‖φ s‖ ≤ ‖ψ s‖ + g s * (√(w.weight s) * ‖ξ s‖)) →
      ‖toLpℝ q φ‖ ≤
        ‖toLpℝ q ψ‖ + c * ‖w.windowCLM q (Ioo (-T) T) (w.toWeightedSobolev q ξ)‖ := by
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun φ ψ ξ h ↦ ?_⟩
  set f : ℝ → E := fun s ↦ √(w.weight s) • ξ s
  have hf : Continuous f := w.contDiff_sqrt_weight.continuous.smul ξ.continuous
  have hfq : MemLp f q volume := by
    simpa only [f, ← coe_sqrtWeightSMul] using
      (w.sqrtWeightSMul ξ).continuous.memLp_of_hasCompactSupport
        (w.sqrtWeightSMul ξ).hasCompactSupport
  have hψq : MemLp ψ q volume := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  set F : ℝ → E := (Ioo (-T) T).indicator (max c 0 • f)
  have hFm : AEStronglyMeasurable F volume :=
    (hf.const_smul (max c 0)).aestronglyMeasurable.indicator measurableSet_Ioo
  have hF : eLpNorm F q volume =
      ENNReal.ofReal (max c 0) * eLpNorm f q (volume.restrict (Ioo (-T) T)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      eLpNorm_const_smul, Real.eNorm_of_nonneg (le_max_right _ _)]
  have hpt (s : ℝ) : ‖φ s‖ ≤ ‖‖ψ s‖ + ‖F s‖‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    refine (h s).trans (add_le_add_right ?_ _)
    by_cases hs : s ∈ Ioo (-T) T
    · simp only [F, indicator_of_mem hs, Pi.smul_apply, f, norm_smul,
        Real.norm_of_nonneg (le_max_right c 0), Real.norm_of_nonneg (w.sqrt_weight_pos s).le]
      gcongr
      exact (le_abs_self _).trans ((hc s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
    · rw [hg0 s hs, zero_mul]
      exact norm_nonneg _
  have hfr : eLpNorm f q (volume.restrict (Ioo (-T) T)) ≠ ⊤ :=
    (hfq.restrict _).eLpNorm_ne_top
  rw [TestFunction.norm_ambientToLp, TestFunction.norm_ambientToLp,
    norm_windowCLM_toWeightedSobolev, ← ENNReal.toReal_ofReal (le_max_right c 0),
    ← ENNReal.toReal_mul, ← ENNReal.toReal_add hψq.eLpNorm_ne_top (by finiteness), ← hF]
  refine ENNReal.toReal_mono (by rw [hF]; finiteness [hψq.eLpNorm_ne_top]) ?_
  calc eLpNorm φ q volume ≤ eLpNorm (fun s ↦ ‖ψ s‖ + ‖F s‖) q volume :=
        eLpNorm_mono φ.continuous.aestronglyMeasurable hpt
    _ ≤ eLpNorm (fun s ↦ ‖ψ s‖) q volume + eLpNorm (fun s ↦ ‖F s‖) q volume :=
        eLpNorm_add_le Fact.out
    _ = eLpNorm ψ q volume + eLpNorm F q volume := by
        rw [eLpNorm_norm _ hψq.aestronglyMeasurable, eLpNorm_norm _ hFm]

/-! ### The operator `∂_s + B` and cutoffs -/

variable {B : ℝ → E →L[ℝ] E}

/-- The operator `ξ ↦ ξ' + B ξ` on test functions. -/
local notation:max "𝓛[" hB "] " ξ:max =>
  (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ : 𝓓ℝ)

/-- The product `ρ ξ` of a test function with a smooth function. -/
local notation:max "𝓜[" ρ "] " ξ:max => (TestFunction.smulLeftCLM _ _ _ ρ ξ : 𝓓ℝ)

/-- The value of `ξ' + B ξ`. -/
private theorem lineDerivOp_add_bilinLeftCLM_apply (hB : ContDiff ℝ ∞ B) (ξ : 𝓓ℝ) (s : ℝ) :
    (𝓛[hB] ξ) s = deriv ξ s + B s (ξ s) := by
  simp only [IsAddApply.add_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
    TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]

/-- The product rule `(ρ ξ)' + B (ρ ξ) = ρ (ξ' + B ξ) + ρ' ξ`. -/
private theorem lineDerivOp_add_bilinLeftCLM_smulLeftCLM_apply (hB : ContDiff ℝ ∞ B) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (ξ : 𝓓ℝ) (s : ℝ) :
    (𝓛[hB] 𝓜[ρ] ξ) s = ρ s • (𝓛[hB] ξ) s + deriv ρ s • ξ s := by
  rw [lineDerivOp_add_bilinLeftCLM_apply, lineDerivOp_add_bilinLeftCLM_apply,
    ← TestFunction.lineDerivOp_one_apply_eq_deriv, ← TestFunction.lineDerivOp_one_apply_eq_deriv,
    TestFunction.lineDerivOp_smulLeftCLM_apply hρ, fderiv_apply_one_eq_deriv,
    TestFunction.smulLeftCLM_apply_apply hρ, map_smul, smul_add]
  abel

/-- **Cutting off near an end.** For a smooth `ρ` with values in `[-1, 1]` whose derivative vanishes
off `(-T, T)`, the `L_u` norm of `(ρ ξ)' + B (ρ ξ)` is at most that of `ξ' + B ξ` and a multiple of
the restriction of `ξ` to `(-T, T)`. -/
private theorem exists_forall_norm_toWeightedLp_smulLeftCLM_le (hB : ContDiff ℝ ∞ B) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ1 : ∀ s, |ρ s| ≤ 1) {T : ℝ} (hρT : ∀ s ∉ Ioo (-T) T, deriv ρ s = 0) :
    ∃ c, 0 ≤ c ∧ ∀ ξ : 𝓓ℝ,
      ‖w.toWeightedLp q (𝓛[hB] 𝓜[ρ] ξ)‖ ≤ ‖w.toWeightedLp q (𝓛[hB] ξ)‖ +
        c * ‖w.windowCLM q (Ioo (-T) T) (w.toWeightedSobolev q ξ)‖ := by
  have hρ' : Continuous (deriv ρ) := hρ.continuous_deriv (by simp)
  have hσ := w.contDiff_sqrt_weight.continuous
  obtain ⟨c₀, hc₀, h₀⟩ := w.exists_forall_norm_ambientToLp_le q hρ'.abs (T := T)
    fun s hs ↦ by rw [hρT s hs, abs_zero]
  obtain ⟨c₁, hc₁, h₁⟩ := w.exists_forall_norm_ambientToLp_le q
    (g := fun s ↦ |deriv ρ s| * (√(w.weight s) * ‖w.proj s‖))
    (hρ'.abs.mul (hσ.mul w.contDiff_proj.continuous.norm)) (T := T)
    fun s hs ↦ by rw [hρT s hs, abs_zero, zero_mul]
  refine ⟨c₀ + c₁, add_nonneg hc₀ hc₁, fun ξ ↦ ?_⟩
  have H₀ := h₀ (w.sqrtWeightSMul (𝓛[hB] 𝓜[ρ] ξ))
    (w.sqrtWeightSMul (𝓛[hB] ξ)) ξ fun s ↦ by
      rw [sqrtWeightSMul_apply, sqrtWeightSMul_apply,
        lineDerivOp_add_bilinLeftCLM_smulLeftCLM_apply hB hρ, smul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [smul_comm, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 s)
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg (w.sqrt_weight_pos s).le, Real.norm_eq_abs]
        exact (mul_left_comm _ _ _).le
  have H₁ := h₁ (w.weightSMul (w.projApply (𝓛[hB] 𝓜[ρ] ξ)))
    (w.weightSMul (w.projApply (𝓛[hB] ξ))) ξ fun s ↦ by
      rw [weightSMul_apply, weightSMul_apply, projApply_apply, projApply_apply,
        lineDerivOp_add_bilinLeftCLM_smulLeftCLM_apply hB hρ, map_add, map_smul, map_smul, smul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [smul_comm, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 s)
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg (w.weight_pos s).le, Real.norm_eq_abs]
        calc w.weight s * (|deriv ρ s| * ‖w.proj s (ξ s)‖)
            ≤ w.weight s * (|deriv ρ s| * (‖w.proj s‖ * ‖ξ s‖)) := by
              gcongr
              exacts [(w.weight_pos s).le, (w.proj s).le_opNorm _]
          _ = _ := by
              linear_combination (-(|deriv ρ s| * ‖w.proj s‖ * ‖ξ s‖)) * w.sq_sqrt_weight s
  rw [norm_toWeightedLp, norm_toWeightedLp, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [weightedLpEmbedding_apply_zero, weightedLpEmbedding_apply_one]
  linarith

/-- The derivative of the section `σ^{1/2} χ ξ`, in terms of `ξ' + B ξ` and `ξ`. -/
private theorem lineDerivOp_sqrtWeightSMul_smulLeftCLM_apply (hB : ContDiff ℝ ∞ B) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (ξ : 𝓓ℝ) (s : ℝ) :
    (∂_{(1 : ℝ)} (w.sqrtWeightSMul 𝓜[χ] ξ) : 𝓓ℝ) s =
      χ s • w.sqrtWeightSMul (𝓛[hB] ξ) s +
        (deriv (fun s ↦ √(w.weight s) * χ s) s • ξ s - (√(w.weight s) * χ s) • B s (ξ s)) := by
  have hr := w.contDiff_sqrt_weight.mul hχ
  have hcoe : w.sqrtWeightSMul 𝓜[χ] ξ = 𝓜[fun s ↦ √(w.weight s) * χ s] ξ := by
    ext s
    rw [sqrtWeightSMul_apply, TestFunction.smulLeftCLM_apply_apply hχ,
      TestFunction.smulLeftCLM_apply_apply hr, smul_smul]
  rw [hcoe, TestFunction.lineDerivOp_smulLeftCLM_apply hr, fderiv_apply_one_eq_deriv,
    TestFunction.lineDerivOp_one_apply_eq_deriv, sqrtWeightSMul_apply,
    lineDerivOp_add_bilinLeftCLM_apply, smul_add, smul_add, smul_smul, smul_smul, mul_comm (χ s)]
  abel

/-- The derivative of the section `P (χ ξ)`, in terms of `ξ' + B ξ` and `ξ`. -/
private theorem lineDerivOp_projApply_smulLeftCLM_apply (hB : ContDiff ℝ ∞ B) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (ξ : 𝓓ℝ) (s : ℝ) :
    (∂_{(1 : ℝ)} (w.projApply 𝓜[χ] ξ) : 𝓓ℝ) s = χ s • w.projApply (𝓛[hB] ξ) s +
      (deriv (fun s ↦ χ s • w.proj s) s (ξ s) - (χ s • w.proj s) (B s (ξ s))) := by
  have hd := ((hχ.fun_smul w.contDiff_proj).differentiable (by simp) s).hasDerivAt.clm_apply
    (ξ.contDiff.differentiable (by simp) s).hasDerivAt
  have hcoe : ⇑(w.projApply 𝓜[χ] ξ) = fun s ↦ (χ s • w.proj s) (ξ s) := by
    ext s
    rw [projApply_apply, TestFunction.smulLeftCLM_apply_apply hχ, map_smul, smul_apply]
  rw [TestFunction.lineDerivOp_one_apply_eq_deriv, hcoe, hd.deriv, projApply_apply,
    lineDerivOp_add_bilinLeftCLM_apply, map_add, smul_add, smul_apply, smul_apply]
  abel

/-- The derivative term of the `W_u` norm of `χ ξ`, for a smooth `χ` with values in `[-1, 1]`
supported in `(-T, T)`. -/
private theorem exists_forall_norm_lineDerivOp_sqrtWeightSMul_smulLeftCLM_le (hB : ContDiff ℝ ∞ B)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ s, |χ s| ≤ 1) {T : ℝ}
    (hχT : tsupport χ ⊆ Ioo (-T) T) :
    ∃ c, 0 ≤ c ∧ ∀ ξ : 𝓓ℝ, ‖toLpℝ q (∂_{(1 : ℝ)} (w.sqrtWeightSMul 𝓜[χ] ξ))‖ ≤
      ‖toLpℝ q (w.sqrtWeightSMul (𝓛[hB] ξ))‖ +
        c * ‖w.windowCLM q (Ioo (-T) T) (w.toWeightedSobolev q ξ)‖ := by
  have hr := w.contDiff_sqrt_weight.mul hχ
  have h0 (s : ℝ) (hs : s ∉ Ioo (-T) T) : χ s = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hχT h)
  have hr0 (s : ℝ) (hs : s ∉ Ioo (-T) T) : deriv (fun s ↦ √(w.weight s) * χ s) s = 0 :=
    deriv_of_notMem_tsupport fun h ↦ hs (hχT (tsupport_mul_subset_right h))
  obtain ⟨c, hc, h⟩ := w.exists_forall_norm_ambientToLp_le q (T := T)
    (g := fun s ↦ (|deriv (fun s ↦ √(w.weight s) * χ s) s| +
      |√(w.weight s) * χ s| * ‖B s‖) * (√(w.weight s))⁻¹)
    (((hr.continuous_deriv (by simp)).abs.add (hr.continuous.abs.mul hB.continuous.norm)).mul
      (w.contDiff_sqrt_weight.continuous.inv₀ fun s ↦ (w.sqrt_weight_pos s).ne'))
    fun s hs ↦ by simp [hr0 s hs, h0 s hs]
  refine ⟨c, hc, fun ξ ↦ h _ _ ξ fun s ↦ ?_⟩
  rw [w.lineDerivOp_sqrtWeightSMul_smulLeftCLM_apply hB hχ]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans ?_))
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 s)
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc _ (√_)⁻¹,
      inv_mul_cancel_left₀ (w.sqrt_weight_pos s).ne', add_mul, mul_assoc]
    gcongr
    exact (B s).le_opNorm _

/-- The term of the operator family in the `W_u` norm of `χ ξ`, for a smooth `χ` with values in
`[-1, 1]` supported in `(-T, T)`. -/
private theorem exists_forall_norm_weightSMul_lineDerivOp_projApply_smulLeftCLM_le
    (hB : ContDiff ℝ ∞ B) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ s, |χ s| ≤ 1) {T : ℝ}
    (hχT : tsupport χ ⊆ Ioo (-T) T) :
    ∃ c, 0 ≤ c ∧ ∀ ξ : 𝓓ℝ, ‖toLpℝ q (w.weightSMul (∂_{(1 : ℝ)} (w.projApply 𝓜[χ] ξ)))‖ ≤
      ‖toLpℝ q (w.weightSMul (w.projApply (𝓛[hB] ξ)))‖ +
        c * ‖w.windowCLM q (Ioo (-T) T) (w.toWeightedSobolev q ξ)‖ := by
  have hA := hχ.fun_smul w.contDiff_proj
  have h0 (s : ℝ) (hs : s ∉ Ioo (-T) T) : χ s = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hχT h)
  have hA0 (s : ℝ) (hs : s ∉ Ioo (-T) T) : deriv (fun s ↦ χ s • w.proj s) s = 0 :=
    deriv_of_notMem_tsupport fun h ↦ hs (hχT (tsupport_smul_subset_left _ _ h))
  obtain ⟨c, hc, h⟩ := w.exists_forall_norm_ambientToLp_le q (T := T)
    (g := fun s ↦ √(w.weight s) *
      (‖deriv (fun s ↦ χ s • w.proj s) s‖ + ‖χ s • w.proj s‖ * ‖B s‖))
    (w.contDiff_sqrt_weight.continuous.mul ((hA.continuous_deriv (by simp)).norm.add
      (hA.continuous.norm.mul hB.continuous.norm)))
    fun s hs ↦ by simp [hA0 s hs, h0 s hs]
  refine ⟨c, hc, fun ξ ↦ h _ _ ξ fun s ↦ ?_⟩
  rw [weightSMul_apply, weightSMul_apply, w.lineDerivOp_projApply_smulLeftCLM_apply hB hχ, smul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_comm, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 s)
  · have h := (norm_sub_le (deriv (fun s ↦ χ s • w.proj s) s (ξ s))
      ((χ s • w.proj s) (B s (ξ s)))).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
        ((χ s • w.proj s).le_opNorm_of_le ((B s).le_opNorm _)))
    rw [norm_smul, Real.norm_of_nonneg (w.weight_pos s).le]
    refine (mul_le_mul_of_nonneg_left h (w.weight_pos s).le).trans_eq ?_
    linear_combination (-((‖deriv (fun s ↦ χ s • w.proj s) s‖ +
      ‖χ s • w.proj s‖ * ‖B s‖) * ‖ξ s‖)) * w.sq_sqrt_weight s

/-- **The compact piece.** For a smooth `χ` with values in `[-1, 1]` supported in `(-T, T)`, the
`W_u` norm of `χ ξ` is at most the `L_u` norm of `ξ' + B ξ` and a multiple of the restriction of `ξ`
to `(-T, T)`. -/
private theorem exists_forall_norm_toWeightedSobolev_smulLeftCLM_le (hB : ContDiff ℝ ∞ B)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ s, |χ s| ≤ 1) {T : ℝ}
    (hχT : tsupport χ ⊆ Ioo (-T) T) :
    ∃ c, 0 ≤ c ∧ ∀ ξ : 𝓓ℝ, ‖w.toWeightedSobolev q 𝓜[χ] ξ‖ ≤ ‖w.toWeightedLp q (𝓛[hB] ξ)‖ +
      c * ‖w.windowCLM q (Ioo (-T) T) (w.toWeightedSobolev q ξ)‖ := by
  obtain ⟨c₀, hc₀, h₀⟩ := w.exists_forall_norm_ambientToLp_le q hχ.continuous.abs (T := T)
    fun s hs ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hχT h), abs_zero]
  obtain ⟨c₁, hc₁, h₁⟩ :=
    w.exists_forall_norm_lineDerivOp_sqrtWeightSMul_smulLeftCLM_le q hB hχ hχ1 hχT
  obtain ⟨c₂, hc₂, h₂⟩ :=
    w.exists_forall_norm_weightSMul_lineDerivOp_projApply_smulLeftCLM_le q hB hχ hχ1 hχT
  refine ⟨c₀ + c₁ + c₂, by positivity, fun ξ ↦ ?_⟩
  have H₀ := h₀ (w.sqrtWeightSMul 𝓜[χ] ξ) 0 ξ fun s ↦ by
    rw [sqrtWeightSMul_apply, TestFunction.smulLeftCLM_apply_apply hχ, norm_smul, norm_smul,
      Real.norm_of_nonneg (w.sqrt_weight_pos s).le, Real.norm_eq_abs, mul_left_comm]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [map_zero, norm_zero, zero_add] at H₀
  rw [norm_toWeightedSobolev, norm_toWeightedLp, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [weightedSobolevEmbedding_apply_zero, weightedSobolevEmbedding_apply_one,
    weightedSobolevEmbedding_apply_two, weightedLpEmbedding_apply_zero,
    weightedLpEmbedding_apply_one, lineDerivOpCLM_apply]
  linarith [h₁ ξ, h₂ ξ]

/-! ### Splicing -/

/-- **Splicing for test functions.** Estimates for `ξ' + B ξ` near the two ends of the line give an
estimate for all test functions, with an error term on a bounded window. -/
private theorem exists_forall_norm_toWeightedSobolev_le (hB : ContDiff ℝ ∞ B) {b b' C C' : ℝ}
    (hbot : ∀ ξ : 𝓓ℝ, tsupport ξ ⊆ Iio b →
      ‖w.toWeightedSobolev q ξ‖ ≤ C * ‖w.toWeightedLp q (𝓛[hB] ξ)‖)
    (htop : ∀ ξ : 𝓓ℝ, tsupport ξ ⊆ Ioi b' →
      ‖w.toWeightedSobolev q ξ‖ ≤ C' * ‖w.toWeightedLp q (𝓛[hB] ξ)‖) :
    ∃ M T : ℝ, ∀ ξ : 𝓓ℝ, ‖w.toWeightedSobolev q ξ‖ ≤ M * (‖w.toWeightedLp q (𝓛[hB] ξ)‖ +
      ‖w.windowCLM q (Ioo (-T) T) (w.toWeightedSobolev q ξ)‖) := by
  -- the partition of unity `1 = ρ₋ + χ + ρ₊`
  set T₀ := max |b| |b'| + 1
  have hT₀ : 1 ≤ T₀ := le_add_of_nonneg_left ((abs_nonneg b).trans (le_max_left _ _))
  obtain ⟨χ, hχ, hχr, hχ1, -, hχT⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_contDiff_cutoff
    (isOpen_Ioo (a := -(T₀ + 1)) (b := T₀ + 1)) (Icc_subset_Ioo (by linarith) (by linarith))
  have hχ01 (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 := hχr (mem_range_self s)
  obtain ⟨ρ, ρ', hρ, hρ', hsum, hρ1, hρ'1, hρT, hρ'T, hρ0, hρ'0⟩ :=
    exists_contDiff_add_add_finset_sum_eq_one (Finset.univ : Finset Unit) (fun _ ↦ χ) (fun _ ↦ hχ)
      (fun _ s ↦ (hχ01 s).1) (fun s ↦ by simpa using (hχ01 s).2) hT₀ (lt_add_one T₀)
      (fun s hs ↦ by simpa using interior_subset (hχ1 hs)) fun _ ↦ hχT
  have hρb : tsupport ρ ⊆ Iio b :=
    (closure_minimal (fun s hs ↦ (not_le.1 fun h ↦ Function.mem_support.1 hs (hρ0 s h)).le)
      isClosed_Iic).trans fun s (hs : s ≤ -T₀) ↦ mem_Iio.2
        (by linarith [neg_abs_le b, le_max_left |b| |b'|])
  have hρb' : tsupport ρ' ⊆ Ioi b' :=
    (closure_minimal (fun s hs ↦ (not_le.1 fun h ↦ Function.mem_support.1 hs (hρ'0 s h)).le)
      isClosed_Ici).trans fun s (hs : T₀ ≤ s) ↦ mem_Ioi.2
        (by linarith [le_abs_self b', le_max_right |b| |b'|])
  -- the estimates of the three pieces
  obtain ⟨c, hc, h⟩ := w.exists_forall_norm_toWeightedLp_smulLeftCLM_le q hB hρ hρ1 hρT
  obtain ⟨c', hc', h'⟩ := w.exists_forall_norm_toWeightedLp_smulLeftCLM_le q hB hρ' hρ'1 hρ'T
  obtain ⟨c₀, hc₀, h₀⟩ := w.exists_forall_norm_toWeightedSobolev_smulLeftCLM_le q hB hχ
    (fun s ↦ abs_le.2 ⟨by linarith [(hχ01 s).1], (hχ01 s).2⟩) hχT
  refine ⟨|C| * (1 + c) + (1 + c₀) + |C'| * (1 + c'), T₀ + 1, fun ξ ↦ ?_⟩
  have hξ : ξ = 𝓜[ρ] ξ + 𝓜[χ] ξ + 𝓜[ρ'] ξ := by
    ext s
    simp only [IsAddApply.add_apply, TestFunction.smulLeftCLM_apply_apply hρ,
      TestFunction.smulLeftCLM_apply_apply hρ', TestFunction.smulLeftCLM_apply_apply hχ,
      ← add_smul]
    rw [show ρ s + χ s + ρ' s = 1 by simpa [add_right_comm] using hsum s, one_smul]
  have H := (hbot _ ((TestFunction.tsupport_smulLeftCLM_subset ρ ξ).trans
    (inter_subset_left.trans hρb))).trans
      (mul_le_mul (le_abs_self C) (h ξ) (norm_nonneg _) (abs_nonneg C))
  have H' := (htop _ ((TestFunction.tsupport_smulLeftCLM_subset ρ' ξ).trans
    (inter_subset_left.trans hρb'))).trans
      (mul_le_mul (le_abs_self C') (h' ξ) (norm_nonneg _) (abs_nonneg C'))
  have hsplit : ‖w.toWeightedSobolev q ξ‖ ≤ ‖w.toWeightedSobolev q 𝓜[ρ] ξ‖ +
      ‖w.toWeightedSobolev q 𝓜[χ] ξ‖ + ‖w.toWeightedSobolev q 𝓜[ρ'] ξ‖ := by
    conv_lhs => rw [hξ, map_add, map_add]
    exact norm_add₃_le
  refine (hsplit.trans (add_le_add_three H (h₀ ξ) H')).trans ?_
  have hN := norm_nonneg (w.toWeightedLp q (𝓛[hB] ξ))
  have hK := norm_nonneg (w.windowCLM q (Ioo (-(T₀ + 1)) (T₀ + 1)) (w.toWeightedSobolev q ξ))
  have hC := abs_nonneg C
  have hC' := abs_nonneg C'
  nlinarith [mul_nonneg hC hK, mul_nonneg hC' hK, mul_nonneg (mul_nonneg hC hc) hN,
    mul_nonneg (mul_nonneg hC' hc') hN, mul_nonneg hc₀ hN]

/-- **Splicing the estimates near the two ends.** Let `D : W_u → L_u` be a continuous linear map
given by `ξ ↦ ξ' + B ξ` on test functions, for a smooth family `B` of operators, such as the
linearized operator `TauCeti.DegenerateEndWeight.linearizedCLM`. If `‖ξ‖_{W_u} ≤ C ‖D ξ‖_{L_u}` for
the test functions supported in `(-∞, b)` and `‖ξ‖_{W_u} ≤ C' ‖D ξ‖_{L_u}` for those supported in
`(b', ∞)`, then for some `M` and `T`

`‖x‖_{W_u} ≤ M (‖D x‖_{L_u} + ‖σ^{1/2} x‖_{L^q((-T, T))})`

for every `x` in `W_u`. -/
theorem exists_forall_norm_le_mul_norm_add_norm_windowCLM (hB : ContDiff ℝ ∞ B)
    {D : w.weightedSobolev q →L[ℝ] w.weightedLp q}
    (hD : ∀ ξ, D (w.toWeightedSobolev q ξ) = w.toWeightedLp q (𝓛[hB] ξ)) {b b' C C' : ℝ}
    (hbot : ∀ ξ : 𝓓ℝ, tsupport ξ ⊆ Iio b →
      ‖w.toWeightedSobolev q ξ‖ ≤ C * ‖w.toWeightedLp q (𝓛[hB] ξ)‖)
    (htop : ∀ ξ : 𝓓ℝ, tsupport ξ ⊆ Ioi b' →
      ‖w.toWeightedSobolev q ξ‖ ≤ C' * ‖w.toWeightedLp q (𝓛[hB] ξ)‖) :
    ∃ M T : ℝ, ∀ x, ‖x‖ ≤ M * (‖D x‖ + ‖w.windowCLM q (Ioo (-T) T) x‖) := by
  obtain ⟨M, T, h⟩ := w.exists_forall_norm_toWeightedSobolev_le q hB hbot htop
  refine ⟨M, T, fun x ↦ (w.denseRange_toWeightedSobolev q).induction_on x ?_ fun ξ ↦ ?_⟩
  · exact isClosed_le continuous_norm (by fun_prop)
  · rw [hD]
    exact h ξ

end DegenerateEndWeight

end TauCeti
