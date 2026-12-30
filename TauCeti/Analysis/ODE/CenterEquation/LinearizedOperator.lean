/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.RankOne
public import TauCeti.Analysis.ODE.CenterEquation.SobolevSection
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.ODE.CenterEquation.LpSection
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The linearized operator of a degenerate end

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` with a degenerate end at
`+∞`, with the weight `σ` and the longitudinal projections `Π_L(s)` onto the velocity `u_s(s)` of
`TauCeti.DegenerateEndWeight.ofVelocity`. The linearized operator along `u` is `ξ ↦ ξ' + B ξ`,
where `B(s)` is the linearization of the gradient at `u(s)`. Its derivative part `∂_s` is bounded
from `W_u` to `L_u` (`TauCeti.DegenerateEndWeight.derivCLM`). This file adds its zeroth-order
part `ξ ↦ B ξ` and the whole operator `∂_s + B : W_u → L_u`.

As in `TauCeti.DegenerateEndWeight.derivCLM`, sections are maps from the line into the fixed space
`E`, and the zeroth-order term is a smooth family `B : ℝ → (E →L[ℝ] E)` of bounded operators on `E`.

The norm of `L_u` weights `B ξ` by `σ^{1/2}` and its longitudinal part `Π_L B ξ` by `σ`. The first
term costs `‖B‖`. The second is controlled by `σ^{1/2} ξ` when `σ ‖Π_L B‖ ≤ K σ^{1/2}`. For a
general bounded family, such as the identity, this bound fails along the tail, where `σ` grows
like `s²`. So the abstract statement asks for both bounds: if `‖B s‖ ≤ K` and
`σ ‖P B‖ ≤ K σ^{1/2}` for the operator family `P` of the weight, then `‖B ξ‖_{L_u} ≤ 2 K ‖ξ‖_{W_u}`
(`TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding_bilinLeftCLM_le`). The zeroth-order part
then extends to a continuous operator `TauCeti.DegenerateEndWeight.pointwiseCLM` from `W_u` to
`L_u`, and `∂_s + B` is `TauCeti.DegenerateEndWeight.linearizedCLM`.

Along a gradient trajectory the second bound comes from the trajectory itself. The linearization
`B(s)` is symmetric, and differentiating the flow equation shows that the velocity `v = u_s`
solves the linearized equation, `v' + B v = 0`. For a symmetric operator `T`, the composite of the
projection onto `ℝ ∙ v` with `T` has norm `‖T v‖ / ‖v‖`
(`LinearMap.IsSymmetric.norm_starProjection_singleton_comp`). So `‖Π_L B‖ = ‖v'‖ / ‖v‖`, the
relative velocity. Under the fold estimates `s⁻² = O(‖v s‖)` and `v' = O(s⁻³)` this is `O(s⁻¹)`, and
with `v' = O(v)` at `-∞`, `σ ‖Π_L B‖ ≤ K σ^{1/2}` on the whole line
(`TauCeti.exists_forall_tailWeight_mul_norm_starProjection_comp_le`). When `B` is bounded,
`v' = -B v = O(v)` holds automatically. Hence the linearized operator along a degenerate tail is
bounded from `W_u` to `L_u`
(`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_add_le_ofVelocity`,
`TauCeti.DegenerateEndWeight.linearizedCLM_toWeightedSobolev_ofVelocity`).

## Main definitions

* `TauCeti.DegenerateEndWeight.pointwiseCLM`: the zeroth-order operator `ξ ↦ B ξ` from `W_u` to
  `L_u`.
* `TauCeti.DegenerateEndWeight.linearizedCLM`: the linearized operator `∂_s + B : W_u → L_u`.

## Main results

* `TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding_bilinLeftCLM_le`: the zeroth-order term is
  bounded from `W_u` to `L_u`, with `TauCeti.DegenerateEndWeight.pointwiseCLM_toWeightedSobolev`
  and `TauCeti.DegenerateEndWeight.opNorm_pointwiseCLM_le` for its extension.
* `TauCeti.DegenerateEndWeight.linearizedCLM_toWeightedSobolev`,
  `TauCeti.DegenerateEndWeight.opNorm_linearizedCLM_le`: the same for `∂_s + B`.
* `TauCeti.DegenerateEndWeight.coeFn_pointwiseCLM_apply_zero`,
  `TauCeti.DegenerateEndWeight.intervalIntegral_inv_sqrt_weight_smul_linearizedCLM`: on the
  continuous sections of the elements of `W_u`, the zeroth-order operator acts pointwise and
  `∂_s + B` is the weak derivative plus `B`.
* `TauCeti.DegenerateEndWeight.eq_zero_iff_forall_hasDerivAt_evalCLM`: an equation in `L_u` whose
  weak form is `x' + g = 0`, with `g` continuous, is this differential equation for the section
  of `x`.
* `TauCeti.exists_forall_tailWeight_mul_norm_starProjection_comp_le`: the longitudinal part of a
  symmetric family solved by the velocity is controlled by the tail weight.
* `TauCeti.DegenerateEndWeight.exists_bound_of_forall_le`: the hypotheses of the general
  statements on `∂_s + B` hold with one constant once each holds with some constant.
* `TauCeti.DegenerateEndWeight.exists_bound_ofVelocity_of_apply_eq_neg_deriv`: the hypotheses of the
  general statements on `∂_s + B` hold along a degenerate tail.
* `TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_add_le_ofVelocity`,
  `TauCeti.DegenerateEndWeight.linearizedCLM_toWeightedSobolev_ofVelocity`: the linearized
  operator along a degenerate tail is bounded from `W_u` to `L_u`.
* `TauCeti.DegenerateEndWeight.intervalIntegral_inv_sqrt_weight_smul_linearizedCLM_ofVelocity`: it
  is the weak derivative plus `B` on the sections of the elements of `W_u`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv
open scoped ENNReal ContDiff

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)] {B : ℝ → E →L[ℝ] E}

/-- The first component `σ^{1/2} ξ` of the embedding into `W_u` is bounded by the norm of `W_u`. -/
private theorem norm_ambientToLp_sqrtWeightSMul_le (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    ‖TestFunction.ambientToLp ℝ q (volume : Measure ℝ) (w.sqrtWeightSMul ξ)‖ ≤
      ‖w.weightedSobolevEmbedding q ξ‖ := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three, weightedSobolevEmbedding_apply_zero]
  linarith [norm_nonneg (w.weightedSobolevEmbedding q ξ 1),
    norm_nonneg (w.weightedSobolevEmbedding q ξ 2)]

/-- **The zeroth-order term is bounded from `W_u` to `L_u`.** Let `B` be a smooth family of
operators with `‖B s‖ ≤ K`, whose composite with the operator family `P` of the weight satisfies
`σ ‖P B‖ ≤ K σ^{1/2}`. Then `‖B ξ‖_{L_u} ≤ 2 K ‖ξ‖_{W_u}` for every test function `ξ`. -/
theorem norm_weightedLpEmbedding_bilinLeftCLM_le (hB : ContDiff ℝ ∞ B) {K : ℝ}
    (hBK : ∀ s, ‖B s‖ ≤ K) (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s))
    (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    ‖w.weightedLpEmbedding q (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)‖ ≤
      2 * K * ‖w.weightedSobolevEmbedding q ξ‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hBK 0)
  -- both components of `B ξ` in `L_u` are bounded by `K σ^{1/2} ‖ξ‖`
  have ha : ‖TestFunction.ambientToLp ℝ q (volume : Measure ℝ)
      (w.sqrtWeightSMul (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ))‖ ≤
        K * ‖TestFunction.ambientToLp ℝ q (volume : Measure ℝ) (w.sqrtWeightSMul ξ)‖ :=
    TestFunction.norm_ambientToLp_le_mul fun s ↦ by
      simp only [sqrtWeightSMul_apply, TestFunction.bilinLeftCLM_apply,
        ContinuousLinearMap.apply_apply, norm_smul, Real.norm_of_nonneg (w.sqrt_weight_pos s).le]
      calc √(w.weight s) * ‖B s (ξ s)‖ ≤ √(w.weight s) * (K * ‖ξ s‖) := by
            gcongr
            exact (B s).le_of_opNorm_le (hBK s) _
        _ = K * (√(w.weight s) * ‖ξ s‖) := by ring
  have hb : ‖TestFunction.ambientToLp ℝ q (volume : Measure ℝ) (w.weightSMul
      (w.projApply (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)))‖ ≤
        K * ‖TestFunction.ambientToLp ℝ q (volume : Measure ℝ) (w.sqrtWeightSMul ξ)‖ :=
    TestFunction.norm_ambientToLp_le_mul fun s ↦ by
      simp only [weightSMul_apply, projApply_apply, TestFunction.bilinLeftCLM_apply,
        ContinuousLinearMap.apply_apply, sqrtWeightSMul_apply, norm_smul,
        Real.norm_of_nonneg (w.weight_pos s).le, Real.norm_of_nonneg (w.sqrt_weight_pos s).le]
      calc w.weight s * ‖w.proj s (B s (ξ s))‖
          ≤ w.weight s * ‖w.proj s ∘L B s‖ * ‖ξ s‖ := by
            rw [mul_assoc, ← ContinuousLinearMap.comp_apply]
            exact mul_le_mul_of_nonneg_left ((w.proj s ∘L B s).le_opNorm _) (w.weight_pos s).le
        _ ≤ K * √(w.weight s) * ‖ξ s‖ := mul_le_mul_of_nonneg_right (hPB s) (norm_nonneg _)
        _ = K * (√(w.weight s) * ‖ξ s‖) := mul_assoc _ _ _
  have h₀ := w.norm_ambientToLp_sqrtWeightSMul_le q ξ
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, weightedLpEmbedding_apply_zero,
    weightedLpEmbedding_apply_one]
  linarith [mul_le_mul_of_nonneg_left h₀ hK]

/-- The bound of `TauCeti.DegenerateEndWeight.norm_weightedLpEmbedding_bilinLeftCLM_le`, read in
`W_u` and `L_u`. -/
private theorem norm_toWeightedLp_bilinLeftCLM_le (hB : ContDiff ℝ ∞ B) {K : ℝ}
    (hBK : ∀ s, ‖B s‖ ≤ K) (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s))
    (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    ‖(w.toWeightedLp q ∘ₗ
        (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB).toLinearMap) ξ‖ ≤
      2 * K * ‖w.toWeightedSobolev q ξ‖ := by
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, norm_toWeightedLp, norm_toWeightedSobolev]
  exact w.norm_weightedLpEmbedding_bilinLeftCLM_le q hB hBK hPB ξ

/-- **One constant for the bounds of the linearized operator.** If the weight data varies slowly
with constant `K₂`, `‖B s‖ ≤ K` and `σ ‖P B‖ ≤ K₁ σ^{1/2}`, then these bounds, the hypotheses of the
general statements on `TauCeti.DegenerateEndWeight.linearizedCLM`, hold with one constant. -/
theorem exists_bound_of_forall_le {K K₁ K₂ : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K₂ * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K₂ * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K₁ * √(w.weight s)) :
    ∃ K', (∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K' * √(w.weight s)) ∧
      (∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K' * √(w.weight s)) ∧ (∀ s, ‖B s‖ ≤ K') ∧
      ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K' * √(w.weight s) := by
  have hmul (s : ℝ) {k : ℝ} (h : k ≤ max K (max K₁ K₂)) :
      k * √(w.weight s) ≤ max K (max K₁ K₂) * √(w.weight s) :=
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  exact ⟨max K (max K₁ K₂), fun s ↦ (hρ s).trans (hmul s (by simp)),
    fun s ↦ (hP s).trans (hmul s (by simp)), fun s ↦ (hBK s).trans (le_max_left _ _),
    fun s ↦ (hPB s).trans (hmul s (by simp))⟩

variable [CompleteSpace E]

/-- **The zeroth-order operator `B : W_u → L_u`**, the continuous extension to `W_u` of the
pointwise application `ξ ↦ B ξ` of a smooth family of operators to test functions. When `B` is
bounded and its composite with the operator family of the weight is small, it is characterized by
its values on test functions (`TauCeti.DegenerateEndWeight.pointwiseCLM_toWeightedSobolev`) and
bounded (`TauCeti.DegenerateEndWeight.opNorm_pointwiseCLM_le`). -/
def pointwiseCLM (hB : ContDiff ℝ ∞ B) : w.weightedSobolev q →L[ℝ] w.weightedLp q :=
  (w.toWeightedLp q ∘ₗ
    (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB).toLinearMap).extendOfNorm
    (w.toWeightedSobolev q)

/-- On a test function, the zeroth-order operator `B : W_u → L_u` is the pointwise application of
`B`. -/
theorem pointwiseCLM_toWeightedSobolev (hB : ContDiff ℝ ∞ B) {K : ℝ} (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    w.pointwiseCLM q hB (w.toWeightedSobolev q ξ) =
      w.toWeightedLp q (TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) :=
  LinearMap.extendOfNorm_eq (w.denseRange_toWeightedSobolev q)
    ⟨2 * K, w.norm_toWeightedLp_bilinLeftCLM_le q hB hBK hPB⟩ ξ

/-- The zeroth-order operator `B : W_u → L_u` has operator norm at most `2 K`. -/
theorem opNorm_pointwiseCLM_le (hB : ContDiff ℝ ∞ B) {K : ℝ} (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    ‖w.pointwiseCLM q hB‖ ≤ 2 * K :=
  LinearMap.opNorm_extendOfNorm_le (w.denseRange_toWeightedSobolev q)
    (by linarith [(norm_nonneg _).trans (hBK 0)])
    (w.norm_toWeightedLp_bilinLeftCLM_le q hB hBK hPB)

/-- **The linearized operator `∂_s + B : W_u → L_u`**, the sum of the derivative
`TauCeti.DegenerateEndWeight.derivCLM` and the zeroth-order operator
`TauCeti.DegenerateEndWeight.pointwiseCLM` of a smooth family of operators `B`. -/
def linearizedCLM (hB : ContDiff ℝ ∞ B) : w.weightedSobolev q →L[ℝ] w.weightedLp q :=
  w.derivCLM q + w.pointwiseCLM q hB

/-- The linearized operator `∂_s + B : W_u → L_u` is the sum of the derivative and the
zeroth-order operator. -/
theorem linearizedCLM_eq_add (hB : ContDiff ℝ ∞ B) :
    w.linearizedCLM q hB = w.derivCLM q + w.pointwiseCLM q hB :=
  (rfl)

/-- On a test function, the linearized operator `∂_s + B : W_u → L_u` is `ξ' + B ξ`, as soon as
the weight and the operator family of the weight vary slowly, `B` is bounded and its composite
with the operator family of the weight is small. -/
theorem linearizedCLM_toWeightedSobolev (hB : ContDiff ℝ ∞ B) {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    w.linearizedCLM q hB (w.toWeightedSobolev q ξ) = w.toWeightedLp q
      (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ) := by
  rw [linearizedCLM_eq_add, add_apply, w.derivCLM_toWeightedSobolev q hρ hP,
    w.pointwiseCLM_toWeightedSobolev q hB hBK hPB, map_add, lineDerivOpCLM_apply]

/-- The linearized operator `∂_s + B : W_u → L_u` has operator norm at most `1 + 4 K`. -/
theorem opNorm_linearizedCLM_le (hB : ContDiff ℝ ∞ B) {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    ‖w.linearizedCLM q hB‖ ≤ 1 + 4 * K := by
  rw [linearizedCLM_eq_add]
  linarith [norm_add_le (w.derivCLM q) (w.pointwiseCLM q hB), w.opNorm_derivCLM_le q hρ hP,
    w.opNorm_pointwiseCLM_le q hB hBK hPB]

/-! ### The linearized operator on sections -/

omit [CompleteSpace E] in
/-- A class in `L^q`, divided by the continuous positive function `σ^{1/2}`, is locally
integrable. -/
theorem locallyIntegrable_inv_sqrt_weight_smul (g : Lp E q (volume : Measure ℝ)) :
    LocallyIntegrable (fun s ↦ (√(w.weight s))⁻¹ • g s) volume :=
  ((Lp.memLp g).locallyIntegrable Fact.out).continuous_smul
    (w.contDiff_sqrt_weight.continuous.inv₀ fun s ↦ (w.sqrt_weight_pos s).ne')

omit [CompleteSpace E] in
/-- A class in `L^q`, divided by the continuous positive function `σ^{1/2}`, is integrable on
bounded intervals. -/
theorem intervalIntegrable_inv_sqrt_weight_smul (g : Lp E q (volume : Measure ℝ))
    (a b : ℝ) : IntervalIntegrable (fun s ↦ (√(w.weight s))⁻¹ • g s) volume a b :=
  ((w.locallyIntegrable_inv_sqrt_weight_smul q g).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

/-- **The zeroth-order operator `B : W_u → L_u` acts pointwise on sections**: the first component of
`B x` is the class of `σ^{1/2} B x`. -/
theorem coeFn_pointwiseCLM_apply_zero (hB : ContDiff ℝ ∞ B) {K : ℝ} (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) (x : w.weightedSobolev q) :
    (w.pointwiseCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 =ᵐ[volume]
      fun s ↦ √(w.weight s) • B s (w.evalCLM q s x) := by
  rw [← weightedLpComponent_apply, ← ContinuousLinearMap.comp_apply]
  refine w.coeFn_apply_eq_of_forall_toWeightedSobolev q _ (S := fun s ↦ √(w.weight s) • B s)
    (fun ξ ↦ ?_) x
  rw [ContinuousLinearMap.comp_apply, w.pointwiseCLM_toWeightedSobolev q hB hBK hPB,
    weightedLpComponent_zero_toWeightedLp]
  refine (TestFunction.coeFn_ambientToLp _).trans (.of_eq (funext fun s ↦ ?_))
  simp

/-- **The linearized operator `∂_s + B : W_u → L_u` in weak form.** The first component of
`(∂_s + B) x`, divided by `σ^{1/2}`, integrates to the increment of the section of `x` plus the
integral of `B x`. -/
theorem intervalIntegral_inv_sqrt_weight_smul_linearizedCLM (hB : ContDiff ℝ ∞ B) {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) (x : w.weightedSobolev q)
    (a b : ℝ) :
    ∫ s in a..b, (√(w.weight s))⁻¹ •
      (w.linearizedCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x) := by
  rw [← w.intervalIntegral_inv_sqrt_weight_smul_derivCLM q hρ hP, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add
        ((w.derivCLM q x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0)
        ((w.pointwiseCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0),
      w.coeFn_pointwiseCLM_apply_zero q hB hBK hPB x] with s h₁ h₂ _
    rw [linearizedCLM_eq_add, add_apply, Submodule.coe_add, PiLp.add_apply, h₁]
    simp only [Pi.add_apply, h₂, smul_add, smul_smul, inv_mul_cancel₀ (w.sqrt_weight_pos s).ne',
      one_smul]
  · exact w.intervalIntegrable_inv_sqrt_weight_smul q _ a b
  · exact (hB.continuous.clm_apply (w.continuous_evalCLM_apply q x)).intervalIntegrable a b

/-- **From the weak form to the differential equation.** Let `x` be an element of `W_u`, `g` a
continuous function and `y` an element of `L_u` whose first component, divided by `σ^{1/2}`, is
`x' + g` in weak form: it integrates to the increment of the section of `x` plus the integral of
`g`. Then `y = 0` exactly when the section of `x` is differentiable with derivative `-g`. -/
theorem eq_zero_iff_forall_hasDerivAt_evalCLM {x : w.weightedSobolev q} {y : w.weightedLp q}
    {g : ℝ → E} (hg : Continuous g)
    (hy : ∀ a b : ℝ, ∫ s in a..b, (√(w.weight s))⁻¹ •
      (y : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, g s) :
    y = 0 ↔ ∀ s, HasDerivAt (fun s ↦ w.evalCLM q s x) (-g s) s := by
  constructor
  · intro h s
    -- the section is a primitive of the continuous function `-g`
    have hx : (fun s ↦ w.evalCLM q s x) = fun t ↦ w.evalCLM q 0 x - ∫ s in (0 : ℝ)..t, g s :=
      funext fun t ↦ by
        have h0 := hy 0 t
        simp only [h, ZeroMemClass.coe_zero, PiLp.zero_apply, AEEqFun.coeFn_zero_eq, smul_zero,
          intervalIntegral.integral_zero] at h0
        rw [eq_sub_iff_add_eq, ← sub_eq_zero, h0]
        abel
    rw [hx]
    exact (hg.integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub _
  · intro h
    refine w.ext_apply_zero (Lp.ext ?_)
    -- all interval integrals of the first component, divided by `σ^{1/2}`, vanish
    have hz := (w.locallyIntegrable_inv_sqrt_weight_smul q
      _).ae_eq_zero_of_forall_intervalIntegral_eq_zero fun a b ↦ by
      refine (hy a b).trans ?_
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
        (hg.neg.intervalIntegrable a b), intervalIntegral.integral_neg, neg_add_cancel]
    filter_upwards [hz, Lp.coeFn_zero E q volume] with s hs hs₀
    exact ((smul_eq_zero.1 hs).resolve_left (inv_ne_zero (w.sqrt_weight_pos s).ne')).trans hs₀.symm

end DegenerateEndWeight

/-! ### The zeroth-order term along a degenerate tail -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ → E}
  {B : ℝ → E →L[ℝ] E} {c a K : ℝ}

/-- **The longitudinal part of the linearization along a degenerate tail is controlled by the tail
weight.** Let `γ = u_s` be `C¹` and never vanish, with the fold estimates `s⁻² = O(‖γ s‖)` and
`γ' = O(s⁻³)` as `s → ∞`, and `γ' = O(γ)` as `s → -∞`. Let `B` be a family of symmetric
operators that the velocity solves, `γ' + B γ = 0`, as the linearization of a gradient flow along
its trajectory. Then the projection `Π_L(s)` onto `ℝ ∙ γ s` satisfies `σ ‖Π_L B‖ ≤ K σ^{1/2}` on
the whole line for the tail weight `σ = TauCeti.tailWeight γ c a` and some constant `K`. -/
theorem exists_forall_tailWeight_mul_norm_starProjection_comp_le (hγ : ContDiff ℝ 1 γ)
    (hne : ∀ s, γ s ≠ 0) (hc : 0 < c) (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBγ : ∀ s, B s (γ s) = -deriv γ s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv γ =O[atBot] γ) :
    ∃ K, ∀ s, tailWeight γ c a s * ‖(ℝ ∙ γ s).starProjection ∘L B s‖ ≤
      K * √(tailWeight γ c a s) := by
  obtain ⟨K, hK⟩ :=
    exists_forall_tailWeight_mul_norm_deriv_div_norm_le (a := a) hγ hne hc hfold hfold' hbot
  refine ⟨K, fun s ↦ ?_⟩
  rw [(hB s).norm_starProjection_singleton_comp, hBγ, norm_neg]
  exact hK s

namespace DegenerateEndWeight

variable {v : ℝ → E} (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The bounds for the linearized operator along a degenerate tail.** Let the velocity `v = u_s`
of a trajectory be smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and
`v' = O(s⁻³)` at `+∞`, and let `B` be a bounded family of symmetric operators that the velocity
solves, `v' + B v = 0`. Then the weight data of the trajectory varies slowly, `B` is bounded and its
longitudinal part is small, all with one constant. These are the hypotheses of the general
statements on `TauCeti.DegenerateEndWeight.linearizedCLM`, such as
`TauCeti.DegenerateEndWeight.linearizedCLM_toWeightedSobolev`. -/
theorem exists_bound_ofVelocity_of_apply_eq_neg_deriv (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    let w := ofVelocity v c a hv hne hc
    ∃ K', (∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K' * √(w.weight s)) ∧
      (∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K' * √(w.weight s)) ∧ (∀ s, ‖B s‖ ≤ K') ∧
      ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K' * √(w.weight s) := by
  intro w
  have hbot : deriv v =O[atBot] v :=
    deriv_isBigO_of_apply_eq_neg_deriv (.of_forall hBK) (.of_forall hBv)
  obtain ⟨K₁, hK₁⟩ := exists_forall_tailWeight_mul_norm_starProjection_comp_le (a := a)
    (hv.of_le (by simp)) hne hc hB hBv hfold hfold' hbot
  obtain ⟨K₂, hρ, hP⟩ := exists_bound_ofVelocity (a := a) hv hne hc hfold hfold' hbot
  exact w.exists_bound_of_forall_le hρ hP hBK fun s ↦ by
    simpa only [w, ofVelocity_weight, ofVelocity_proj] using hK₁ s

/-- **The linearized operator is bounded from `W_u` to `L_u` along a degenerate tail.** Let the
velocity `v = u_s` of a trajectory be smooth and never vanish, with the fold estimates
`s⁻² = O(‖v s‖)` and `v' = O(s⁻³)` at `+∞`. Let `B` be a smooth bounded family of symmetric
operators that the velocity solves, `v' + B v = 0`. Then for the tail weight and the longitudinal
projections, `‖ξ' + B ξ‖_{L_u} ≤ C ‖ξ‖_{W_u}` for every test function `ξ`. -/
theorem exists_norm_weightedLpEmbedding_lineDerivOp_add_le_ofVelocity
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hBs : ContDiff ℝ ∞ B)
    (hBK : ∀ s, ‖B s‖ ≤ K) (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ C, ∀ ξ, ‖(ofVelocity v c a hv hne hc).weightedLpEmbedding q
        (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hBs ξ)‖ ≤
      C * ‖(ofVelocity v c a hv hne hc).weightedSobolevEmbedding q ξ‖ := by
  obtain ⟨K', hρ, hP, hBK', hPB⟩ :=
    exists_bound_ofVelocity_of_apply_eq_neg_deriv (a := a) hv hne hc hBK hB hBv hfold hfold'
  refine ⟨1 + 2 * K' + 2 * K', fun ξ ↦ ?_⟩
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((ofVelocity v c a hv hne hc).norm_weightedLpEmbedding_lineDerivOp_le q hρ hP ξ)
    ((ofVelocity v c a hv hne hc).norm_weightedLpEmbedding_bilinLeftCLM_le q hBs hBK' hPB ξ))

/-- **The linearized operator `∂_s + B : W_u → L_u` on test functions along a degenerate tail.**
Under the hypotheses of
`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_add_le_ofVelocity`,
the operator `TauCeti.DegenerateEndWeight.linearizedCLM` is `ξ ↦ ξ' + B ξ` on test functions. -/
theorem linearizedCLM_toWeightedSobolev_ofVelocity [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hBs : ContDiff ℝ ∞ B) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    (ofVelocity v c a hv hne hc).linearizedCLM q hBs
        ((ofVelocity v c a hv hne hc).toWeightedSobolev q ξ) =
      (ofVelocity v c a hv hne hc).toWeightedLp q
        (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hBs ξ) := by
  obtain ⟨K', hρ, hP, hBK', hPB⟩ :=
    exists_bound_ofVelocity_of_apply_eq_neg_deriv (a := a) hv hne hc hBK hB hBv hfold hfold'
  exact (ofVelocity v c a hv hne hc).linearizedCLM_toWeightedSobolev q hBs hρ hP hBK' hPB ξ

/-- **The linearized operator `∂_s + B : W_u → L_u` in weak form along a degenerate tail.** Under
the hypotheses of
`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_add_le_ofVelocity`, the
first component of `(∂_s + B) x`, divided by `σ^{1/2}`, integrates to the increment of the section
of `x` plus the integral of `B x`. -/
theorem intervalIntegral_inv_sqrt_weight_smul_linearizedCLM_ofVelocity [CompleteSpace E]
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hBs : ContDiff ℝ ∞ B)
    (hBK : ∀ s, ‖B s‖ ≤ K) (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (x : (ofVelocity v c a hv hne hc).weightedSobolev q) (b b' : ℝ) :
    ∫ s in b..b', (√((ofVelocity v c a hv hne hc).weight s))⁻¹ •
      ((ofVelocity v c a hv hne hc).linearizedCLM q hBs x :
        PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
      (ofVelocity v c a hv hne hc).evalCLM q b' x - (ofVelocity v c a hv hne hc).evalCLM q b x +
        ∫ s in b..b', B s ((ofVelocity v c a hv hne hc).evalCLM q s x) := by
  obtain ⟨K', hρ, hP, hBK', hPB⟩ :=
    exists_bound_ofVelocity_of_apply_eq_neg_deriv (a := a) hv hne hc hBK hB hBv hfold hfold'
  exact (ofVelocity v c a hv hne hc).intervalIntegral_inv_sqrt_weight_smul_linearizedCLM q hBs hρ
    hP hBK' hPB x b b'

end DegenerateEndWeight

end TauCeti
