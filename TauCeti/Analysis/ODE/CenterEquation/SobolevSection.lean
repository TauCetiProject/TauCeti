/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.WeightedSpace

import TauCeti.Analysis.Sobolev.Morrey.Line
import TauCeti.MeasureTheory.Function.Lp.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Lp.Integral.IntervalIntegral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Sections of the weighted space of a degenerate end

The weighted space `W_u` of a degenerate end (`TauCeti.DegenerateEndWeight.weightedSobolev`) is the
completion of the compactly supported smooth sections `ξ : ℝ → E` in the norm

`‖ξ‖_{W_u} = ‖σ^{1/2} ξ‖_{L^q} + ‖(σ^{1/2} ξ)'‖_{L^q} + ‖σ (P ξ)'‖_{L^q}`,

realized as a closed subspace of a sum of three copies of `L^q(ℝ, E)`. For `E` complete, this file
identifies its elements with continuous sections of `E`: nonlinear maps, which cannot be extended
from test functions by linearity, act on `W_u` through these sections.

By the supremum bound `σ(s)^{1/2} ‖ξ(s)‖ ≤ ‖ξ‖_{W_u}` for test functions
(`TauCeti.DegenerateEndWeight.sqrt_weight_mul_norm_le_norm_toWeightedSobolev`), evaluation at `s`
extends to a continuous linear map `TauCeti.DegenerateEndWeight.evalCLM` from `W_u` to `E`. The
section `s ↦ x(s)` of an element `x` of `W_u` is its value under these maps.

## Main definitions

* `TauCeti.DegenerateEndWeight.evalCLM`: the evaluation `x ↦ x(s)` on `W_u`.

## Main results

* `TauCeti.DegenerateEndWeight.sqrt_weight_mul_norm_evalCLM_le`: the supremum bound
  `σ(s)^{1/2} ‖x(s)‖ ≤ ‖x‖_{W_u}`.
* `TauCeti.DegenerateEndWeight.norm_evalCLM_le_inv_sqrt_mul`,
  `TauCeti.DegenerateEndWeight.norm_evalCLM_le_of_norm_le`: if `σ ≥ σ₀ > 0`, then
  `‖x(s)‖ ≤ σ₀^{-1/2} ‖x‖_{W_u}`, so the ball of radius `σ₀^{1/2} r` of `W_u` consists of sections
  with values in the ball of radius `r`.
* `TauCeti.DegenerateEndWeight.isBigO_evalCLM_one`,
  `TauCeti.DegenerateEndWeight.isBigO_evalCLM_one_of_eventuallyEq`,
  `TauCeti.DegenerateEndWeight.isBigO_evalCLM_one_atBot_ofVelocity`,
  `TauCeti.DegenerateEndWeight.isBigO_evalCLM_one_atTop_ofVelocity`: a section is bounded along a
  filter where the weight is bounded below, such as one where the weight is `‖v‖⁻¹` for a bounded
  `v`, hence at both ends for the weight of a degenerate tail whose velocity is bounded at `+∞`.
* `TauCeti.DegenerateEndWeight.continuous_evalCLM_apply`: the section of an element of `W_u` is
  continuous.
* `TauCeti.DegenerateEndWeight.tendsto_sqrt_weight_smul_evalCLM_cocompact`: the weighted section
  `σ^{1/2} x` tends to zero at both ends.
* `TauCeti.DegenerateEndWeight.coeFn_weightedSobolev_apply_zero`: the first component of `x`
  is the class of `σ^{1/2} x`.
* `TauCeti.DegenerateEndWeight.evalCLM_eq_of_ae_eq`: a continuous `f` with `σ^{1/2} f` in the class
  of the first component of `x` is the section of `x`.
* `TauCeti.DegenerateEndWeight.intervalIntegral_weightedSobolev_apply_one`,
  `TauCeti.DegenerateEndWeight.intervalIntegral_inv_weight_smul_weightedSobolev_apply_two`: the
  other two components are the weak derivative of `σ^{1/2} x` and `σ` times the weak derivative of
  `P x`.
* `TauCeti.DegenerateEndWeight.ext_evalCLM`: an element of `W_u` is determined by its section.
* `TauCeti.DegenerateEndWeight.intervalIntegral_inv_sqrt_weight_smul_derivCLM`: the operator
  `∂_s : W_u → L_u` is the weak derivative of the section.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff Topology

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

/-! ### Evaluation -/

/-- **The supremum bound of `W_u` on test functions.** For a test function `ξ` and every `s`,
`σ(s)^{1/2} ‖ξ(s)‖ ≤ ‖ξ‖_{W_u}`. -/
theorem sqrt_weight_mul_norm_le_norm_toWeightedSobolev (ξ : 𝓓ℝ) (s : ℝ) :
    √(w.weight s) * ‖ξ s‖ ≤ ‖w.toWeightedSobolev q ξ‖ := by
  set φ := w.sqrtWeightSMul ξ
  have hφ : ⇑φ = fun s ↦ √(w.weight s) • ξ s := w.coe_sqrtWeightSMul ξ
  have hφ' : deriv φ = ⇑(LineDeriv.lineDerivOp (1 : ℝ) φ) :=
    funext fun s ↦ (TestFunction.lineDerivOp_one_apply_eq_deriv φ s).symm
  have h₀ := (φ.continuous.memLp_of_hasCompactSupport (p := q) (μ := volume)
    φ.hasCompactSupport).eLpNorm_ne_top
  have h₁ : eLpNorm (deriv φ) q volume ≠ ⊤ := by
    rw [hφ']
    exact ((LineDeriv.lineDerivOp (1 : ℝ) φ).continuous.memLp_of_hasCompactSupport
      (LineDeriv.lineDerivOp (1 : ℝ) φ).hasCompactSupport).eLpNorm_ne_top
  have key := enorm_le_eLpNorm_add_eLpNorm_deriv (φ.contDiff.of_le (by simp)).contDiffOn
    (t := s) (Fact.out : 1 ≤ q)
  have hs : √(w.weight s) * ‖ξ s‖ = ‖φ s‖ := by
    rw [hφ, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_toWeightedSobolev, norm_weightedSobolevEmbedding, hs, ← hφ, ← toReal_eNorm]
  calc ‖φ s‖ₑ.toReal ≤ (eLpNorm φ q volume).toReal + (eLpNorm (deriv φ) q volume).toReal := by
        rw [← ENNReal.toReal_add h₀ h₁]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₀, h₁⟩) key
    _ ≤ _ := le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Evaluation of test functions at a point, as a linear map. -/
private def testEval (s : ℝ) : 𝓓ℝ →ₗ[ℝ] E where
  toFun ξ := ξ s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of test functions at a point is bounded in the norm of `W_u`. -/
private theorem norm_testEval_le (s : ℝ) (ξ : 𝓓ℝ) :
    ‖testEval s ξ‖ ≤ (√(w.weight s))⁻¹ * ‖w.toWeightedSobolev q ξ‖ :=
  (le_inv_mul_iff₀ (w.sqrt_weight_pos s)).2 (w.sqrt_weight_mul_norm_le_norm_toWeightedSobolev q ξ s)

variable [CompleteSpace E]

/-- **Evaluation on `W_u`.** The value `x(s)` at `s` of an element `x` of `W_u`: the continuous
extension to `W_u` of the evaluation of test functions at `s`. The function `s ↦ x(s)` is the
section of `E` that `x` represents (`TauCeti.DegenerateEndWeight.coeFn_weightedSobolev_apply_zero`,
`TauCeti.DegenerateEndWeight.ext_evalCLM`). -/
def evalCLM (s : ℝ) : w.weightedSobolev q →L[ℝ] E :=
  (testEval s).extendOfNorm (w.toWeightedSobolev q)

/-- On a test function, evaluation on `W_u` is evaluation. -/
@[simp]
theorem evalCLM_toWeightedSobolev (s : ℝ) (ξ : 𝓓ℝ) :
    w.evalCLM q s (w.toWeightedSobolev q ξ) = ξ s :=
  LinearMap.extendOfNorm_eq (w.denseRange_toWeightedSobolev q) ⟨_, w.norm_testEval_le q s⟩ ξ

/-- **The supremum bound of `W_u`.** For every element `x` of `W_u` and every `s`,
`σ(s)^{1/2} ‖x(s)‖ ≤ ‖x‖_{W_u}`. -/
theorem sqrt_weight_mul_norm_evalCLM_le (s : ℝ) (x : w.weightedSobolev q) :
    √(w.weight s) * ‖w.evalCLM q s x‖ ≤ ‖x‖ :=
  (le_inv_mul_iff₀ (w.sqrt_weight_pos s)).1 <|
    LinearMap.norm_extendOfNorm_apply_le (w.denseRange_toWeightedSobolev q) _
      (w.norm_testEval_le q s) x

/-- **The unweighted supremum bound of `W_u`.** If the weight is at least `σ₀ > 0`, then
`‖x(s)‖ ≤ σ₀^{-1/2} ‖x‖_{W_u}` for every element `x` of `W_u` and every `s`. -/
theorem norm_evalCLM_le_inv_sqrt_mul {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s) (s : ℝ)
    (x : w.weightedSobolev q) : ‖w.evalCLM q s x‖ ≤ (√σ₀)⁻¹ * ‖x‖ := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 hσ₀)]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hσ s)) (norm_nonneg _)).trans
    (w.sqrt_weight_mul_norm_evalCLM_le q s x)

/-- An element of the ball of radius `σ₀^{1/2} r` of `W_u` takes values in the ball of
radius `r`. -/
theorem norm_evalCLM_le_of_norm_le {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ s, σ₀ ≤ w.weight s)
    {x : w.weightedSobolev q} (hx : ‖x‖ ≤ √σ₀ * r) (s : ℝ) : ‖w.evalCLM q s x‖ ≤ r :=
  (w.norm_evalCLM_le_inv_sqrt_mul q hσ₀ hσ s x).trans <| by
    rwa [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ₀)]

/-- **Sections of `W_u` are bounded where the weight is bounded below.** If the weight is eventually
at least `σ₀ > 0` along a filter, then the section of every element of `W_u` is `O(1)` along it. -/
theorem isBigO_evalCLM_one {l : Filter ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hσ : ∀ᶠ s in l, σ₀ ≤ w.weight s) (x : w.weightedSobolev q) :
    (fun s ↦ w.evalCLM q s x) =O[l] fun _ ↦ (1 : ℝ) := by
  refine IsBigO.of_bound ((√σ₀)⁻¹ * ‖x‖) (hσ.mono fun s hs ↦ ?_)
  rw [norm_one, mul_one, le_inv_mul_iff₀ (Real.sqrt_pos.2 hσ₀)]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (norm_nonneg _)).trans
    (w.sqrt_weight_mul_norm_evalCLM_le q s x)

/-- **Sections of `W_u` are bounded where the velocity is.** If the weight is eventually `‖v‖⁻¹`
along a filter and `v` is `O(1)` along it, then the section of every element of `W_u` is `O(1)`
along it. -/
theorem isBigO_evalCLM_one_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] {l : Filter ℝ}
    {v : ℝ → F} (hw : w.weight =ᶠ[l] fun s ↦ ‖v s‖⁻¹) (hv : v =O[l] fun _ ↦ (1 : ℝ))
    (x : w.weightedSobolev q) :
    (fun s ↦ w.evalCLM q s x) =O[l] fun _ ↦ (1 : ℝ) := by
  obtain ⟨K, hK, hvK⟩ := hv.exists_pos
  refine w.isBigO_evalCLM_one q (inv_pos.2 hK) ?_ x
  filter_upwards [hw, hvK.bound] with s hs hs'
  rw [hs]
  exact inv_anti₀ (inv_pos.1 (hs ▸ w.weight_pos s)) (by simpa using hs')

/-! ### The section of an element of `W_u` -/

/-- The weighted sections `σ^{1/2} ξ_n` of a convergent sequence in `W_u` converge uniformly. -/
private theorem tendstoUniformly_sqrt_weight_smul_evalCLM {ι : Type*} {l : Filter ι}
    {y : ι → w.weightedSobolev q} {x : w.weightedSobolev q} (hy : Tendsto y l (𝓝 x)) :
    TendstoUniformly (fun k s ↦ √(w.weight s) • w.evalCLM q s (y k))
      (fun s ↦ √(w.weight s) • w.evalCLM q s x) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hy ε hε] with k hk s
  rw [dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (w.sqrt_weight_mul_norm_evalCLM_le q s _).trans_lt (by rwa [← dist_eq_norm, dist_comm])

omit [CompleteSpace E] in
/-- Every element of `W_u` is the limit of a sequence of test functions. -/
private theorem exists_seq_tendsto_toWeightedSobolev (x : w.weightedSobolev q) :
    ∃ ξ : ℕ → 𝓓ℝ, Tendsto (fun k ↦ w.toWeightedSobolev q (ξ k)) atTop (𝓝 x) := by
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (w.denseRange_toWeightedSobolev q x)
  choose ξ hξ using hy
  exact ⟨ξ, by simpa only [hξ] using hyx⟩

/-- **The section of an element of `W_u` is continuous.** -/
theorem continuous_evalCLM_apply (x : w.weightedSobolev q) :
    Continuous fun s ↦ w.evalCLM q s x := by
  obtain ⟨ξ, hξ⟩ := w.exists_seq_tendsto_toWeightedSobolev q x
  have h : Continuous fun s ↦ √(w.weight s) • w.evalCLM q s x :=
    (w.tendstoUniformly_sqrt_weight_smul_evalCLM q hξ).continuous <| Frequently.of_forall fun k ↦ by
      simp only [evalCLM_toWeightedSobolev]
      exact w.contDiff_sqrt_weight.continuous.smul (ξ k).continuous
  refine ((w.contDiff_sqrt_weight.continuous.inv₀ fun s ↦ (w.sqrt_weight_pos s).ne').smul
    h).congr fun s ↦ ?_
  simp [smul_smul, inv_mul_cancel₀ (w.sqrt_weight_pos s).ne']

/-- **Decay of the sections of `W_u`.** For every element `x` of `W_u`, the weighted section
`σ^{1/2} x` tends to zero at both ends of the line. -/
theorem tendsto_sqrt_weight_smul_evalCLM_cocompact (x : w.weightedSobolev q) :
    Tendsto (fun s ↦ √(w.weight s) • w.evalCLM q s x) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨ξ, hξ⟩ := w.exists_seq_tendsto_toWeightedSobolev q x
  refine (w.tendstoUniformly_sqrt_weight_smul_evalCLM q hξ).tendsto_of_eventually_tendsto
    (.of_forall fun k ↦ ?_) tendsto_const_nhds
  simp only [evalCLM_toWeightedSobolev, ← w.coe_sqrtWeightSMul]
  exact (w.sqrtWeightSMul (ξ k)).hasCompactSupport.is_zero_at_infty

/-- If a continuous linear map `T` from `W_u` to `L^q` sends each test function `ξ` to the class
of `s ↦ S s (ξ s)`, for a family of operators `S s`, then for every `x` in `W_u` the class `T x`
is represented by `s ↦ S s (x(s))`. -/
theorem coeFn_apply_eq_of_forall_toWeightedSobolev
    (T : w.weightedSobolev q →L[ℝ] Lp E q (volume : Measure ℝ)) {S : ℝ → E →L[ℝ] E}
    (hT : ∀ ξ : 𝓓ℝ, T (w.toWeightedSobolev q ξ) =ᵐ[volume] fun s ↦ S s (ξ s))
    (x : w.weightedSobolev q) : T x =ᵐ[volume] fun s ↦ S s (w.evalCLM q s x) := by
  -- Both sides are continuous in `x`, and they agree on the dense test functions.
  refine ae_comp_eq_of_denseRange (T := fun y s ↦ S s (w.evalCLM q s y))
    (w.denseRange_toWeightedSobolev q) T.continuous
    (fun s ↦ (S s).continuous.comp (w.evalCLM q s).continuous) continuous_id (fun ξ ↦ ?_) x
  filter_upwards [hT ξ] with s hs
  rw [id_eq, hs, evalCLM_toWeightedSobolev]

/-- **The first component of an element of `W_u`** is the class of its weighted section
`σ^{1/2} x`. -/
theorem coeFn_weightedSobolev_apply_zero (x : w.weightedSobolev q) :
    (x : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 0 =ᵐ[volume]
      fun s ↦ √(w.weight s) • w.evalCLM q s x := by
  rw [← weightedSobolevComponent_apply]
  refine w.coeFn_apply_eq_of_forall_toWeightedSobolev q (w.weightedSobolevComponent q 0)
    (S := fun s ↦ √(w.weight s) • ContinuousLinearMap.id ℝ E) (fun ξ ↦ ?_) x
  rw [weightedSobolevComponent_zero_toWeightedSobolev]
  exact (TestFunction.coeFn_ambientToLp _).trans (.of_eq (w.coe_sqrtWeightSMul ξ))

/-- **Recognizing the section of an element of `W_u`.** If the first component of `x` is the class
of `σ^{1/2} f` for a continuous `f`, then `f` is the section of `x`. -/
theorem evalCLM_eq_of_ae_eq {x : w.weightedSobolev q} {f : ℝ → E} (hf : Continuous f)
    (h : (x : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 0 =ᵐ[volume]
      fun s ↦ √(w.weight s) • f s) (s : ℝ) : w.evalCLM q s x = f s := by
  have hσ := w.contDiff_sqrt_weight.continuous
  have h' := (hσ.smul (w.continuous_evalCLM_apply q x)).ae_eq_iff_eq (μ := volume)
    (hσ.smul hf) |>.1 ((w.coeFn_weightedSobolev_apply_zero q x).symm.trans h)
  exact smul_right_injective E (w.sqrt_weight_pos s).ne' (congrFun h' s)

/-- The weighted section `σ^{1/2} x` of an element of `W_u` lies in `L^q`. -/
theorem memLp_sqrt_weight_smul_evalCLM (x : w.weightedSobolev q) :
    MemLp (fun s ↦ √(w.weight s) • w.evalCLM q s x) q volume :=
  (Lp.memLp _).ae_eq (w.coeFn_weightedSobolev_apply_zero q x)

/-- The `L^q` norm of the weighted section `σ^{1/2} x` is at most the norm of `x` in `W_u`. -/
theorem eLpNorm_sqrt_weight_smul_evalCLM_le (x : w.weightedSobolev q) :
    eLpNorm (fun s ↦ √(w.weight s) • w.evalCLM q s x) q volume ≤ ENNReal.ofReal ‖x‖ := by
  rw [← eLpNorm_congr_ae (w.coeFn_weightedSobolev_apply_zero q x), ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ 0)

/-! ### Weak derivatives of the sections -/

/-- If a continuous linear map `T : W_u → L^q` satisfies `∫_a^b ρ T ξ = S(b) ξ(b) - S(a) ξ(a)` for
test functions, it satisfies the same identity on the sections of all elements of `W_u`, by
density. -/
private theorem intervalIntegral_smul_apply_eq_of_forall_toWeightedSobolev
    (T : w.weightedSobolev q →L[ℝ] Lp E q (volume : Measure ℝ)) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {S : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hT : ∀ ξ : 𝓓ℝ, ∫ s in a..b, ρ s • T (w.toWeightedSobolev q ξ) s = S b (ξ b) - S a (ξ a))
    (x : w.weightedSobolev q) :
    ∫ s in a..b, ρ s • T x s = S b (w.evalCLM q b x) - S a (w.evalCLM q a x) := by
  refine congrFun ((w.denseRange_toWeightedSobolev q).equalizer
    ((Lp.continuous_intervalIntegral_smul hρ a b).comp T.continuous)
    (((S b).continuous.comp (w.evalCLM q b).continuous).sub
      ((S a).continuous.comp (w.evalCLM q a).continuous)) (funext fun ξ ↦ ?_)) x
  simpa using hT ξ

/-- **The second component of an element of `W_u`** is the weak derivative of its weighted section
`σ^{1/2} x`. -/
theorem intervalIntegral_weightedSobolev_apply_one (x : w.weightedSobolev q) (a b : ℝ) :
    ∫ s in a..b, (x : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 1 s =
      √(w.weight b) • w.evalCLM q b x - √(w.weight a) • w.evalCLM q a x := by
  have h := w.intervalIntegral_smul_apply_eq_of_forall_toWeightedSobolev q
    (w.weightedSobolevComponent q 1) (ρ := fun _ ↦ 1) continuous_const
    (S := fun s ↦ √(w.weight s) • ContinuousLinearMap.id ℝ E)
    (a := a) (b := b) (fun ξ ↦ ?_) x
  · simpa using h
  · simp only [one_smul]
    rw [weightedSobolevComponent_one_toWeightedSobolev, lineDerivOpCLM_apply,
      TestFunction.intervalIntegral_eq_sub_of_ae_eq_lineDerivOp_one
        (TestFunction.coeFn_ambientToLp _)]
    simp

/-- **The third component of an element of `W_u`** is `σ` times the weak derivative of the section
`P x`. -/
theorem intervalIntegral_inv_weight_smul_weightedSobolev_apply_two (x : w.weightedSobolev q)
    (a b : ℝ) :
    ∫ s in a..b, (w.weight s)⁻¹ • (x : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 2 s =
      w.proj b (w.evalCLM q b x) - w.proj a (w.evalCLM q a x) := by
  rw [← weightedSobolevComponent_apply]
  refine w.intervalIntegral_smul_apply_eq_of_forall_toWeightedSobolev q
    (w.weightedSobolevComponent q 2)
    (w.contDiff_weight.continuous.inv₀ fun s ↦ (w.weight_pos s).ne') (S := w.proj) (fun ξ ↦ ?_) x
  rw [weightedSobolevComponent_two_toWeightedSobolev, lineDerivOpCLM_apply, ← projApply_apply,
    ← projApply_apply]
  refine TestFunction.intervalIntegral_eq_sub_of_ae_eq_lineDerivOp_one
    ((TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
      (w.weightSMul (∂_{(1 : ℝ)} (w.projApply ξ)))).mono fun s hs ↦ ?_) a b
  simp [hs, smul_smul, inv_mul_cancel₀ (w.weight_pos s).ne']

/-- **An element of `W_u` is determined by its section.** -/
theorem ext_evalCLM {x y : w.weightedSobolev q} (h : ∀ s, w.evalCLM q s x = w.evalCLM q s y) :
    x = y := by
  rw [← sub_eq_zero]
  have h0 (s : ℝ) : w.evalCLM q s (x - y) = 0 := by rw [map_sub, h, sub_self]
  generalize x - y = z at h0
  have hloc (i : Fin 3) := (Lp.memLp ((z : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))
    i)).locallyIntegrable Fact.out
  refine Subtype.ext (PiLp.ext fun i ↦ Lp.ext ?_)
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero E q volume).symm
  fin_cases i
  · exact (w.coeFn_weightedSobolev_apply_zero q z).trans (.of_eq (funext fun s ↦ by simp [h0]))
  · exact (hloc 1).ae_eq_zero_of_forall_intervalIntegral_eq_zero fun a b ↦ by
      simpa [h0] using w.intervalIntegral_weightedSobolev_apply_one q z a b
  · have h₂ := ((hloc 2).continuous_smul
      (w.contDiff_weight.continuous.inv₀ fun s ↦
        (w.weight_pos s).ne')).ae_eq_zero_of_forall_intervalIntegral_eq_zero fun a b ↦ by
      simpa [h0] using w.intervalIntegral_inv_weight_smul_weightedSobolev_apply_two q z a b
    filter_upwards [h₂] with s hs
    exact (smul_eq_zero.1 hs).resolve_left (inv_ne_zero (w.weight_pos s).ne')

/-- **The operator `∂_s : W_u → L_u` is the weak derivative.** Suppose that the weight and the
operator family vary slowly, `|(σ^{1/2})'| ≤ K σ^{1/2}` and `σ ‖P'‖ ≤ K σ^{1/2}`. Then the first
component of `∂_s x`, divided by `σ^{1/2}`, integrates to the increments of the section of `x`. -/
theorem intervalIntegral_inv_sqrt_weight_smul_derivCLM {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (x : w.weightedSobolev q)
    (a b : ℝ) :
    ∫ s in a..b, (√(w.weight s))⁻¹ •
      (w.derivCLM q x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x := by
  rw [← weightedLpComponent_apply, ← ContinuousLinearMap.comp_apply]
  refine w.intervalIntegral_smul_apply_eq_of_forall_toWeightedSobolev q _
    (w.contDiff_sqrt_weight.continuous.inv₀ fun s ↦ (w.sqrt_weight_pos s).ne')
    (S := fun _ ↦ ContinuousLinearMap.id ℝ E) (fun ξ ↦ ?_) x
  refine TestFunction.intervalIntegral_eq_sub_of_ae_eq_lineDerivOp_one ?_ a b
  rw [ContinuousLinearMap.comp_apply, w.derivCLM_toWeightedSobolev q hρ hP,
    weightedLpComponent_zero_toWeightedLp]
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
    (w.sqrtWeightSMul (∂_{(1 : ℝ)} ξ))] with s hs
  simp [hs, smul_smul, inv_mul_cancel₀ (w.sqrt_weight_pos s).ne']

/-! ### Boundedness of the sections along a degenerate tail -/

section OfVelocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {v : ℝ → E} {c a : ℝ}

/-- For the weight of a degenerate tail, which is constant near `-∞`, the sections of `W_u` are
bounded at `-∞`. -/
theorem isBigO_evalCLM_one_atBot_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (x : (ofVelocity v c a hv hne hc).weightedSobolev q) :
    (fun s ↦ (ofVelocity v c a hv hne hc).evalCLM q s x) =O[atBot] fun _ ↦ (1 : ℝ) := by
  refine isBigO_evalCLM_one _ q hc ?_ x
  filter_upwards [tailWeight_eventuallyEq_atBot (γ := v) (c := c) (a := a)] with s hs
  rw [ofVelocity_weight, hs]

/-- For the weight of a degenerate tail, which is `‖v‖⁻¹` near `+∞`, the sections of `W_u` are
bounded at `+∞` when the velocity `v` is. -/
theorem isBigO_evalCLM_one_atTop_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (hbdd : v =O[atTop] fun _ ↦ (1 : ℝ))
    (x : (ofVelocity v c a hv hne hc).weightedSobolev q) :
    (fun s ↦ (ofVelocity v c a hv hne hc).evalCLM q s x) =O[atTop] fun _ ↦ (1 : ℝ) :=
  isBigO_evalCLM_one_of_eventuallyEq _ q
    ((tailWeight_eventuallyEq_atTop (γ := v) (c := c) (a := a)).mono fun s hs ↦ by
      rw [ofVelocity_weight, hs]) hbdd x

end OfVelocity

end DegenerateEndWeight

end TauCeti
