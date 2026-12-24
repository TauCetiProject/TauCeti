/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.ODE.CenterEquation.LinearizedOperator
public import TauCeti.Analysis.ODE.CenterEquation.Localization
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.ODE.CenterEquation.NondegenerateEnd
import TauCeti.Analysis.ODE.CenterEquation.TailEstimateDirection
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.Sobolev.GraphStep.LocalCompactness

/-!
# The linearized operator at a degenerate end is semi-Fredholm

Let `u` be a trajectory of a gradient flow which converges to a nondegenerate critical point at `-∞`
and to a degenerate one at `+∞`, with nonvanishing velocity `v = u_s`. The linearized operator
`D = ∂_s + B : W_u → L_u` between the weighted spaces of
`TauCeti.Analysis.ODE.CenterEquation.WeightedSpace` satisfies a semi-Fredholm estimate near each
end of the line: `TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy` at the
degenerate end and `TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy_atBot` at
the nondegenerate one. This file combines them, through the splicing of
`TauCeti.Analysis.ODE.CenterEquation.Localization`, into the estimate

`‖x‖_{W_u} ≤ M (‖D x‖_{L_u} + ‖σ^{1/2} x‖_{L^q((-T, T))})`

for every `x` in `W_u`, over an arbitrary Hilbert space
(`TauCeti.DegenerateEndWeight.exists_forall_norm_le_mul_norm_linearizedCLM_add_ofVelocity`).

Over a finite-dimensional space the restriction of `W_u` to a bounded window is compact
(`TauCeti.DegenerateEndWeight.isCompactOperator_windowCLM`): `x ↦ σ^{1/2} x` maps `W_u` into
`W^{1,q}(ℝ, E)`, and Rellich's theorem applies. By Peetre's lemma `D` then has finite-dimensional
kernel and closed range
(`TauCeti.DegenerateEndWeight.finiteDimensional_ker_and_isClosed_range_linearizedCLM_ofVelocity`).
There the hypotheses on the two ends are the geometric ones: the limit of the symmetric operators
`B s` is injective at `-∞`, and at `+∞` its kernel is the line spanned by the limiting direction of
the velocity, as at a fold point.

The finite dimension of the cokernel of `D` and its index are not treated here.

## Main results

* `TauCeti.DegenerateEndWeight.isCompactOperator_windowCLM`: the restriction of `W_u` to a bounded
  set is compact.
* `TauCeti.DegenerateEndWeight.exists_forall_norm_le_mul_norm_linearizedCLM_add_ofVelocity`: the
  semi-Fredholm estimate on the whole line.
* `TauCeti.DegenerateEndWeight.finiteDimensional_ker_and_isClosed_range_linearizedCLM_ofVelocity`:
  the linearized operator has finite-dimensional kernel and closed range.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv NormedSpace Set
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

namespace TauCeti

namespace DegenerateEndWeight

/-! ### Compactness of the restriction to a bounded set -/

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The pair `(σ^{1/2} x, (σ^{1/2} x)')` attached to `x` in `W_u`, in the ambient space of the graph
of the weak derivative on the line. -/
private def sobolevJetCLM : w.weightedSobolev q →L[ℝ]
    WeakDerivStepJetLp (volume : Measure ℝ) ⊤ q (w.weightedSobolev q) E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.id ℝ _).prod
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).toContinuousLinearMap.compLpL q
          (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ∘L
        LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ) ∘L
        PiLp.proj 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 1 ∘L
        (w.weightedSobolev q).subtypeL)

/-- The second component of the pair attached to `x` in `W_u`. -/
private theorem snd_sobolevJetCLM (x : w.weightedSobolev q) :
    WithLp.snd (w.sobolevJetCLM q x) =
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).toContinuousLinearMap.compLpL q
        (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))
        (LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ)
          ((x : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 1)) :=
  rfl

/-- For `x` in `W_u`, the function `σ^{1/2} x` has the weak derivative recorded in `W_u`. -/
private theorem sobolevJetCLM_mem [CompleteSpace E] (x : w.weightedSobolev q) :
    w.sobolevJetCLM q x ∈ weakDerivStepSubmodule (volume : Measure ℝ) ⊤ q
      (w.windowCLM q ((⊤ : Opens ℝ) : Set ℝ)) := by
  refine (w.denseRange_toWeightedSobolev q).induction_on x
    ((ClosedSubmodule.isClosed _).preimage (w.sobolevJetCLM q).continuous) fun ξ ↦ ?_
  rw [mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn]
  set φ := w.sqrtWeightSMul ξ
  refine ((TestFunction.hasWeakFDerivOn_ambientToLp (p := q) (ν := (volume : Measure ℝ)) (k := ⊤)
    le_top φ).congr_ae ?_).congr_ae_deriv ?_
  · refine EventuallyEq.trans (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp φ)) ?_
    rw [coe_sqrtWeightSMul]
    exact (w.coeFn_windowCLM_toWeightedSobolev q _ ξ).symm
  · rw [snd_sobolevJetCLM, coe_toWeightedSobolev]
    have h₁ : LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ)
        (w.weightedSobolevEmbedding q ξ 1) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          fun s ↦ deriv φ s := by
      refine (LpToLpRestrictCLM_coeFn ℝ _ _).trans ?_
      rw [weightedSobolevEmbedding_apply_one]
      refine EventuallyEq.trans (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp _))
        (EventuallyEq.of_eq (funext fun s ↦ ?_))
      exact TestFunction.lineDerivOp_one_apply_eq_deriv _ _
    filter_upwards [h₁, ae_restrict_of_ae (TestFunction.coeFn_ambientToLp_fderivCLM (p := q)
      (ν := (volume : Measure ℝ)) (k := ⊤) le_top φ),
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).toContinuousLinearMap.coeFn_compLpL
        (LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ)
          (w.weightedSobolevEmbedding q ξ 1))] with s h₁ h₂ h₃
    rw [h₂, h₃, h₁]
    exact toSpanSingleton_deriv.symm

/-- **Rellich's theorem for `W_u`.** Over a finite-dimensional space, the restriction
`x ↦ σ^{1/2} x` from `W_u` to `L^q(S)` is compact for every bounded set `S`. -/
theorem isCompactOperator_windowCLM [FiniteDimensional ℝ E] {S : Set ℝ}
    (hS : Bornology.IsBounded S) : IsCompactOperator (w.windowCLM q S) := by
  obtain ⟨R, hR⟩ := hS.subset_ball 0
  set V : Opens ℝ := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  set base := w.windowCLM q ((⊤ : Opens ℝ) : Set ℝ)
  let T : w.weightedSobolev q →L[ℝ] WeakDerivStep (volume : Measure ℝ) ⊤ q base :=
    (w.sobolevJetCLM q).codRestrict _ (w.sobolevJetCLM_mem q)
  have hT (x : w.weightedSobolev q) : WeakDerivStep.prev base (T x) = x := by
    rw [WeakDerivStep.prev_coe]
    rfl
  have hVS : (volume : Measure ℝ).restrict S ≤ (1 : ℝ≥0∞) • volume.restrict V := by
    rw [one_smul]
    exact Measure.restrict_mono_set _ hR
  -- `x ↦ σ^{1/2} x` on `S` is a restriction of the compact map to `L^q(V)`
  have h : w.windowCLM q S = Lp.LpToLpOfMeasureLeSMul (by simp) hVS ∘L
      WeakDerivStep.restrictBaseL base (le_top : V ≤ ⊤) ∘L T := by
    ext1 x
    refine Lp.ext ?_
    have hVS' : (volume : Measure ℝ).restrict S ≪ volume.restrict V :=
      Measure.absolutelyContinuous_of_le_smul hVS
    filter_upwards [w.coeFn_windowCLM q S x, Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hVS
        (WeakDerivStep.restrictBaseL base (le_top : V ≤ ⊤) (T x)),
      hVS'.ae_le (WeakDerivStep.restrictBaseL_apply_ae base (le_top : V ≤ ⊤) (T x)),
      ae_restrict_of_ae ((ae_restrict_iff' MeasurableSet.univ).1
        (w.coeFn_windowCLM q ((⊤ : Opens ℝ) : Set ℝ) x))] with s h₁ h₂ h₃ h₄
    rw [h₁]
    refine Eq.trans ?_ (h₂.trans h₃).symm
    rw [hT]
    exact (h₄ (mem_univ s)).symm
  rw [h]
  exact ((WeakDerivStep.isCompactOperator_restrictBaseL base
    Metric.isBounded_ball.isCompact_closure (by simp)).comp_clm T).clm_comp _

end Compact

/-! ### The estimate along a degenerate trajectory -/

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- An estimate between the extended norms of `W_u` and `L_u` of test functions, read in `W_u` and
`L_u`. -/
private theorem norm_toWeightedSobolev_le_of_eLpNorm_le {ξ η : 𝓓((⊤ : Opens ℝ), E)} {C : ℝ}
    (h : eLpNorm (fun s ↦ √(w.weight s) • ξ s) q volume +
        eLpNorm (deriv fun s ↦ √(w.weight s) • ξ s) q volume +
        eLpNorm (fun s ↦ w.weight s • deriv (fun s ↦ w.proj s (ξ s)) s) q volume ≤
      ENNReal.ofReal C * (eLpNorm (fun s ↦ √(w.weight s) • η s) q volume +
        eLpNorm (fun s ↦ w.weight s • w.proj s (η s)) q volume)) :
    ‖w.toWeightedSobolev q ξ‖ ≤ max C 0 * ‖w.toWeightedLp q η‖ := by
  have hfin (φ : 𝓓((⊤ : Opens ℝ), E)) : eLpNorm φ q volume ≠ ⊤ :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top
  have h₁ := hfin (w.sqrtWeightSMul η)
  have h₂ := hfin (w.weightSMul (w.projApply η))
  rw [coe_sqrtWeightSMul] at h₁
  simp only [show ⇑(w.weightSMul (w.projApply η)) = fun s ↦ w.weight s • w.proj s (η s) from
    funext fun s ↦ by rw [weightSMul_apply, projApply_apply]] at h₂
  have hR := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩)
  obtain ⟨hL, h₅⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hR h)
  obtain ⟨h₃, h₄⟩ := ENNReal.add_ne_top.1 hL
  rw [norm_toWeightedSobolev, norm_toWeightedLp, norm_weightedSobolevEmbedding,
    norm_weightedLpEmbedding, ← ENNReal.toReal_add h₃ h₄, ← ENNReal.toReal_add hL h₅,
    ← ENNReal.toReal_add h₁ h₂, ← ENNReal.toReal_ofReal', ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hR h

end Estimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ℝ → E} {B : ℝ → E →L[ℝ] E} {B₀ : E →L[ℝ] E} {e : E} {c a : ℝ} (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The semi-Fredholm estimate on the whole line.** Let the velocity `v = u_s` of a trajectory in
a Hilbert space be smooth and never vanish, with the fold estimates `‖v s‖ ≍ s⁻²` and `v' = O(s⁻³)`
at `+∞` and with directions `v s / ‖v s‖` converging to `e`. Let `B` be a smooth family of symmetric
operators that the velocity solves, `v' + B v = 0`, with limit `B₀` at `+∞` and `-A'` at `-∞`.
Suppose that `exp (t A')` has an exponential dichotomy, and that so has `exp (t A)`, where `A` is
`-B₀` read on the orthogonal complement of `e`. Then for `1 < q < ∞` there are `M` and `T` with

`‖x‖_{W_u} ≤ M (‖D x‖_{L_u} + ‖σ^{1/2} x‖_{L^q((-T, T))})`

for every `x` in `W_u`, where `D` is the linearized operator `∂_s + B : W_u → L_u`. -/
theorem exists_forall_norm_le_mul_norm_linearizedCLM_add_ofVelocity [CompleteSpace E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {ι : X ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ} {A P : X →L[ℝ] X} {A' P' : E →L[ℝ] E} {K α K' α' : ℝ≥0}
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hbot : Tendsto B atBot (𝓝 (-A')))
    (hA : ∀ x, (ι (A x) : E) = -B₀ (ι x))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖exp (t • A) (P x)‖ ≤ K * Real.exp (-α * t) * ‖x‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ x, ‖exp (t • A) (x - P x)‖ ≤ K * Real.exp (α * t) * ‖x‖)
    (hα : 0 < α) (hAP : Commute A P)
    (hs' : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖exp (t • A') (P' x)‖ ≤ K' * Real.exp (-α' * t) * ‖x‖)
    (hu' : ∀ t : ℝ, t ≤ 0 → ∀ x, ‖exp (t • A') (x - P' x)‖ ≤ K' * Real.exp (α' * t) * ‖x‖)
    (hα' : 0 < α') (hAP' : Commute A' P') (hq : 1 < q) (hq' : q ≠ ⊤) :
    ∃ M T : ℝ, ∀ x, ‖x‖ ≤ M * (‖(ofVelocity v c a hv hne hc).linearizedCLM q hB x‖ +
      ‖(ofVelocity v c a hv hne hc).windowCLM q (Ioo (-T) T) x‖) := by
  -- `B` is bounded, being continuous with limits at both ends
  obtain ⟨L, hL⟩ : ∃ L, ∀ s, ‖B s‖ ≤ L := by
    obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.1
      (hB.continuous.isBounded_range_iff_isBigO_atTop_atBot.2
        ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩)
    exact ⟨L, fun s ↦ hL _ (mem_range_self s)⟩
  have hv' : deriv v =O[atBot] v := .of_bound L (.of_forall fun s ↦ by
    rw [← norm_neg, ← hBv]
    exact (B s).le_of_opNorm_le (hL s) _)
  obtain ⟨b, C, -, h⟩ := exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy_atBot
    (a := a) (hv.differentiable (by simp)) (.of_forall hne) hv' hc hB.continuous hbot hs' hu' hα'
    hAP' hq.le
  obtain ⟨b', C', -, h'⟩ := exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy
    (a := a) (hv.of_le (by simp)) (fun s _ ↦ hne s) hc hfold hfold' hB.continuous
    (.of_forall fun s ↦ by rw [hBv, neg_neg]) (.of_forall hBsymm) htop he hA hs hu hα hAP hq hq'
  refine exists_forall_norm_le_mul_norm_add_norm_windowCLM _ q hB
    (linearizedCLM_toWeightedSobolev_ofVelocity q hv hne hc hB hL hBsymm hBv hfold.2 hfold')
    (b := b) (b' := b') (C := max C 0) (C' := max C' 0) (fun ξ hξ ↦ ?_) fun ξ hξ ↦ ?_
  all_goals
    refine norm_toWeightedSobolev_le_of_eLpNorm_le _ q ?_
    simp only [ofVelocity_weight, ofVelocity_proj, add_apply,
      TestFunction.lineDerivOp_one_apply_eq_deriv, TestFunction.bilinLeftCLM_apply,
      ContinuousLinearMap.apply_apply]
  · exact h ξ (ξ.contDiff.of_le (by simp)) ξ.hasCompactSupport hξ
  · exact h' ξ (ξ.contDiff.of_le (by simp)) ξ.hasCompactSupport hξ

/-- An injective symmetric operator on a finite-dimensional space has an exponential dichotomy. -/
private theorem exists_dichotomy_of_isSymmetric [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (hinj : Function.Injective A) :
    ∃ P : E →L[ℝ] E, Commute A P ∧ ∃ K α : ℝ≥0, 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, ‖exp (t • A) (P x)‖ ≤ K * Real.exp (-α * t) * ‖x‖) ∧
      ∀ t : ℝ, t ≤ 0 → ∀ x, ‖exp (t • A) (x - P x)‖ ≤ K * Real.exp (α * t) * ‖x‖ := by
  obtain ⟨κ, hκ, hAκ⟩ := (A : E →ₗ[ℝ] E).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hκ' : (0 : ℝ) < κ := hκ
  obtain ⟨P, -, hAP, K, α, -, hα, hs, hu⟩ :=
    (ContinuousLinearMap.hasLyapunovForm_of_isSymmetric hA (inv_pos.2 hκ') fun x ↦ by
      have h := hAκ.le_mul_norm (map_zero _) x
      rwa [inv_mul_le_iff₀ hκ']).exists_projection_exponential_bounds
  exact ⟨P, hAP, K, α, hα, hs, hu⟩

/-- **The linearized operator at a degenerate end is semi-Fredholm.** Let the velocity `v = u_s` of
a trajectory in a finite-dimensional space be smooth and never vanish, with the fold estimates
`‖v s‖ ≍ s⁻²` and `v' = O(s⁻³)` at `+∞` and with directions `v s / ‖v s‖` converging to `e`. Let `B`
be a smooth family of symmetric operators that the velocity solves, `v' + B v = 0`, whose limit at
`-∞` is injective and whose limit at `+∞` has its kernel in the line spanned by `e`. Then for
`1 < q < ∞` the linearized operator `∂_s + B : W_u → L_u` has finite-dimensional kernel and closed
range. -/
theorem finiteDimensional_ker_and_isClosed_range_linearizedCLM_ofVelocity [FiniteDimensional ℝ E]
    {B₁ : E →L[ℝ] E} (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (hbot : Tendsto B atBot (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    let D := (ofVelocity v c a hv hne hc).linearizedCLM q hB
    FiniteDimensional ℝ D.ker ∧ IsClosed (D.range : Set ((ofVelocity v c a hv hne hc).weightedLp q))
    := by
  intro D
  have hB₀ : (B₀ : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto htop (.of_forall hBsymm)
  have hB₁ : (B₁ : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto hbot (.of_forall hBsymm)
  -- `B₀` kills `e`, hence preserves the orthogonal complement of `e`
  have hBe : B₀ e = 0 := (norm_eq_one_and_apply_eq_zero_of_tendsto_inv_norm_smul (.of_forall hne)
    (.of_forall fun s ↦ by rw [hBv, neg_neg])
    ((isBigO_norm_div_norm_inv hfold.2 hfold').trans_tendsto tendsto_inv_atTop_zero) htop he).2
  have hmem (x : (ℝ ∙ e)ᗮ) : (-B₀) (x : E) ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, neg_apply, inner_neg_right,
      ← hB₀.apply_clm, hBe, inner_zero_left, neg_zero]
  let A : (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ := ((-B₀) ∘L (ℝ ∙ e)ᗮ.subtypeL).codRestrict _ hmem
  have hA (x : (ℝ ∙ e)ᗮ) : (A x : E) = -B₀ x := rfl
  obtain ⟨P, hAP, K, α, hα, hs, hu⟩ := exists_dichotomy_of_isSymmetric (A := A)
    (fun x y ↦ by
      change ⟪(A x : E), (y : E)⟫_ℝ = ⟪(x : E), (A y : E)⟫_ℝ
      rw [hA, hA, inner_neg_left, inner_neg_right]
      exact congrArg Neg.neg (hB₀ x y))
    ((injective_iff_map_eq_zero A).2 fun x hx ↦ by
      have h : B₀ (x : E) = 0 := neg_eq_zero.1 (by rw [← hA, hx, ZeroMemClass.coe_zero])
      exact Subtype.ext ((ℝ ∙ e).inf_orthogonal_eq_bot.le ⟨hker h, x.property⟩))
  obtain ⟨P', hAP', K', α', hα', hs', hu'⟩ := exists_dichotomy_of_isSymmetric (A := -B₁)
    (fun x y ↦ by simpa using hB₁ x y) (neg_injective.comp hinj)
  obtain ⟨M, T, hM⟩ := exists_forall_norm_le_mul_norm_linearizedCLM_add_ofVelocity (a := a) q
    (ι := LinearIsometryEquiv.refl ℝ _) hv hne hc hB hBsymm hBv hfold hfold' he htop
    (by rwa [neg_neg]) hA hs hu hα hAP hs' hu' hα' hAP' hq hq'
  obtain ⟨M', R, hR, hM'⟩ := D.exists_compact_estimate_of_norm_le_mul_add_norm
    (isCompactOperator_windowCLM _ q (Metric.isBounded_Ioo _ _)) hM
  exact ⟨D.finiteDimensional_ker_of_compact_estimate hR hM', D.isClosed_range_of_compact_estimate
    hR hM'⟩

end DegenerateEndWeight

end TauCeti
