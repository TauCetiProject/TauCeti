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
import Mathlib.Analysis.InnerProductSpace.Semisimple
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Normed.Group.Bounded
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
end of the line. At the degenerate end it is
`TauCeti.DegenerateEndWeight.exists_forall_norm_toWeightedSobolev_le_of_dichotomy`, which reads
`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy` in `W_u` and `L_u`; at the
nondegenerate end it is
`TauCeti.exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy_atBot`. This file combines
them, through the splicing of `TauCeti.Analysis.ODE.CenterEquation.Localization`, into the estimate

`‖x‖_{W_u} ≤ M (‖D x‖_{L_u} + ‖σ^{1/2} x‖_{L^q((-T, T))})`

for every `x` in `W_u`, over an arbitrary Hilbert space
(`TauCeti.DegenerateEndWeight.exists_forall_norm_le_mul_norm_linearizedCLM_add_ofVelocity`).

Over a finite-dimensional space the restriction of `W_u` to a bounded window is compact
(`TauCeti.DegenerateEndWeight.isCompactOperator_windowCLM`): `x ↦ σ^{1/2} x` maps `W_u` into
`W^{1,q}(ℝ, E)`, since the second component of `x` is the weak derivative of `σ^{1/2} x`
(`TauCeti.DegenerateEndWeight.hasWeakFDerivOn_weightedSobolev`), and Rellich's theorem applies.
By Peetre's lemma `D` then has finite-dimensional kernel and closed range
(`TauCeti.DegenerateEndWeight.finiteDimensional_ker_and_isClosed_range_linearizedCLM_ofVelocity`).
There the hypotheses on the two ends are the geometric ones: the limit of the symmetric operators
`B s` is injective at `-∞`, and at `+∞` its kernel is the line spanned by the limiting direction of
the velocity, as at a fold point.

The Fredholm property of `D` and its index are treated in
`TauCeti.Analysis.ODE.CenterEquation.Index`.

## Main results

* `TauCeti.DegenerateEndWeight.hasWeakFDerivOn_weightedSobolev`: the second component of an
  element of `W_u` is the weak derivative of its first.
* `TauCeti.DegenerateEndWeight.isCompactOperator_windowCLM`: the restriction of `W_u` to a bounded
  set is compact.
* `TauCeti.DegenerateEndWeight.exists_forall_norm_toWeightedSobolev_le_of_dichotomy`,
  `TauCeti.DegenerateEndWeight.exists_forall_norm_toWeightedSobolev_le_of_fold`: the semi-Fredholm
  estimate near a degenerate end at `+∞`, for any weight data that near `+∞` are those of the
  trajectory.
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
open scoped ENNReal NNReal ContDiff Topology

namespace TauCeti

namespace DegenerateEndWeight

/-! ### Compactness of the restriction to a bounded set -/

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : DegenerateEndWeight E)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The pair of `x` in `W_u` and the derivative `(σ^{1/2} x)'` recorded in its second component,
read as a field of linear maps `ℝ →L[ℝ] E`, in the ambient space of the graph of the weak derivative
over the base map `x ↦ σ^{1/2} x`. -/
private def sobolevJetCLM : w.weightedSobolev q →L[ℝ]
    WeakDerivStepJetLp (volume : Measure ℝ) ⊤ q (w.weightedSobolev q) E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.id ℝ _).prod
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ E).toLinearIsometry.toContinuousLinearMap.compLpL q
          (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ∘L
        LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ) ∘L
        PiLp.proj 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 1 ∘L
        (w.weightedSobolev q).subtypeL)

/-- The first component of the pair attached to `x` in `W_u` is `x`. -/
private theorem fst_sobolevJetCLM (x : w.weightedSobolev q) :
    WithLp.fst (w.sobolevJetCLM q x) = x :=
  rfl

/-- The second component of the pair attached to `x` in `W_u`. -/
private theorem snd_sobolevJetCLM (x : w.weightedSobolev q) :
    WithLp.snd (w.sobolevJetCLM q x) =
      (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toLinearIsometry.toContinuousLinearMap.compLp
        (LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ)
          ((x : PiLp 1 fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) 1)) :=
  rfl

/-- For `x` in `W_u`, the function `σ^{1/2} x` has the weak derivative recorded in `W_u`. -/
private theorem sobolevJetCLM_mem [CompleteSpace E] (x : w.weightedSobolev q) :
    w.sobolevJetCLM q x ∈ weakDerivStepSubmodule (volume : Measure ℝ) ⊤ q
      (w.windowCLM q ((⊤ : Opens ℝ) : Set ℝ)) := by
  refine (w.denseRange_toWeightedSobolev q).induction_on x
    ((ClosedSubmodule.isClosed _).preimage (w.sobolevJetCLM q).continuous) fun ξ ↦ ?_
  rw [mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn, snd_sobolevJetCLM]
  refine HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingletonLIE_compLp ?_
  set φ := w.sqrtWeightSMul ξ
  refine (((TestFunction.hasWeakFDerivOn_ambientToLp (p := q) (ν := (volume : Measure ℝ))
    (k := ⊤) le_top φ).hasWeakLineDerivOn 1).congr_ae ?_).congr_ae_deriv ?_
  · refine EventuallyEq.trans (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp φ)) ?_
    rw [coe_sqrtWeightSMul]
    exact (w.coeFn_windowCLM_toWeightedSobolev q _ ξ).symm
  · rw [coe_toWeightedSobolev]
    have h₁ : LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ)
        (w.weightedSobolevEmbedding q ξ 1) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          fun s ↦ deriv φ s := by
      refine (LpToLpRestrictCLM_coeFn ℝ _ _).trans ?_
      rw [weightedSobolevEmbedding_apply_one]
      refine EventuallyEq.trans (ae_restrict_of_ae (TestFunction.coeFn_ambientToLp _))
        (EventuallyEq.of_eq (funext fun s ↦ ?_))
      exact TestFunction.lineDerivOp_one_apply_eq_deriv _ _
    filter_upwards [h₁, ae_restrict_of_ae (TestFunction.coeFn_ambientToLp_fderivCLM (p := q)
      (ν := (volume : Measure ℝ)) (k := ⊤) le_top φ)] with s h₁ h₂
    rw [h₂, h₁, fderiv_apply_one_eq_deriv]

/-- **Elements of `W_u` are weakly differentiable.** For `x` in `W_u`, the second component of `x`
is the weak derivative on the line of its first component, the class of `σ^{1/2} x`. -/
theorem hasWeakFDerivOn_weightedSobolev [CompleteSpace E] (x : w.weightedSobolev q) :
    HasWeakFDerivOn (volume : Measure ℝ) ⊤ ((x : PiLp 1 fun _ : Fin 3 ↦ Lp E q volume) 0)
      fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ ((x : PiLp 1 fun _ : Fin 3 ↦ Lp E q volume) 1 s)
    := by
  have h := (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn _ _).1 (w.sobolevJetCLM_mem q x)
  rw [fst_sobolevJetCLM, snd_sobolevJetCLM] at h
  refine (h.congr_ae (w.coeFn_windowCLM q _ x)).congr_ae_deriv ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toLinearIsometry.toContinuousLinearMap
      (LpToLpRestrictCLM ℝ E ℝ volume q ((⊤ : Opens ℝ) : Set ℝ)
        ((x : PiLp 1 fun _ : Fin 3 ↦ Lp E q volume) 1)),
    LpToLpRestrictCLM_coeFn ℝ ((⊤ : Opens ℝ) : Set ℝ)
      ((x : PiLp 1 fun _ : Fin 3 ↦ Lp E q volume) 1)] with s h₁ h₂
  rw [h₁, h₂]
  simp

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
    rw [WeakDerivStep.prev_coe, ContinuousLinearMap.coe_codRestrict_apply, fst_sobolevJetCLM]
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

/-- **The semi-Fredholm estimate near a degenerate end.** Let the velocity `v = u_s` of a
trajectory in a Hilbert space be `C¹`, with the fold estimates `‖v s‖ ≍ s⁻²` and `v' = O(s⁻³)` at
`+∞` and with directions `v s / ‖v s‖` converging to `e`, and let `w` be weight data that near `+∞`
has the weight `‖v‖⁻¹` and the longitudinal projections onto the lines `ℝ ∙ v s`. Let `B` be a
smooth family of operators with limit `B₀` at `+∞` that near `+∞` are symmetric and solved by the
velocity, `v' + B v = 0`. Suppose that `exp (t A)` has an exponential dichotomy, where `A` is `-B₀`
read on the orthogonal complement of `e`. Then for `1 < q < ∞` there are `b` and `C` with
`‖ξ‖_{W_u} ≤ C ‖ξ' + B ξ‖_{L_u}` for every test function `ξ` supported in `(b, ∞)`. -/
theorem exists_forall_norm_toWeightedSobolev_le_of_dichotomy [CompleteSpace E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {ι : X ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ} {A P : X →L[ℝ] X} {K α : ℝ≥0} (w : DegenerateEndWeight E)
    (hw : w.weight =ᶠ[atTop] fun s ↦ ‖v s‖⁻¹)
    (hwP : w.proj =ᶠ[atTop] fun s ↦ (ℝ ∙ v s).starProjection)
    (hv : ContDiff ℝ 1 v) (hB : ContDiff ℝ ∞ B)
    (hBsymm : ∀ᶠ s in atTop, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ᶠ s in atTop, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e)) (htop : Tendsto B atTop (𝓝 B₀))
    (hA : ∀ x, (ι (A x) : E) = -B₀ (ι x))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖exp (t • A) (P x)‖ ≤ K * Real.exp (-α * t) * ‖x‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ x, ‖exp (t • A) (x - P x)‖ ≤ K * Real.exp (α * t) * ‖x‖)
    (hα : 0 < α) (hAP : Commute A P) (hq : 1 < q) (hq' : q ≠ ⊤) :
    ∃ b C : ℝ, ∀ ξ : 𝓓((⊤ : Opens ℝ), E), tsupport ξ ⊆ Ioi b →
      ‖w.toWeightedSobolev q ξ‖ ≤ C * ‖w.toWeightedLp q
        (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)‖ := by
  -- beyond `a + 1` the weight data are those of the tail weight `tailWeight v 1 a`
  obtain ⟨a, ha⟩ := eventually_atTop.1
    ((eventually_ne_zero_of_inv_sq_isBigO hfold.2).and (hw.and hwP))
  obtain ⟨b, C, hab, h⟩ := exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy
    (a := a) (c := 1) hv (fun s hs ↦ (ha s hs).1) one_pos hfold hfold' hB.continuous
    (hBv.mono fun s hs ↦ by rw [hs, neg_neg]) hBsymm htop he hA hs hu hα hAP hq hq'
  refine ⟨b, max C 0, fun ξ hξ ↦ norm_toWeightedSobolev_le_of_eLpNorm_le _ q ?_⟩
  have hwt {s : ℝ} (hs : s ∈ Ioi b) : w.weight s = tailWeight v 1 a s := by
    rw [(ha s (by linarith [hs.out])).2.1, tailWeight_of_add_one_le (hab.trans hs.out.le)]
  have hoff {s : ℝ} (hs : s ∉ Ioi b) : ξ s = 0 := image_eq_zero_of_notMem_tsupport (hs <| hξ ·)
  have hoff' {f : ℝ → E} (hf : ∀ s, ξ s = 0 → f s = 0) {s : ℝ} (hs : s ∉ Ioi b) :
      deriv f s = 0 :=
    deriv_of_notMem_tsupport fun h ↦ hs (hξ (closure_mono (fun t ht ↦ mt (hf t) ht) h))
  have h₁ : (fun s ↦ √(w.weight s) • ξ s) = fun s ↦ √(tailWeight v 1 a s) • ξ s :=
    funext fun s ↦ by
      by_cases hs : s ∈ Ioi b
      · rw [hwt hs]
      · simp [hoff hs]
  have h₂ : (fun s ↦ w.proj s (ξ s)) = fun s ↦ (ℝ ∙ v s).starProjection (ξ s) :=
    funext fun s ↦ by
      by_cases hs : s ∈ Ioi b
      · rw [(ha s (by linarith [hs.out])).2.2]
      · simp [hoff hs]
  have h₃ : (fun s ↦ w.weight s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s) = fun s ↦
      tailWeight v 1 a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (ξ s)) s :=
    funext fun s ↦ by
      by_cases hs : s ∈ Ioi b
      · rw [hwt hs]
      · rw [hoff' (fun t ht ↦ by rw [ht, map_zero]) hs, smul_zero, smul_zero]
  have hη {s : ℝ} (hs : s ∉ Ioi b) : deriv ξ s + B s (ξ s) = 0 := by
    rw [hoff' (fun _ ↦ id) hs, hoff hs, map_zero, add_zero]
  have h₄ : (fun s ↦ √(w.weight s) • (deriv ξ s + B s (ξ s))) = fun s ↦
      √(tailWeight v 1 a s) • (deriv ξ s + B s (ξ s)) :=
    funext fun s ↦ by
      by_cases hs : s ∈ Ioi b
      · rw [hwt hs]
      · simp only [hη hs, smul_zero]
  have h₅ : (fun s ↦ w.weight s • w.proj s (deriv ξ s + B s (ξ s))) = fun s ↦
      tailWeight v 1 a s • (ℝ ∙ v s).starProjection (deriv ξ s + B s (ξ s)) :=
    funext fun s ↦ by
      by_cases hs : s ∈ Ioi b
      · rw [hwt hs, (ha s (by linarith [hs.out])).2.2]
      · simp only [hη hs, map_zero, smul_zero]
  simp only [add_apply, TestFunction.lineDerivOp_one_apply_eq_deriv,
    TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]
  rw [h₁, h₂, h₃, h₄, h₅]
  exact h ξ (ξ.contDiff.of_le (by simp)) ξ.hasCompactSupport hξ

/-- **The dichotomy across the kernel of a fold end.** Let `B₀` be a symmetric operator on a
finite-dimensional space with `B₀ e = 0` and kernel in the line spanned by `e`. Then the restriction
`A` of `-B₀` to the orthogonal complement of `e` has an exponential dichotomy. The complement is
presented as a space `X` with an isometry `ι` onto it, as in
`TauCeti.DegenerateEndWeight.exists_forall_norm_toWeightedSobolev_le_of_dichotomy`. -/
private theorem exists_dichotomy_orthogonal_of_ker_le.{u} {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {B₀ : E →L[ℝ] E} {e : E}
    (hB₀ : (B₀ : E →ₗ[ℝ] E).IsSymmetric) (hBe : B₀ e = 0) (hker : B₀.ker ≤ ℝ ∙ e) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (ι : X ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ) (A P : X →L[ℝ] X) (K α : ℝ≥0),
      (∀ x, (ι (A x) : E) = -B₀ (ι x)) ∧ 0 < α ∧ Commute A P ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, ‖exp (t • A) (P x)‖ ≤ K * Real.exp (-α * t) * ‖x‖) ∧
      ∀ t : ℝ, t ≤ 0 → ∀ x, ‖exp (t • A) (x - P x)‖ ≤ K * Real.exp (α * t) * ‖x‖ := by
  have hmem : ∀ x ∈ (ℝ ∙ e)ᗮ, B₀ x ∈ (ℝ ∙ e)ᗮ :=
    hB₀.orthogonalComplement_mem_invtSubmodule (p := ℝ ∙ e) fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      simp [hBe]
  have hinj' : Function.Injective (B₀.restrict hmem) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦ by
      have h : B₀ (x : E) = 0 := by
        rw [← ContinuousLinearMap.coe_restrict_apply hmem, hx, ZeroMemClass.coe_zero]
      exact Subtype.ext ((ℝ ∙ e).inf_orthogonal_eq_bot.le ⟨hker h, x.property⟩)
  obtain ⟨P, -, hAP, K, α, -, hα, hs, hu⟩ :=
    (ContinuousLinearMap.hasLyapunovForm_of_isSymmetric_of_injective
      (hB₀.restrict_invariant hmem) hinj').neg.exists_projection_exponential_bounds
  exact ⟨(ℝ ∙ e)ᗮ, inferInstance, inferInstance, FiniteDimensional.completeSpace ℝ _,
    LinearIsometryEquiv.refl ℝ _, -B₀.restrict hmem, P, K, α, fun _ ↦ by simp, hα, hAP, hs, hu⟩

/-- **The semi-Fredholm estimate near a fold end.** Let the velocity `v = u_s` of a trajectory in a
finite-dimensional space be `C¹`, with the fold estimates `‖v s‖ ≍ s⁻²` and `v' = O(s⁻³)` at `+∞`
and with directions `v s / ‖v s‖` converging to `e`, and let `w` be weight data that near `+∞` has
the weight `‖v‖⁻¹` and the longitudinal projections onto the lines `ℝ ∙ v s`. Let `B` be a smooth
family of operators that near `+∞` are symmetric and solved by the velocity, `v' + B v = 0`, and
whose limit at `+∞` has its kernel in the line spanned by `e`. Then for `1 < q < ∞` there are `b`
and `C` with `‖ξ‖_{W_u} ≤ C ‖ξ' + B ξ‖_{L_u}` for every test function `ξ` supported in `(b, ∞)`. -/
theorem exists_forall_norm_toWeightedSobolev_le_of_fold [FiniteDimensional ℝ E]
    (w : DegenerateEndWeight E) (hw : w.weight =ᶠ[atTop] fun s ↦ ‖v s‖⁻¹)
    (hwP : w.proj =ᶠ[atTop] fun s ↦ (ℝ ∙ v s).starProjection)
    (hv : ContDiff ℝ 1 v) (hB : ContDiff ℝ ∞ B)
    (hBsymm : ∀ᶠ s in atTop, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ᶠ s in atTop, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e)) (htop : Tendsto B atTop (𝓝 B₀))
    (hker : B₀.ker ≤ ℝ ∙ e) (hq : 1 < q) (hq' : q ≠ ⊤) :
    ∃ b C : ℝ, ∀ ξ : 𝓓((⊤ : Opens ℝ), E), tsupport ξ ⊆ Ioi b →
      ‖w.toWeightedSobolev q ξ‖ ≤ C * ‖w.toWeightedLp q
        (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hB ξ)‖ := by
  have := FiniteDimensional.completeSpace ℝ E
  have hBe : B₀ e = 0 := (norm_eq_one_and_apply_eq_zero_of_tendsto_inv_norm_smul
    (eventually_ne_zero_of_inv_sq_isBigO hfold.2) (hBv.mono fun s hs ↦ by rw [hs, neg_neg])
    ((isBigO_norm_div_norm_inv hfold.2 hfold').trans_tendsto tendsto_inv_atTop_zero) htop he).2
  obtain ⟨X, _, _, _, ι, A, P, K, α, hA, hα, hAP, hs, hu⟩ := exists_dichotomy_orthogonal_of_ker_le
    (ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto htop hBsymm) hBe hker
  exact exists_forall_norm_toWeightedSobolev_le_of_dichotomy q w hw hwP hv hB hBsymm hBv hfold
    hfold' he htop hA hs hu hα hAP hq hq'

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
  obtain ⟨L, hL⟩ := hB.continuous.exists_forall_norm_le_of_tendsto hbot htop
  have hv' : deriv v =O[atBot] v :=
    deriv_isBigO_of_apply_eq_neg_deriv (.of_forall hL) (.of_forall hBv)
  obtain ⟨b, C, -, h⟩ := exists_forall_eLpNorm_sqrt_tailWeight_smul_add_le_of_dichotomy_atBot
    (a := a) (hv.differentiable (by simp)) (.of_forall hne) hv' hc hB.continuous hbot hs' hu' hα'
    hAP' hq.le
  obtain ⟨b', C', h'⟩ := exists_forall_norm_toWeightedSobolev_le_of_dichotomy q
    (ofVelocity v c a hv hne hc) (by simpa using tailWeight_eventuallyEq_atTop)
    (.of_forall fun s ↦ ofVelocity_proj hv hne hc s) (hv.of_le (by simp)) hB (.of_forall hBsymm)
    (.of_forall hBv) hfold hfold' he htop hA hs hu hα hAP hq hq'
  refine exists_forall_norm_le_mul_norm_add_norm_windowCLM _ q hB
    (linearizedCLM_toWeightedSobolev_ofVelocity q hv hne hc hB hL hBsymm hBv hfold.2 hfold')
    (b := b) (b' := b') (C := max C 0) (C' := C') (fun ξ hξ ↦ ?_) h'
  refine norm_toWeightedSobolev_le_of_eLpNorm_le _ q ?_
  simp only [ofVelocity_weight, ofVelocity_proj, add_apply,
    TestFunction.lineDerivOp_one_apply_eq_deriv, TestFunction.bilinLeftCLM_apply,
    ContinuousLinearMap.apply_apply]
  exact h ξ (ξ.contDiff.of_le (by simp)) ξ.hasCompactSupport hξ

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
  have hBe : B₀ e = 0 := (norm_eq_one_and_apply_eq_zero_of_tendsto_inv_norm_smul (.of_forall hne)
    (.of_forall fun s ↦ by rw [hBv, neg_neg])
    ((isBigO_norm_div_norm_inv hfold.2 hfold').trans_tendsto tendsto_inv_atTop_zero) htop he).2
  -- injective symmetric operators have Lyapunov forms, hence exponential dichotomies
  obtain ⟨X, _, _, _, ι, A, P, K, α, hA, hα, hAP, hs, hu⟩ :=
    exists_dichotomy_orthogonal_of_ker_le hB₀ hBe hker
  obtain ⟨P', -, hAP', K', α', -, hα', hs', hu'⟩ :=
    (ContinuousLinearMap.hasLyapunovForm_of_isSymmetric_of_injective hB₁
      hinj).neg.exists_projection_exponential_bounds
  obtain ⟨M, T, hM⟩ := exists_forall_norm_le_mul_norm_linearizedCLM_add_ofVelocity (a := a) q
    hv hne hc hB hBsymm hBv hfold hfold' he htop (by rwa [neg_neg]) hA hs hu hα hAP hs' hu' hα'
    hAP' hq hq'
  obtain ⟨M', R, hR, hM'⟩ := D.exists_compact_estimate_of_norm_le_mul_add_norm
    (isCompactOperator_windowCLM _ q (Metric.isBounded_Ioo _ _)) hM
  exact ⟨D.finiteDimensional_ker_of_compact_estimate hR hM', D.isClosed_range_of_compact_estimate
    hR hM'⟩

end DegenerateEndWeight

end TauCeti
