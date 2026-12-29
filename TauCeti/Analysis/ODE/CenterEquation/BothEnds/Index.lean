/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.BothEnds.Basic
public import TauCeti.Analysis.ODE.CenterEquation.LinearizedOperator
public import TauCeti.Analysis.ODE.TrajectoryOperator.HalfLine
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.InnerProductSpace.PointSpectrum.Kernel
import TauCeti.Analysis.InnerProductSpace.Projection.RankOne
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.ODE.CenterEquation.Index
import TauCeti.Analysis.ODE.CenterEquation.KernelCokernel
import TauCeti.Analysis.ODE.CenterEquation.Localization
import TauCeti.Analysis.ODE.CenterEquation.NegativeEnd
import TauCeti.Analysis.ODE.CenterEquation.SemiFredholm
import TauCeti.Analysis.ODE.CenterEquation.TailEstimateDirection
import TauCeti.Analysis.ODE.CenterEquation.Truncation
import TauCeti.Analysis.ODE.TrajectoryOperator.SolutionDecay

/-!
# The index of the linearized operator at two degenerate ends

Let `u` be a trajectory of a gradient flow with nonvanishing velocity `v = u_s`, and let `B` be the
smooth family of symmetric operators with `v' + B v = 0` along it, the Hessians. The files
`TauCeti.Analysis.ODE.CenterEquation.Index` and `TauCeti.Analysis.ODE.CenterEquation.NegativeEnd`
treat the linearized operator `∂_s + B : W_u → L_u` of a trajectory with one degenerate end, at `+∞`
and at `-∞`. This file treats a trajectory between two degenerate critical points, for the weight
data `TauCeti.DegenerateEndWeight.ofVelocityBothEnds`.

Suppose that `B` tends to `B₀` at `-∞` and to `B₁` at `+∞`, that the kernel of each limit is the
line of the limiting direction of the velocity there, and that `‖v‖ = Θ(s⁻²)` and `v' = O(|s|⁻³)` at
both ends.

* **Bounds.** The weight data varies slowly, and `σ ‖Π_L B‖ = σ ‖v'‖ / ‖v‖ ≤ K σ^{1/2}` on the whole
  line. So `∂_s + B` is bounded from `W_u` to `L_u`.
* **Closed range.** The two ends do not interact: near each of them the weight data is that of a
  degenerate tail, so the semi-Fredholm estimate of a fold end applies there
  (`TauCeti.DegenerateEndWeight.exists_forall_norm_toWeightedSobolev_le_of_fold`,
  `TauCeti.DegenerateEndWeight.exists_forall_norm_toWeightedSobolev_le_of_fold_atBot`). The two
  estimates are spliced with a compact error term.
* **Solutions.** At a fold end the solutions of `x' + B x = 0` that are sections of `W_u` are the
  square integrable ones. They decay exponentially up to a multiple of the velocity, so they form a
  space of dimension `n⁻(B₀) + 1` at `-∞` and `n⁺(B₁) + 1` at `+∞`, where `n⁻` and `n⁺` count
  negative and positive eigenvalues with multiplicity.

By the general formula `TauCeti.DegenerateEndWeight.index_eq_finrank_add_finrank_sub_finrank`,
`∂_s + B : W_u → L_u` is Fredholm for `1 < q < ∞`, of index

`ind (∂_s + B) = (n⁻(B₀) + 1) + (n⁺(B₁) + 1) - dim E = (n⁻(B₀) + 1) - n⁻(B₁)`.

A degenerate critical point thus contributes its upper Morse index `n⁻(B₀) + 1` at `-∞` and its
lower Morse index `n⁻(B₁)` at `+∞`, as it does when the other end is nondegenerate.

## Main results

* `TauCeti.DegenerateEndWeight.exists_bound_ofVelocityBothEnds_of_apply_eq_neg_deriv`: the bounds
  under which `∂_s + B : W_u → L_u` is defined by continuous extension.
* `TauCeti.DegenerateEndWeight.linearizedCLM_toWeightedSobolev_ofVelocityBothEnds`: the operator is
  `ξ ↦ ξ' + B ξ` on test functions.
* `TauCeti.DegenerateEndWeight.exists_evalCLM_eq_ofVelocityBothEnds`: smooth sections with the decay
  of the velocity at both ends lie in `W_u`.
* `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityBothEnds`: the operator is
  Fredholm.
* `TauCeti.DegenerateEndWeight.map_evalCLM_ker_linearizedCLM_ofVelocityBothEnds`,
  `TauCeti.DegenerateEndWeight.finrank_ker_linearizedCLM_ofVelocityBothEnds`: its kernel is
  identified with the space of square integrable solutions, by evaluation at `0`.
* `TauCeti.DegenerateEndWeight.toWeightedLp_mem_range_linearizedCLM_ofVelocityBothEnds_iff`: the
  test functions in its range.
* `TauCeti.DegenerateEndWeight.index_linearizedCLM_ofVelocityBothEnds`: its index.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and *II*, arXiv:math/0505013 (degenerate ends at birth–death
  points).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff Topology

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E} {K : ℝ}
  {e₀ e₁ : E} {B : ℝ → E →L[ℝ] E} {B₀ B₁ : E →L[ℝ] E}

/-! ### The bounded operator -/

/-- **The bounds for the linearized operator along two degenerate ends.** Let the velocity `v = u_s`
of a trajectory be smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and
`v' = O(|s|⁻³)` at both ends, and let `B` be a bounded family of symmetric operators that the
velocity solves, `v' + B v = 0`. Then the weight data
`TauCeti.DegenerateEndWeight.ofVelocityBothEnds` varies slowly, `B` is bounded and its longitudinal
part is small, all with one constant. These are the hypotheses of the general statements on
`TauCeti.DegenerateEndWeight.linearizedCLM`. -/
theorem exists_bound_ofVelocityBothEnds_of_apply_eq_neg_deriv (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    let w := ofVelocityBothEnds v hv hne
    ∃ K', (∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K' * √(w.weight s)) ∧
      (∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K' * √(w.weight s)) ∧ (∀ s, ‖B s‖ ≤ K') ∧
      ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K' * √(w.weight s) := by
  intro w
  obtain ⟨K₁, hK₁⟩ := exists_forall_norm_deriv_mul_inv_norm_mul_sqrt_inv_norm_le
    (hv.of_le (by simp)) hne hfold hfold' hfoldBot hfoldBot'
  obtain ⟨K₂, hρ, hP⟩ := exists_bound_ofVelocityBothEnds hv hne hfold hfold' hfoldBot hfoldBot'
  have hmul (s : ℝ) {k : ℝ} (h : k ≤ max K (max K₁ K₂)) :
      k * √(w.weight s) ≤ max K (max K₁ K₂) * √(w.weight s) :=
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  refine ⟨max K (max K₁ K₂), fun s ↦ (hρ s).trans (hmul s (by simp)),
    fun s ↦ (hP s).trans (hmul s (by simp)), fun s ↦ (hBK s).trans (le_max_left _ _), fun s ↦ ?_⟩
  refine le_trans ?_ (hmul s (k := K₁) (by simp))
  -- `σ ‖Π_L B‖ = σ ‖v'‖ / ‖v‖`, and `σ = σ^{1/2} σ^{1/2}`
  simp only [w, ofVelocityBothEnds_weight, ofVelocityBothEnds_proj]
  rw [(hB s).norm_starProjection_singleton_comp, hBv, norm_neg, div_eq_mul_inv]
  calc ‖v s‖⁻¹ * (‖deriv v s‖ * ‖v s‖⁻¹)
      = ‖deriv v s‖ * ‖v s‖⁻¹ * √‖v s‖⁻¹ * √‖v s‖⁻¹ := by
        rw [mul_assoc _ √‖v s‖⁻¹, Real.mul_self_sqrt (inv_nonneg.2 (norm_nonneg _)), mul_comm]
    _ ≤ K₁ * √‖v s‖⁻¹ := mul_le_mul_of_nonneg_right (hK₁ s) (Real.sqrt_nonneg _)

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The linearized operator `∂_s + B : W_u → L_u` on test functions along two degenerate ends.**
Under the hypotheses of
`TauCeti.DegenerateEndWeight.exists_bound_ofVelocityBothEnds_of_apply_eq_neg_deriv`, the operator
`TauCeti.DegenerateEndWeight.linearizedCLM` is `ξ ↦ ξ' + B ξ` on test functions. -/
theorem linearizedCLM_toWeightedSobolev_ofVelocityBothEnds [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hBs : ContDiff ℝ ∞ B) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    (ofVelocityBothEnds v hv hne).linearizedCLM q hBs
        ((ofVelocityBothEnds v hv hne).toWeightedSobolev q ξ) =
      (ofVelocityBothEnds v hv hne).toWeightedLp q
        (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hBs ξ) := by
  obtain ⟨K', hρ, hP, hBK', hPB⟩ := exists_bound_ofVelocityBothEnds_of_apply_eq_neg_deriv hv hne hBK
    hB hBv hfold hfold' hfoldBot hfoldBot'
  exact (ofVelocityBothEnds v hv hne).linearizedCLM_toWeightedSobolev q hBs hρ hP hBK' hPB ξ

/-! ### The sections of `W_u` -/

/-- **The sections of `W_u` are bounded where the velocity is.** For the weight `‖v‖⁻¹` of two
degenerate ends, if the velocity `v` is `O(1)` along a filter, then so is the section of every
element of `W_u`. -/
theorem isBigO_evalCLM_one_ofVelocityBothEnds [CompleteSpace E] {l : Filter ℝ}
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hbdd : v =O[l] fun _ ↦ (1 : ℝ))
    (x : (ofVelocityBothEnds v hv hne).weightedSobolev q) :
    (fun s ↦ (ofVelocityBothEnds v hv hne).evalCLM q s x) =O[l] fun _ ↦ (1 : ℝ) := by
  obtain ⟨K, hK, hvK⟩ := hbdd.exists_pos
  refine isBigO_evalCLM_one _ q (inv_pos.2 hK) ?_ x
  filter_upwards [hvK.bound] with s hs
  rw [ofVelocityBothEnds_weight]
  exact inv_anti₀ (norm_pos_iff.2 (hne s)) (by simpa using hs)

/-- **Sections of translation order at two degenerate ends lie in `W_u`.** Let the velocity `v` of a
trajectory be smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and
`v' = O(|s|⁻³)` at both ends. Then, for `1 < q < ∞`, every smooth `f` with `f = O(s⁻²)` and
`f' = O(|s|⁻³)` at both ends, the decay of the velocity, is the section of an element of `W_u`. -/
theorem exists_evalCLM_eq_ofVelocityBothEnds [CompleteSpace E] (hq : 1 < q) (hq' : q ≠ ⊤)
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hfO : f =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹) (hf'O : deriv f =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfO' : f =O[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹) (hf'O' : deriv f =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ x : (ofVelocityBothEnds v hv hne).weightedSobolev q, ∀ s,
      (ofVelocityBothEnds v hv hne).evalCLM q s x = f s := by
  set w := ofVelocityBothEnds v hv hne
  have hw (l : Filter ℝ) : w.weight =ᶠ[l] fun s ↦ ‖v s‖⁻¹ :=
    .of_forall (ofVelocityBothEnds_weight hv hne)
  have hwP (l : Filter ℝ) : w.proj =ᶠ[l] fun s ↦ (ℝ ∙ v s).starProjection :=
    .of_forall (ofVelocityBothEnds_proj hv hne)
  have hvd (l : Filter ℝ) : ∀ᶠ s in l, DifferentiableAt ℝ v s :=
    .of_forall (hv.differentiable (by simp))
  -- split `f` into a part living near `+∞` and one living near `-∞`
  have hψ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  set f₁ : ℝ → E := fun s ↦ Real.smoothTransition s • f s
  set f₂ : ℝ → E := fun s ↦ (1 - Real.smoothTransition s) • f s
  have hf₁ : ContDiff ℝ ∞ f₁ := hψ.smul hf
  have hf₂ : ContDiff ℝ ∞ f₂ := (contDiff_const.sub hψ).smul hf
  have h₁ : f₁ =ᶠ[atTop] f := (eventually_gt_atTop 1).mono fun s hs ↦ by
    simp [f₁, Real.smoothTransition.one_of_one_le hs.le]
  have h₂ : f₂ =ᶠ[atBot] f := (eventually_lt_atBot 0).mono fun s hs ↦ by
    simp [f₂, Real.smoothTransition.zero_of_nonpos hs.le]
  obtain ⟨x, hx, hx₀, -⟩ := exists_mem_weightedSobolev_of_eventuallyEq_atTop q hq hq' w (hw _)
    (hwP _) (hvd _) hfold hfold' hf₁ (b := 0)
    (fun s hs ↦ by simp [f₁, Real.smoothTransition.zero_of_nonpos hs.le])
    (hfO.congr' h₁.symm .rfl) (hf'O.congr' h₁.deriv_atTop.symm .rfl)
  obtain ⟨y, hy⟩ := exists_evalCLM_eq_of_eventuallyEq_atBot q hq hq' w (hw _) (hwP _) (hvd _)
    hfoldBot hfoldBot' hf₂ (b := 1)
    (fun s hs ↦ by simp [f₂, Real.smoothTransition.one_of_one_le (le_of_lt hs)])
    (hfO'.congr' h₂.symm .rfl) (hf'O'.congr' h₂.deriv_atBot.symm .rfl)
  refine ⟨⟨x, hx⟩ + y, fun s ↦ ?_⟩
  rw [map_add, evalCLM_eq_of_ae_eq _ q hf₁.continuous hx₀, hy, ← add_smul, add_sub_cancel, one_smul]

/-! ### The Fredholm property and the index -/

variable {q} [FiniteDimensional ℝ E]

/-- **The linearized operator at two fold ends is Fredholm.** Let `u` be a trajectory in a
finite-dimensional space with nonvanishing velocity `v`, between two fold ends: the symmetric
operators `B s` with `v' + B v = 0` have limits `B₀` at `-∞` and `B₁` at `+∞`, whose kernels are the
lines of the limiting directions `e₀` and `e₁` of `v`, and at both ends `‖v‖ = Θ(s⁻²)` and
`v' = O(|s|⁻³)`. Then `∂_s + B : W_u → L_u` is Fredholm for `1 < q < ∞`. -/
theorem isFredholm_linearizedCLM_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfoldBot : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heBot : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e₀))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hkerBot : B₀.ker ≤ ℝ ∙ e₀)
    (hfoldTop : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldTop' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heTop : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e₁))
    (htop : Tendsto B atTop (𝓝 B₁)) (hkerTop : B₁.ker ≤ ℝ ∙ e₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocityBothEnds v hv hne).linearizedCLM q hB).IsFredholm := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hBL⟩ := hB.continuous.exists_forall_norm_le_of_tendsto hbot htop
  obtain ⟨K, hρ, hP, hBK, hPB⟩ := exists_bound_ofVelocityBothEnds_of_apply_eq_neg_deriv hv hne hBL
    hBsymm hBv hfoldTop.2 hfoldTop' hfoldBot.2 hfoldBot'
  set w := ofVelocityBothEnds v hv hne
  have hw (l : Filter ℝ) : w.weight =ᶠ[l] fun s ↦ ‖v s‖⁻¹ :=
    .of_forall (ofVelocityBothEnds_weight hv hne)
  have hwP (l : Filter ℝ) : w.proj =ᶠ[l] fun s ↦ (ℝ ∙ v s).starProjection :=
    .of_forall (ofVelocityBothEnds_proj hv hne)
  -- the semi-Fredholm estimates near the two ends, spliced with a compact error term
  obtain ⟨b, C, h⟩ := exists_forall_norm_toWeightedSobolev_le_of_fold_atBot q w (hw _) (hwP _)
    (hv.of_le (by simp)) hB (.of_forall hBsymm) (.of_forall hBv) hfoldBot hfoldBot' heBot hbot
    hkerBot hq hq'
  obtain ⟨b', C', h'⟩ := exists_forall_norm_toWeightedSobolev_le_of_fold q w (hw _) (hwP _)
    (hv.of_le (by simp)) hB (.of_forall hBsymm) (.of_forall hBv) hfoldTop hfoldTop' heTop htop
    hkerTop hq hq'
  obtain ⟨M, T, hM⟩ := exists_forall_norm_le_mul_norm_add_norm_windowCLM w q hB
    (w.linearizedCLM_toWeightedSobolev q hB hρ hP hBK hPB) h h'
  obtain ⟨M', R, hR, hM'⟩ := (w.linearizedCLM q hB).exists_compact_estimate_of_norm_le_mul_add_norm
    (isCompactOperator_windowCLM _ q (Metric.isBounded_Ioo _ _)) hM
  exact (w.isFredholm_linearizedCLM_iff_isClosed_range q hB hρ hP hBK hPB).2
    ((w.linearizedCLM q hB).isClosed_range_of_compact_estimate hR hM')

omit [FiniteDimensional ℝ E] in
/-- **The two ends of the trajectory.** Along a trajectory between two fold ends, the limits of `B`
are symmetric and their kernels are lines. -/
private theorem ends_ofVelocityBothEnds (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfoldBot : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heBot : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e₀))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hkerBot : B₀.ker ≤ ℝ ∙ e₀)
    (hfoldTop : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldTop' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heTop : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e₁))
    (htop : Tendsto B atTop (𝓝 B₁)) (hkerTop : B₁.ker ≤ ℝ ∙ e₁) :
    (B₀ : E →ₗ[ℝ] E).IsSymmetric ∧ (B₁ : E →ₗ[ℝ] E).IsSymmetric ∧
      Module.finrank ℝ (LinearMap.ker (B₀ : E →ₗ[ℝ] E)) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (B₁ : E →ₗ[ℝ] E)) = 1 := by
  refine ⟨ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto hbot (.of_forall hBsymm),
    ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto htop (.of_forall hBsymm), ?_,
    finrank_ker_eq_one_of_fold (.of_forall fun s ↦ by rw [hBv, neg_neg]) hfoldTop.2 hfoldTop' htop
      heTop hkerTop⟩
  -- the end at `-∞` in the reversed coordinate
  obtain ⟨h, h'⟩ := isBigO_deriv_comp_neg_of_fold_atBot hfoldBot.2 hfoldBot'
  rw [← LinearMap.ker_neg, ← ContinuousLinearMap.toLinearMap_neg]
  exact finrank_ker_eq_one_of_fold (v := fun s ↦ v (-s)) (B := fun s ↦ -B (-s))
    (.of_forall fun s ↦ by rw [apply_eq_neg_deriv_comp_neg (hBv (-s)), neg_neg]) h h'
    (hbot.comp tendsto_neg_atTop_atBot).neg (heBot.comp tendsto_neg_atTop_atBot)
    fun x hx ↦ hkerBot (by simpa using hx)

/-- **The solutions met by `W_u` at its two ends.** Along a trajectory between two fold ends, the
linearized operator is `∂_s + B` in weak form, a section of `W_u` that is a solution near an end is
square integrable there, and conversely every smooth function that is a square integrable solution
near each end is a section of `W_u`. -/
private theorem sections_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfoldBot : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heBot : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e₀))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hkerBot : B₀.ker ≤ ℝ ∙ e₀)
    (hfoldTop : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldTop' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heTop : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e₁))
    (htop : Tendsto B atTop (𝓝 B₁)) (hkerTop : B₁.ker ≤ ℝ ∙ e₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    let w := ofVelocityBothEnds v hv hne
    (∀ (x : w.weightedSobolev q) (b b' : ℝ), ∫ s in b..b', (√(w.weight s))⁻¹ •
      (w.linearizedCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b' x - w.evalCLM q b x + ∫ s in b..b', B s (w.evalCLM q s x)) ∧
    (∀ (x : w.weightedSobolev q) (y : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s y) →
        y ∈ squareIntegrableSolutionsOn B (Iio 0)) ∧
    (∀ (x : w.weightedSobolev q) (y : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s y) →
        y ∈ squareIntegrableSolutionsOn B (Ioi 0)) ∧
    ∀ f : ℝ → E, ContDiff ℝ ∞ f → ∀ y ∈ squareIntegrableSolutionsOn B (Iio 0),
      ∀ y' ∈ squareIntegrableSolutionsOn B (Ioi 0),
      f =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s y) →
      f =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s y') →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = f s := by
  have := FiniteDimensional.completeSpace ℝ E
  intro w
  obtain ⟨hB₀, hB₁, hk₀, hk₁⟩ := ends_ofVelocityBothEnds hBsymm hBv hfoldBot hfoldBot' heBot hbot
    hkerBot hfoldTop hfoldTop' heTop htop hkerTop
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  obtain ⟨L, hBL⟩ := hB.continuous.exists_forall_norm_le_of_tendsto hbot htop
  obtain ⟨K, hρ, hP, hBK, hPB⟩ := exists_bound_ofVelocityBothEnds_of_apply_eq_neg_deriv hv hne hBL
    hBsymm hBv hfoldTop.2 hfoldTop' hfoldBot.2 hfoldBot'
  have hvBot : v =O[atBot] fun _ ↦ (1 : ℝ) := hfoldBot.1.of_norm_left.trans (by
    simpa [Function.comp_def] using ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.isBigO_one
      ℝ).comp_tendsto (tendsto_neg_atBot_atTop (G := ℝ)))
  have hvTop : v =O[atTop] fun _ ↦ (1 : ℝ) := hfoldTop.1.of_norm_left.trans
    ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.isBigO_one ℝ)
  refine ⟨w.intervalIntegral_inv_sqrt_weight_smul_linearizedCLM q hB hρ hP hBK hPB,
    fun x y h ↦ ?_, fun x y h ↦ ?_, fun f hf y hy y' hy' h h' ↦ ?_⟩
  · exact (mem_squareIntegrableSolutionsOn_Iio_iff_isBigO_one_of_isTheta hB.continuous hB₀ hvd hBv
      hfoldBot hbot hk₀.le).2
        ((isBigO_evalCLM_one_ofVelocityBothEnds q hv hne hvBot x).congr' h .rfl)
  · exact (mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_isTheta hB.continuous hB₁ hvd hBv
      hfoldTop htop hk₁.le).2
        ((isBigO_evalCLM_one_ofVelocityBothEnds q hv hne hvTop x).congr' h .rfl)
  · obtain ⟨h₁, h₂⟩ := isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Iio_of_isTheta
      hB.continuous hB₀ hvd hBv hfoldBot hfoldBot' hbot hk₀.le hy
    obtain ⟨h₃, h₄⟩ := isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Ioi_of_isTheta
      hB.continuous hB₁ hvd hBv hfoldTop hfoldTop' htop hk₁.le hy'
    exact exists_evalCLM_eq_ofVelocityBothEnds q hq hq' hv hne hfoldTop.2 hfoldTop' hfoldBot.2
      hfoldBot' hf (h₃.congr' h'.symm .rfl) (h₄.congr' h'.deriv_atTop.symm .rfl)
      (h₁.congr' h.symm .rfl) (h₂.congr' h.deriv_atBot.symm .rfl)

/-- **The kernel of the linearized operator at two fold ends.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityBothEnds`, evaluation at `0` maps
the kernel of `∂_s + B : W_u → L_u` onto the space of initial values of the square integrable
solutions of `x' + B x = 0` on the line, injectively by
`TauCeti.DegenerateEndWeight.injOn_evalCLM_ker`. -/
theorem map_evalCLM_ker_linearizedCLM_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfoldBot : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heBot : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e₀))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hkerBot : B₀.ker ≤ ℝ ∙ e₀)
    (hfoldTop : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldTop' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heTop : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e₁))
    (htop : Tendsto B atTop (𝓝 B₁)) (hkerTop : B₁.ker ≤ ℝ ∙ e₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocityBothEnds v hv hne).linearizedCLM q hB).ker.map
        ((ofVelocityBothEnds v hv hne).evalCLM q 0 :
          (ofVelocityBothEnds v hv hne).weightedSobolev q →ₗ[ℝ] E) =
      squareIntegrableSolutions B := by
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocityBothEnds hv hne hB hBsymm hBv hfoldBot
    hfoldBot' heBot hbot hkerBot hfoldTop hfoldTop' heTop htop hkerTop hq hq'
  rw [map_evalCLM_ker_eq_inf hB hD hU hS hUS,
    squareIntegrableSolutionsOn_Iio_inf_Ioi hB.continuous]

/-- **The dimension of the kernel of the linearized operator at two fold ends.** Under the
hypotheses of `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityBothEnds`, the kernel
of `∂_s + B : W_u → L_u` has the dimension of the space of square integrable solutions of
`x' + B x = 0` on the line. -/
theorem finrank_ker_linearizedCLM_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfoldBot : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heBot : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e₀))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hkerBot : B₀.ker ≤ ℝ ∙ e₀)
    (hfoldTop : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldTop' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heTop : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e₁))
    (htop : Tendsto B atTop (𝓝 B₁)) (hkerTop : B₁.ker ≤ ℝ ∙ e₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    Module.finrank ℝ ((ofVelocityBothEnds v hv hne).linearizedCLM q hB).ker =
      Module.finrank ℝ (squareIntegrableSolutions B) := by
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocityBothEnds hv hne hB hBsymm hBv hfoldBot
    hfoldBot' heBot hbot hkerBot hfoldTop hfoldTop' heTop htop hkerTop hq hq'
  rw [finrank_ker_eq_finrank_inf hB hD hU hS hUS,
    squareIntegrableSolutionsOn_Iio_inf_Ioi hB.continuous]

/-- **The range of the linearized operator at two fold ends.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityBothEnds`, a test function `η` lies
in the range of `∂_s + B : W_u → L_u` if and only if `∫ Ψ η`, for the inverse `Ψ` of the propagator
of `x' + B x = 0`, is the sum of an initial value of a solution square integrable on `(-∞, 0)` and
of one square integrable on `(0, ∞)`. -/
theorem toWeightedLp_mem_range_linearizedCLM_ofVelocityBothEnds_iff
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfoldBot : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heBot : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e₀))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hkerBot : B₀.ker ≤ ℝ ∙ e₀)
    (hfoldTop : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldTop' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heTop : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e₁))
    (htop : Tendsto B atTop (𝓝 B₁)) (hkerTop : B₁.ker ≤ ℝ ∙ e₁)
    (hq : 1 < q) (hq' : q ≠ ⊤)
    (η : 𝓓((⊤ : Opens ℝ), E)) :
    haveI := FiniteDimensional.completeSpace ℝ E
    (ofVelocityBothEnds v hv hne).toWeightedLp q η ∈
        ((ofVelocityBothEnds v hv hne).linearizedCLM q hB).range ↔
      ∫ s, dysonSeries B s (η s) ∈
        squareIntegrableSolutionsOn B (Iio 0) ⊔ squareIntegrableSolutionsOn B (Ioi 0) := by
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocityBothEnds hv hne hB hBsymm hBv hfoldBot
    hfoldBot' heBot hbot hkerBot hfoldTop hfoldTop' heTop htop hkerTop hq hq'
  exact toWeightedLp_mem_range_iff_integral_mem_sup hB hD hU hS hUS η

/-- **The index of the linearized operator at two fold ends.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityBothEnds`, the index of
`∂_s + B : W_u → L_u` is the number of negative eigenvalues of the limit `B₀` at `-∞`, plus one,
minus the number of negative eigenvalues of the limit `B₁` at `+∞`, both counted with multiplicity.
The zero eigenvalue is counted as negative at `-∞` and not at `+∞`: this is the index of a path of
operators from `B₀ - ε` to `B₁ + ε`, for small `ε > 0`. -/
theorem index_linearizedCLM_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfoldBot : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heBot : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e₀))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hkerBot : B₀.ker ≤ ℝ ∙ e₀)
    (hfoldTop : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfoldTop' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (heTop : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e₁))
    (htop : Tendsto B atTop (𝓝 B₁)) (hkerTop : B₁.ker ≤ ℝ ∙ e₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocityBothEnds v hv hne).linearizedCLM q hB).index =
      (Module.finrank ℝ (Module.End.pointSpectralSubspace (B₀ : E →ₗ[ℝ] E) (Iio 0)) : ℤ) + 1 -
        Module.finrank ℝ (Module.End.pointSpectralSubspace (B₁ : E →ₗ[ℝ] E) (Iio 0)) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocityBothEnds hv hne hB hBsymm hBv hfoldBot
    hfoldBot' heBot hbot hkerBot hfoldTop hfoldTop' heTop htop hkerTop hq hq'
  obtain ⟨hB₀, hB₁, hk₀, hk₁⟩ := ends_ofVelocityBothEnds hBsymm hBv hfoldBot hfoldBot' heBot hbot
    hkerBot hfoldTop hfoldTop' heTop htop hkerTop
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  -- the dimensions of the unstable space at `-∞` and of the stable space at `+∞`
  have hdimU := finrank_squareIntegrableSolutionsOn_Iio_of_isTheta hB.continuous hB₀ hvd hBv
    hfoldBot hbot hk₀.le
  have hdimS := finrank_squareIntegrableSolutionsOn_Ioi_of_isTheta hB.continuous hB₁ hvd hBv
    hfoldTop htop hk₁.le
  have hcount :=
    hB₁.finrank_pointSpectralSubspace_Iio_add_finrank_ker_add_finrank_pointSpectralSubspace_Ioi
  rw [index_eq_finrank_add_finrank_sub_finrank hB hD hU hS hUS
    (isFredholm_linearizedCLM_ofVelocityBothEnds hv hne hB hBsymm hBv hfoldBot hfoldBot' heBot hbot
      hkerBot hfoldTop hfoldTop' heTop htop hkerTop hq hq').isClosed_range]
  omega

end DegenerateEndWeight

end TauCeti
