/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Yudovich
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Flow
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Lagrangian
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Planar
import TauCeti.Analysis.PDE.Incompressible.VolumePreservation
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# Existence of Yudovich solutions of the two-dimensional Euler equations

For every initial vorticity `ω₀ ∈ L¹ ∩ L^∞` on an oriented Euclidean plane and every time interval
`[a, b]` there is a Yudovich solution `ω` of the vorticity equation with initial value `ω₀`
(`Orientation.exists_isYudovichSolution`). It is Lagrangian: the flow `φ` of its velocity
`u t = ω t ⋆ K` consists of area-preserving homeomorphisms and carries the initial vorticity,
`ω t ∘ φ t = ω₀` almost everywhere. The theorem also records that each `ω t` has the `L¹` norm
and the `L^∞` bound of `ω₀` and that `u` is continuous in time. These are the hypotheses of the
uniqueness theorem `Orientation.eqOn_of_isFlowOn_convolution_biotSavartKernel`, so among
Lagrangian solutions with these properties the flow, and hence `ω t` almost everywhere, is unique:
this is Yudovich's theorem in Lagrangian form.

## The construction

The solution is a fixed point of the map that sends a flow `φ` to the flow of the velocity of the
vorticity it carries, `(ω₀ ∘ (φ t)⁻¹) ⋆ K`. Starting from the identity, Picard iteration gives
flows `φₙ`. The velocities of carried vorticities are bounded by `V = √(2 A M / π)` and
log-Lipschitz with constant `7 (A + M)`, where `A = ∫ |ω₀|` and `M` bounds `|ω₀|`, so each step
is defined by `Orientation.exists_isFlowOn_convolution_biotSavartKernel`.

Convergence rests on the stability estimate
`Orientation.norm_convolution_biotSavartKernel_sub_le_of_dist_le`: if two area-preserving maps
carry `ω₀` and lie within `δ` of each other everywhere, then their velocities differ by at most
`26 (A + M) δ (1 + log⁺ δ⁻¹)`. Writing `D N t` for the largest distance between `φₙ t` and
`φₘ t` over `n, m ≥ N`, it follows that `D (N + 1) t ≤ ∫_a^t 33 (A + M) ℓ (D N s) ds` with
`ℓ r = r (1 + log⁺ r⁻¹)`. Osgood's lemma for decreasing sequences
(`TauCeti.tendstoUniformlyOn_zero_of_le_integral_mul_one_add_posLog_inv`) shows that `D N → 0`
uniformly, so the velocities converge uniformly to a field `u`. The limit `u` is bounded,
log-Lipschitz and divergence-free (`TauCeti.IsSolenoidalOn.of_tendsto`), so its flow `φ`
preserves area; the flows `φₙ` converge to it
(`TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith`), and the stability estimate again
identifies `u` with the velocity carried by `φ`.

The vorticity `ω t x = ω₀ ((φ t)⁻¹ x)` is jointly measurable in `(t, x)`: the map
`(t, x) ↦ (t, φ t x)` is a continuous bijection of `ℝ × E` (after clamping `t` to `[a, b]`), hence
a measurable embedding by the Lusin–Souslin theorem (`Continuous.measurableEmbedding`). The
weak form of the vorticity equation then comes from
`Orientation.isYudovichSolution_of_isFlowOn`.

## References

* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, Zh. Vychisl. Mat. i
  Mat. Fiz. 3 (1963), 1032–1066.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2.
* C. Marchioro, M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer, 1994, Chapter 2.
* G. Crippa, G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow in
  localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Real Set TauCeti
open scoped Convolution ENNReal NNReal Topology

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {g : E → ℝ} {M V a b t : ℝ} {φ ψ : ℝ → E → E}

/-- The velocity at time `t` of the vorticity `g` carried by the flow `φ`, namely
`(g ∘ (φ t)⁻¹) ⋆ K`. -/
private def carriedVelocity (g : E → ℝ) (φ : ℝ → E → E) (t : ℝ) : E → E :=
  (g ∘ invFun (φ t)) ⋆[lsmul ℝ ℝ] o.biotSavartKernel

/-- The flows on which the Picard iteration runs: they start at the identity, their time maps are
area-preserving homeomorphisms, and their trajectories move with speed at most `V`. -/
private structure IsAdmissibleFlow (V a b : ℝ) (φ : ℝ → E → E) : Prop where
  initial (x : E) : φ a x = x
  homeomorph : ∀ t ∈ Icc a b, ∃ e : E ≃ₜ E, (e : E → E) = φ t ∧ MeasurePreserving e
  dist_le : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x, dist (φ t x) (φ s x) ≤ V * |t - s|

/-- The time maps of an admissible flow preserve area. -/
private lemma IsAdmissibleFlow.measurePreserving (hφ : IsAdmissibleFlow V a b φ)
    (ht : t ∈ Icc a b) : MeasurePreserving (φ t) := by
  obtain ⟨e, he, hmp⟩ := hφ.homeomorph t ht
  exact he ▸ hmp

/-- The inverse of a time map of an admissible flow is an area-preserving homeomorphism. -/
private lemma IsAdmissibleFlow.exists_invFun_eq (hφ : IsAdmissibleFlow V a b φ)
    (ht : t ∈ Icc a b) : ∃ e : E ≃ₜ E, invFun (φ t) = e ∧ MeasurePreserving e := by
  obtain ⟨e, he, hmp⟩ := hφ.homeomorph t ht
  refine ⟨e.symm, ?_,
    by simpa using MeasurePreserving.symm e.toMeasurableEquiv (by simpa using hmp)⟩
  rw [← he]
  exact invFun_eq_of_injective_of_rightInverse e.injective e.apply_symm_apply

/-- The vorticity carried by an admissible flow is integrable. -/
private lemma IsAdmissibleFlow.integrable_carried (hg : Integrable g)
    (hφ : IsAdmissibleFlow V a b φ) (ht : t ∈ Icc a b) : Integrable (g ∘ invFun (φ t)) := by
  obtain ⟨e, he, hmp⟩ := hφ.exists_invFun_eq ht
  rw [he]
  exact hmp.integrable_comp_of_integrable hg

/-- The vorticity carried by an admissible flow has the `L¹` norm of `g`. -/
private lemma IsAdmissibleFlow.integral_norm_carried (hφ : IsAdmissibleFlow V a b φ)
    (ht : t ∈ Icc a b) : ∫ y, ‖(g ∘ invFun (φ t)) y‖ = ∫ y, ‖g y‖ := by
  obtain ⟨e, he, hmp⟩ := hφ.exists_invFun_eq ht
  rw [he]
  exact hmp.integral_comp e.measurableEmbedding fun y ↦ ‖g y‖

/-- The vorticity carried by an admissible flow has the `L^∞` bound of `g`. -/
private lemma IsAdmissibleFlow.ae_norm_carried_le (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hφ : IsAdmissibleFlow V a b φ) (ht : t ∈ Icc a b) : ∀ᵐ y, ‖(g ∘ invFun (φ t)) y‖ ≤ M := by
  obtain ⟨e, he, hmp⟩ := hφ.exists_invFun_eq ht
  rw [he]
  exact hmp.quasiMeasurePreserving.ae hM

/-- The vorticity carried by an admissible flow is carried back to `g` by the flow. -/
private lemma IsAdmissibleFlow.carried_apply (hφ : IsAdmissibleFlow V a b φ) (ht : t ∈ Icc a b)
    (x : E) : (g ∘ invFun (φ t)) (φ t x) = g x := by
  obtain ⟨e, he, -⟩ := hφ.homeomorph t ht
  rw [comp_apply, leftInverse_invFun (he ▸ e.injective) x]

/-- The carried velocity is bounded by `√(2 A M / π)`. -/
private lemma norm_carriedVelocity_le (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hφ : IsAdmissibleFlow V a b φ) (ht : t ∈ Icc a b) (p : E) :
    ‖o.carriedVelocity g φ t p‖ ≤ √(2 * (∫ y, ‖g y‖) * M / π) := by
  have h := o.norm_convolution_biotSavartKernel_le (hφ.integrable_carried hg ht)
    (hφ.ae_norm_carried_le hM ht) p
  rwa [hφ.integral_norm_carried ht] at h

/-- The carried velocity has the log-Lipschitz modulus `7 (A + M) ℓ`. -/
private lemma norm_carriedVelocity_sub_le (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hφ : IsAdmissibleFlow V a b φ) (ht : t ∈ Icc a b) (p q : E) :
    ‖o.carriedVelocity g φ t p - o.carriedVelocity g φ t q‖ ≤
      7 * ((∫ y, ‖g y‖) + M) * (dist p q * (1 + log⁺ (dist p q)⁻¹)) := by
  have h := o.norm_convolution_biotSavartKernel_sub_le (hφ.integrable_carried hg ht)
    (hφ.ae_norm_carried_le hM ht) p q
  rwa [hφ.integral_norm_carried ht] at h

private lemma logLipschitzWith_carriedVelocity (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hφ : IsAdmissibleFlow V a b φ) (ht : t ∈ Icc a b) :
    LogLipschitzWith (7 * ((∫ y, ‖g y‖) + M)).toNNReal (o.carriedVelocity g φ t) := by
  have h := o.logLipschitzWith_convolution_biotSavartKernel (hφ.integrable_carried hg ht)
    (hφ.ae_norm_carried_le hM ht)
  rwa [hφ.integral_norm_carried ht] at h

/-- **Stability.** If two admissible flows at times `s` and `t` lie within `δ` of each other, then
their carried velocities differ by at most `26 (A + M) ℓ δ`. -/
private lemma norm_carriedVelocity_sub_carriedVelocity_le (hg : Integrable g)
    (hM : ∀ᵐ x, ‖g x‖ ≤ M) (hφ : IsAdmissibleFlow V a b φ) (hψ : IsAdmissibleFlow V a b ψ)
    {s : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {δ : ℝ} (hδ : ∀ x, dist (φ s x) (ψ t x) ≤ δ)
    (p : E) :
    ‖o.carriedVelocity g φ s p - o.carriedVelocity g ψ t p‖ ≤
      26 * ((∫ y, ‖g y‖) + M) * (δ * (1 + log⁺ δ⁻¹)) := by
  exact o.norm_convolution_biotSavartKernel_sub_le_of_dist_le (hφ.measurePreserving hs)
    (hψ.measurePreserving ht) (hφ.integrable_carried hg hs) (hψ.integrable_carried hg ht)
    (hφ.integral_norm_carried hs).le (hφ.ae_norm_carried_le hM hs) (hψ.ae_norm_carried_le hM ht)
    (.of_forall (hφ.carried_apply hs)) (.of_forall (hψ.carried_apply ht)) hδ p

/-- **Uniform stability.** Admissible flows that are uniformly close at times `s` and `t` carry
uniformly close velocities. -/
private lemma exists_pos_forall_norm_carriedVelocity_sub_lt (hg : Integrable g)
    (hM : ∀ᵐ x, ‖g x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {φ ψ : ℝ → E → E} {s t : ℝ}, IsAdmissibleFlow V a b φ →
      IsAdmissibleFlow V a b ψ → s ∈ Icc a b → t ∈ Icc a b → (∀ x, dist (φ s x) (ψ t x) ≤ η) →
      ∀ p, ‖o.carriedVelocity g φ s p - o.carriedVelocity g ψ t p‖ < ε := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((tendsto_order.1 (tendsto_mul_one_add_posLog_inv_nhdsGE_zero.const_mul
      (26 * ((∫ y, ‖g y‖) + M)))).2 ε (by rwa [mul_zero])))
  have hη₂ : 0 ≤ η / 2 := (half_pos hη).le
  refine ⟨η / 2, half_pos hη, fun hφ hψ hs ht hδ p ↦
    (o.norm_carriedVelocity_sub_carriedVelocity_le hg hM hφ hψ hs ht hδ p).trans_lt (h ?_ hη₂)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hη₂]
  linarith

/-- The carried velocity is continuous in time. -/
private lemma continuousOn_carriedVelocity (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hφ : IsAdmissibleFlow V a b φ) (p : E) :
    ContinuousOn (fun t ↦ o.carriedVelocity g φ t p) (Icc a b) := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun t : ℝ ↦ |V| * |t - s| := by fun_prop
  have hd : Tendsto (fun t ↦ |V| * |t - s|) (𝓝[Icc a b] s) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t ↦ mem_Ici.2 (by positivity)⟩
    simpa using (hc.tendsto s).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (eventually_nhdsWithin_of_forall
    fun t ht ↦ ?_)
    (by simpa using (tendsto_mul_one_add_posLog_inv_nhdsGE_zero.const_mul
      (26 * ((∫ y, ‖g y‖) + M))).comp hd)
  refine o.norm_carriedVelocity_sub_carriedVelocity_le hg hM hφ hφ ht hs (fun x ↦ ?_) p
  exact (hφ.dist_le s hs t ht x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self V) (abs_nonneg _))

/-- The carried velocity along any trajectory is continuous in time. -/
private lemma continuousOn_carriedVelocity_comp (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hφ : IsAdmissibleFlow V a b φ) {w : ℝ → E → E} (hψ : IsFlowOn w ψ a b) (x : E) :
    ContinuousOn (fun s ↦ o.carriedVelocity g φ s (ψ s x)) (Icc a b) :=
  (LogLipschitzWith.continuousOn_uncurry
    (fun _ hs ↦ o.logLipschitzWith_carriedVelocity hg hM hφ hs)
    (o.continuousOn_carriedVelocity hg hM hφ)).comp
    (continuousOn_id.prodMk (hψ.isIntegralCurveOn x).continuousOn) fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- **One Picard step.** The carried velocity of an admissible flow has an admissible flow. -/
private lemma exists_step (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hV : √(2 * (∫ y, ‖g y‖) * M / π) ≤ V) (hφ : IsAdmissibleFlow V a b φ) :
    ∃ ψ, IsAdmissibleFlow V a b ψ ∧ IsFlowOn (o.carriedVelocity g φ) ψ a b := by
  obtain ⟨ψ, hψ, -, -, he⟩ := o.exists_isFlowOn_convolution_biotSavartKernel
    (ω := fun s ↦ g ∘ invFun (φ s)) (fun _ hs ↦ hφ.integrable_carried hg hs)
    (fun _ hs ↦ (hφ.integral_norm_carried hs).le) (fun _ hs ↦ hφ.ae_norm_carried_le hM hs)
    (o.continuousOn_carriedVelocity hg hM hφ)
  refine ⟨ψ, ⟨hψ.initial, fun t ht ↦ ?_, fun s hs t ht x ↦ ?_⟩, hψ⟩
  · obtain ⟨e, hee, hmp, -⟩ := he t ht
    exact ⟨e, hee, hmp⟩
  · exact hψ.dist_le_mul_abs_sub (fun r hr y ↦ (o.norm_carriedVelocity_le hg hM hφ hr y).trans hV)
      hs ht x

/-! ### The gaps between the Picard iterates -/

/-- The largest distance at time `t` between two iterates of index at least `N`. -/
private def gap (Φ : ℕ → ℝ → E → E) (N : ℕ) (t : ℝ) : ℝ :=
  ⨆ q : ℕ × ℕ × E, dist (Φ (N + q.1) t q.2.2) (Φ (N + q.2.1) t q.2.2)

variable {Φ : ℕ → ℝ → E → E} {N : ℕ}

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] in
private lemma gap_nonneg : 0 ≤ gap Φ N t :=
  Real.iSup_nonneg fun _ ↦ dist_nonneg

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] in
private lemma gap_le {c : ℝ} (h : ∀ n m x, dist (Φ (N + n) t x) (Φ (N + m) t x) ≤ c) :
    gap Φ N t ≤ c :=
  ciSup_le fun _ ↦ h _ _ _

private lemma dist_le_gap (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n)) (ht : t ∈ Icc a b)
    (N n m : ℕ) (x : E) : dist (Φ (N + n) t x) (Φ (N + m) t x) ≤ gap Φ N t := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  refine le_ciSup (f := fun q : ℕ × ℕ × E ↦ dist (Φ (N + q.1) t q.2.2) (Φ (N + q.2.1) t q.2.2))
    ⟨2 * (V * |t - a|), forall_mem_range.2 fun q ↦ ?_⟩ (n, m, x)
  have h₁ := (hΦ (N + q.1)).dist_le a ha t ht q.2.2
  have h₂ := (hΦ (N + q.2.1)).dist_le a ha t ht q.2.2
  rw [(hΦ _).initial] at h₁ h₂
  linarith [dist_triangle_right (Φ (N + q.1) t q.2.2) (Φ (N + q.2.1) t q.2.2) q.2.2]

private lemma gap_succ_le (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n)) (ht : t ∈ Icc a b) (N : ℕ) :
    gap Φ (N + 1) t ≤ gap Φ N t :=
  gap_le fun n m x ↦ by simpa only [add_assoc] using dist_le_gap hΦ ht N (1 + n) (1 + m) x

private lemma lipschitzOnWith_gap (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n)) (N : ℕ) :
    LipschitzOnWith (2 * V).toNNReal (gap Φ N) (Icc a b) := by
  refine LipschitzOnWith.of_le_add_mul' _ fun t ht s hs ↦ gap_le fun n m x ↦ ?_
  have h₁ := (hΦ (N + n)).dist_le s hs t ht x
  have h₂ := (hΦ (N + m)).dist_le s hs t ht x
  have h₃ := dist_le_gap hΦ hs N n m x
  rw [Real.dist_eq]
  linarith [dist_triangle4 (Φ (N + n) t x) (Φ (N + n) s x) (Φ (N + m) s x) (Φ (N + m) t x),
    dist_comm (Φ (N + m) t x) (Φ (N + m) s x)]

/-- **The Picard recursion.** The gaps satisfy `D (N + 1) t ≤ ∫_a^t 33 (A + M) ℓ (D N s) ds`. -/
private lemma gap_succ_le_integral (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n))
    (hflow : ∀ n, IsFlowOn (o.carriedVelocity g (Φ n)) (Φ (n + 1)) a b) (N : ℕ)
    (ht : t ∈ Icc a b) :
    gap Φ (N + 1) t ≤
      ∫ s in a..t, 33 * ((∫ y, ‖g y‖) + M) * (gap Φ N s * (1 + log⁺ (gap Φ N s)⁻¹)) := by
  have hM₀ : 0 ≤ M := nonneg_of_ae_abs_le hM
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hℓ : ContinuousOn (fun s ↦ 33 * ((∫ y, ‖g y‖) + M) *
      (gap Φ N s * (1 + log⁺ (gap Φ N s)⁻¹))) (Icc a t) :=
    continuousOn_const.mul (continuousOn_mul_one_add_posLog_inv.comp
      ((lipschitzOnWith_gap hΦ N).continuousOn.mono hsub) fun _ _ ↦ gap_nonneg)
  refine gap_le fun n m x ↦ ?_
  rw [add_right_comm N 1 n, add_right_comm N 1 m]
  have hc := (o.continuousOn_carriedVelocity_comp hg hM (hΦ (N + n)) (hflow (N + n)) x).sub
    (o.continuousOn_carriedVelocity_comp hg hM (hΦ (N + m)) (hflow (N + m)) x)
  refine ((hflow (N + n)).dist_le_integral_norm_sub (hflow (N + m)) hc ht).trans
    (intervalIntegral.integral_mono_on ht.1 ((hc.mono hsub).norm.intervalIntegrable_of_Icc ht.1)
      (hℓ.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_)
  have hs' := hsub hs
  have hpq : dist (Φ (N + n + 1) s x) (Φ (N + m + 1) s x) ≤ gap Φ N s :=
    dist_le_gap hΦ hs' N (n + 1) (m + 1) x
  have h₁ := o.norm_carriedVelocity_sub_le hg hM (hΦ (N + n)) hs' (Φ (N + n + 1) s x)
    (Φ (N + m + 1) s x)
  have h₂ := o.norm_carriedVelocity_sub_carriedVelocity_le hg hM (hΦ (N + n)) (hΦ (N + m)) hs' hs'
    (dist_le_gap hΦ hs' N n m) (Φ (N + m + 1) s x)
  have h₃ := mul_le_mul_of_nonneg_left
    (monotoneOn_mul_one_add_posLog_inv dist_nonneg gap_nonneg hpq)
    (by positivity : (0 : ℝ) ≤ 7 * ((∫ y, ‖g y‖) + M))
  have h₄ := norm_sub_le_norm_sub_add_norm_sub
    (o.carriedVelocity g (Φ (N + n)) s (Φ (N + n + 1) s x))
    (o.carriedVelocity g (Φ (N + n)) s (Φ (N + m + 1) s x))
    (o.carriedVelocity g (Φ (N + m)) s (Φ (N + m + 1) s x))
  simp only at h₃ ⊢
  linarith

/-- **Convergence of the Picard iteration.** The gaps tend to zero uniformly on `[a, b]`. -/
private lemma tendstoUniformlyOn_gap (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n))
    (hflow : ∀ n, IsFlowOn (o.carriedVelocity g (Φ n)) (Φ (n + 1)) a b) :
    TendstoUniformlyOn (gap Φ) 0 atTop (Icc a b) := by
  have hM₀ : 0 ≤ M := nonneg_of_ae_abs_le hM
  refine tendstoUniformlyOn_zero_of_le_integral_mul_one_add_posLog_inv
    (C := (33 * ((∫ y, ‖g y‖) + M)).toNNReal) (lipschitzOnWith_gap hΦ)
    (fun _ _ _ ↦ gap_nonneg) (fun t ht ↦ antitone_nat_of_succ_le fun N ↦ gap_succ_le hΦ ht N)
    fun N t ht ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  exact o.gap_succ_le_integral hg hM hΦ hflow N ht

/-- The carried velocities of the Picard iterates converge uniformly on `[a, b] × E`. -/
private lemma exists_tendstoUniformlyOn_carriedVelocity (hg : Integrable g)
    (hM : ∀ᵐ x, ‖g x‖ ≤ M) (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n))
    (hflow : ∀ n, IsFlowOn (o.carriedVelocity g (Φ n)) (Φ (n + 1)) a b) :
    ∃ u : ℝ → E → E, TendstoUniformlyOn (fun n ↦ uncurry (o.carriedVelocity g (Φ n)))
      (uncurry u) atTop (Icc a b ×ˢ univ) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hgap := o.tendstoUniformlyOn_gap hg hM hΦ hflow
  have hcs : UniformCauchySeqOn (fun n ↦ uncurry (o.carriedVelocity g (Φ n))) atTop
      (Icc a b ×ˢ univ) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨η, hη, hηε⟩ := o.exists_pos_forall_norm_carriedVelocity_sub_lt hg hM (V := V) hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hgap η hη)
    refine ⟨N, fun m hm n hn q hq ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hlt := hN N le_rfl q.1 hq.1
    rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg gap_nonneg] at hlt
    rw [dist_eq_norm]
    exact hηε (hΦ _) (hΦ _) hq.1 hq.1 (fun x ↦ (dist_le_gap hΦ hq.1 N i j x).trans hlt.le) q.2
  choose! U hU using fun q (hq : q ∈ Icc a b ×ˢ univ) ↦
    cauchySeq_tendsto_of_complete (hcs.cauchySeq hq)
  exact ⟨curry U, hcs.tendstoUniformlyOn_of_tendsto hU⟩

/-- The limit velocity is bounded, log-Lipschitz, continuous in time and divergence-free. -/
private lemma limit_facts (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hV : √(2 * (∫ y, ‖g y‖) * M / π) ≤ V) (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n))
    {u : ℝ → E → E} (hu : TendstoUniformlyOn (fun n ↦ uncurry (o.carriedVelocity g (Φ n)))
      (uncurry u) atTop (Icc a b ×ˢ univ)) :
    (∀ s ∈ Icc a b, ∀ y, ‖u s y‖ ≤ V) ∧
      (∀ s ∈ Icc a b, LogLipschitzWith (7 * ((∫ y, ‖g y‖) + M)).toNNReal (u s)) ∧
      (∀ x, ContinuousOn (u · x) (Icc a b)) ∧ ∀ s ∈ Icc a b, IsSolenoidalOn volume ⊤ (u s) := by
  have hlim (s : ℝ) (hs : s ∈ Icc a b) (y : E) :
      Tendsto (fun n ↦ o.carriedVelocity g (Φ n) s y) atTop (𝓝 (u s y)) :=
    hu.tendsto_at (x := (s, y)) ⟨hs, mem_univ y⟩
  have hbd (s : ℝ) (hs : s ∈ Icc a b) (n : ℕ) (y : E) : ‖o.carriedVelocity g (Φ n) s y‖ ≤ V :=
    (o.norm_carriedVelocity_le hg hM (hΦ n) hs y).trans hV
  have hLL (s : ℝ) (hs : s ∈ Icc a b) :
      LogLipschitzWith (7 * ((∫ y, ‖g y‖) + M)).toNNReal (u s) :=
    logLipschitzWith_iff.2 fun x y hxy ↦ le_of_tendsto' ((hlim s hs x).dist (hlim s hs y))
      fun n ↦ (o.logLipschitzWith_carriedVelocity hg hM (hΦ n) hs).dist_le hxy
  refine ⟨fun s hs y ↦ le_of_tendsto' (hlim s hs y).norm (hbd s hs · y), hLL, fun x ↦ ?_,
    fun s hs ↦ ?_⟩
  · exact ((hu.comp fun s ↦ (s, x)).mono fun s hs ↦ ⟨hs, mem_univ x⟩).continuousOn
      (Eventually.of_forall fun n ↦ o.continuousOn_carriedVelocity hg hM (hΦ n) x).frequently
  · exact IsSolenoidalOn.of_tendsto (w := fun n ↦ o.carriedVelocity g (Φ n) s)
      (fun n ↦ o.isSolenoidalOn_convolution_biotSavartKernel ((hΦ n).integrable_carried hg hs))
      (fun n ↦ (o.logLipschitzWith_carriedVelocity hg hM (hΦ n) hs).continuous.aestronglyMeasurable)
      (fun n ↦ .of_forall (hbd s hs n)) (.of_forall (hlim s hs))

/-- If admissible flows converge uniformly to an admissible flow, then so do their carried
velocities, pointwise. -/
private lemma tendsto_carriedVelocity (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M)
    (hΦ : ∀ n, IsAdmissibleFlow V a b (Φ n)) (hφ : IsAdmissibleFlow V a b φ)
    (hconv : TendstoUniformlyOn (fun n ↦ uncurry (Φ n)) (uncurry φ) atTop (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (p : E) :
    Tendsto (fun n ↦ o.carriedVelocity g (Φ n) t p) atTop (𝓝 (o.carriedVelocity g φ t p)) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ := o.exists_pos_forall_norm_carriedVelocity_sub_lt hg hM (V := V) hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hconv η hη)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine hηε (hΦ n) hφ ht ht (fun x ↦ ?_) p
  rw [dist_comm]
  exact (hN n hn (t, x) ⟨ht, mem_univ x⟩).le

/-- **The Lagrangian fixed point.** There is an admissible flow of the velocity it carries. -/
private lemma exists_isFlowOn_carriedVelocity (hg : Integrable g) (hM : ∀ᵐ x, ‖g x‖ ≤ M) :
    ∃ φ, IsAdmissibleFlow (√(2 * (∫ y, ‖g y‖) * M / π)) a b φ ∧
      IsFlowOn (o.carriedVelocity g φ) φ a b := by
  have := FiniteDimensional.completeSpace ℝ E
  have hid : IsAdmissibleFlow (√(2 * (∫ y, ‖g y‖) * M / π)) a b fun _ x ↦ x :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ ⟨.refl E, rfl, .id volume⟩, fun _ _ _ _ x ↦ by
      rw [dist_self]
      exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)⟩
  choose! step hstep using fun φ (hφ : IsAdmissibleFlow (√(2 * (∫ y, ‖g y‖) * M / π)) a b φ) ↦
    o.exists_step hg hM le_rfl hφ
  set Φ : ℕ → ℝ → E → E := fun n ↦ step^[n] fun _ x ↦ x
  have hΦ (n : ℕ) : IsAdmissibleFlow (√(2 * (∫ y, ‖g y‖) * M / π)) a b (Φ n) := by
    induction n with
    | zero => exact hid
    | succ n ih => simpa only [Φ, iterate_succ_apply'] using (hstep _ ih).1
  have hflow (n : ℕ) : IsFlowOn (o.carriedVelocity g (Φ n)) (Φ (n + 1)) a b := by
    simpa only [Φ, iterate_succ_apply'] using (hstep _ (hΦ n)).2
  obtain ⟨u, hu⟩ := o.exists_tendstoUniformlyOn_carriedVelocity hg hM hΦ hflow
  obtain ⟨hbd, hLL, hcont, hdiv⟩ := o.limit_facts hg hM le_rfl hΦ hu
  obtain ⟨φ, hφ⟩ := exists_isFlowOn_of_logLipschitzWith hcont hLL
  have hφa : IsAdmissibleFlow (√(2 * (∫ y, ‖g y‖) * M / π)) a b φ := by
    refine ⟨hφ.initial, fun t ht ↦ ?_, fun s hs t ht x ↦ hφ.dist_le_mul_abs_sub hbd hs ht x⟩
    obtain ⟨e, he, -⟩ := hφ.exists_homeomorph_of_logLipschitzWith hcont hLL ht
    exact ⟨e, he, he ▸ hφ.measurePreserving_of_isSolenoidalOn hcont hLL hdiv ht⟩
  have hconv := hφ.tendstoUniformlyOn_of_logLipschitzWith hLL (Ψ := fun n ↦ Φ (n + 1)) hflow hu
  have hvel (t : ℝ) (ht : t ∈ Icc a b) : o.carriedVelocity g φ t = u t := funext fun p ↦
    tendsto_nhds_unique (o.tendsto_carriedVelocity hg hM (fun n ↦ hΦ (n + 1)) hφa hconv ht p)
      ((hu.tendsto_at (x := (t, p)) ⟨ht, mem_univ p⟩).comp (tendsto_add_atTop_nat 1))
  refine ⟨φ, hφa, hφ.initial, fun x t ht ↦ ?_⟩
  rw [hvel t ht]
  exact hφ.isIntegralCurveOn x t ht

/-- **Joint measurability.** The vorticity `g ∘ (φ t)⁻¹` carried by an admissible flow is jointly
measurable in time and space, after modification outside `[a, b]`. -/
private lemma exists_measurable_uncurry (hgm : Measurable g)
    (hab : a ≤ b) (hφ : IsAdmissibleFlow V a b φ)
    (hφc : ContinuousOn (uncurry φ) (Icc a b ×ˢ univ)) :
    ∃ ω : ℝ → E → ℝ, Measurable (uncurry ω) ∧ ∀ t ∈ Icc a b, ω t = g ∘ invFun (φ t) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hbij (t : ℝ) (ht : t ∈ Icc a b) : Bijective (φ t) := by
    obtain ⟨e, he, -⟩ := hφ.homeomorph t ht
    exact he ▸ e.bijective
  -- The map `(t, x) ↦ (t, φ t x)`, with `t` clamped to `[a, b]`.
  set F : ℝ × E → ℝ × E := fun q ↦ (q.1, φ (projIcc a b hab q.1) q.2)
  have hFc : Continuous F := continuous_fst.prodMk (hφc.comp_continuous
    ((continuous_subtypeVal.comp ((continuous_projIcc (h := hab)).comp continuous_fst)).prodMk
      continuous_snd) fun q ↦ ⟨Subtype.prop _, mem_univ _⟩)
  have hFi : Injective F := fun q q' h ↦ by
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [h₁] at h₂
    exact Prod.ext h₁ ((hbij _ (Subtype.prop _)).1 h₂)
  have hFs : Surjective F := fun q ↦ by
    obtain ⟨y, hy⟩ := (hbij _ (projIcc a b hab q.1).property).2 q.2
    exact ⟨(q.1, y), Prod.ext rfl hy⟩
  set e := Equiv.ofBijective F ⟨hFi, hFs⟩
  have hm : Measurable e.symm := fun s hs ↦ by
    rw [← e.image_eq_preimage_symm]
    exact (hFc.measurableEmbedding hFi).measurableSet_image.2 hs
  refine ⟨fun t x ↦ g (e.symm (t, x)).2, hgm.comp (measurable_snd.comp hm),
    fun t ht ↦ funext fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (hbij t ht).2 x
  have hy : e.symm (t, φ t y) = (t, y) := by
    have h := Equiv.ofBijective_symm_apply_apply F ⟨hFi, hFs⟩ (t, y)
    simpa [F, projIcc_of_mem hab ht] using h
  simp only [hy, Function.comp_apply]
  rw [leftInverse_invFun (hbij t ht).1 y]

variable {ω₀ : E → ℝ}

/-- On an empty time interval the constant vorticity is a Yudovich solution. -/
private lemma exists_isYudovichSolution_of_lt (hba : b < a) :
    ∃ (ω : ℝ → E → ℝ) (φ : ℝ → E → E), o.IsYudovichSolution ω₀ ω a b ∧
      IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b ∧
      (∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b)) ∧
      ∀ t ∈ Icc a b, (∃ e : E ≃ₜ E, ⇑e = φ t ∧ MeasurePreserving e) ∧ Integrable (ω t) ∧
        ∫ y, ‖ω t y‖ = ∫ y, ‖ω₀ y‖ ∧ (∀ᵐ y, ‖ω t y‖ ≤ M) ∧ ω t ∘ φ t =ᵐ[volume] ω₀ := by
  have hI : Icc a b = ∅ := Icc_eq_empty (not_le.2 hba)
  have hm : AEStronglyMeasurable (uncurry fun _ : ℝ ↦ ω₀)
      ((volume.restrict (Ioo a b)).prod volume) := by
    rw [Ioo_eq_empty (not_lt.2 hba.le), Measure.restrict_empty, Measure.zero_prod]
    exact aestronglyMeasurable_zero_measure _
  have hφ : IsFlowOn (fun _ ↦ ω₀ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (fun _ x ↦ x) a b :=
    ⟨fun _ ↦ rfl, fun _ t ht ↦ by simp [hI] at ht⟩
  exact ⟨fun _ ↦ ω₀, fun _ x ↦ x, o.isYudovichSolution_of_isFlowOn (A := 0) (M := 0) hm
    (by simp [hI]) (by simp [hI]) (by simp [hI]) (fun _ ↦ by simp [hI]) hφ (by simp [hI]), hφ,
    fun _ ↦ by simp [hI], by simp [hI]⟩

variable (a b) in
/-- **Yudovich's existence theorem.** For every initial vorticity `ω₀ ∈ L¹ ∩ L^∞` on an oriented
Euclidean plane and every time interval `[a, b)` there is a Yudovich solution `ω` of the
two-dimensional Euler equations with initial vorticity `ω₀`. It is Lagrangian: its velocity
`u s = ω s ⋆ K` is continuous in time on `[a, b]` and has a flow `φ` on `[a, b]` whose time maps
`φ t` are area-preserving homeomorphisms carrying `ω₀` to `ω t`, in the sense that
`ω t ∘ φ t = ω₀` almost everywhere; equivalently `ω t = ω₀ ∘ (φ t)⁻¹` almost everywhere. Each
`ω t` with `t ∈ [a, b]` is integrable with the `L¹` norm of `ω₀` and the bound `M`.

These are the hypotheses of `Orientation.eqOn_of_isFlowOn_convolution_biotSavartKernel` (with
`A = ∫ ‖ω₀‖`), so any two solutions with these properties have the same flow on `[a, b]`, and
then, as the flow preserves area, the same vorticity `ω t` almost everywhere for each
`t ∈ [a, b]`. -/
theorem exists_isYudovichSolution (hω₀ : Integrable ω₀) (hM : ∀ᵐ x, ‖ω₀ x‖ ≤ M) :
    ∃ (ω : ℝ → E → ℝ) (φ : ℝ → E → E), o.IsYudovichSolution ω₀ ω a b ∧
      IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b ∧
      (∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b)) ∧
      ∀ t ∈ Icc a b, (∃ e : E ≃ₜ E, ⇑e = φ t ∧ MeasurePreserving e) ∧ Integrable (ω t) ∧
        ∫ y, ‖ω t y‖ = ∫ y, ‖ω₀ y‖ ∧ (∀ᵐ y, ‖ω t y‖ ≤ M) ∧ ω t ∘ φ t =ᵐ[volume] ω₀ := by
  rcases lt_or_ge b a with hba | hab
  · exact o.exists_isYudovichSolution_of_lt hba
  -- Replace `ω₀` by a measurable representative `g`.
  set g := hω₀.aestronglyMeasurable.mk ω₀
  have hg₀ : ω₀ =ᵐ[volume] g := hω₀.aestronglyMeasurable.ae_eq_mk
  have hg : Integrable g := hω₀.congr hg₀
  have hMg : ∀ᵐ x, ‖g x‖ ≤ M := by
    filter_upwards [hM, hg₀] with x hx hx' using hx' ▸ hx
  obtain ⟨φ, hφa, hφ⟩ := o.exists_isFlowOn_carriedVelocity hg hMg (a := a) (b := b)
  have hφc : ContinuousOn (uncurry φ) (Icc a b ×ˢ univ) :=
    hφ.continuousOn_of_logLipschitzWith fun s hs ↦
      o.logLipschitzWith_carriedVelocity hg hMg hφa hs
  obtain ⟨ω, hωm, hω⟩ := exists_measurable_uncurry
    hω₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable hab hφa hφc
  have htr (s : ℝ) (hs : s ∈ Icc a b) (x : E) : ω s (φ s x) = g x := by
    rw [hω s hs]
    exact hφa.carried_apply hs x
  have hωa : ω a = g := funext fun x ↦ by
    simpa only [hφa.initial] using htr a (left_mem_Icc.2 hab) x
  have hφ' : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b := by
    refine ⟨hφ.initial, fun x t ht ↦ ?_⟩
    rw [hω t ht]
    exact hφ.isIntegralCurveOn x t ht
  have hi (s : ℝ) (hs : s ∈ Icc a b) : Integrable (ω s) := by
    rw [hω s hs]
    exact hφa.integrable_carried hg hs
  have hA (s : ℝ) (hs : s ∈ Icc a b) : ∫ y, ‖ω s y‖ = ∫ y, ‖g y‖ := by
    rw [hω s hs]
    exact hφa.integral_norm_carried hs
  have hMs (s : ℝ) (hs : s ∈ Icc a b) : ∀ᵐ y, ‖ω s y‖ ≤ M := by
    rw [hω s hs]
    exact hφa.ae_norm_carried_le hMg hs
  have hcont (x : E) :
      ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b) :=
    (o.continuousOn_carriedVelocity hg hMg hφa x).congr fun s hs ↦ by rw [hω s hs]; rfl
  refine ⟨ω, φ, ?_, hφ', hcont, fun t ht ↦ ⟨hφa.homeomorph t ht, hi t ht,
    (hA t ht).trans (integral_congr_ae (hg₀.fun_comp norm)).symm, hMs t ht,
    EventuallyEq.trans (Eventually.of_forall (htr t ht)) hg₀.symm⟩⟩
  have h := o.isYudovichSolution_of_isFlowOn hωm.aestronglyMeasurable hi
    (fun s hs ↦ (hA s hs).le) hMs hcont hφ' fun s hs x ↦ by rw [htr s hs, hωa]
  rw [hωa] at h
  exact h.congr hg₀.symm

end Orientation
