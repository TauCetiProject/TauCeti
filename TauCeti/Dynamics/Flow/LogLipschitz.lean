/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.Topology.MetricSpace.LogLipschitz
import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import TauCeti.Analysis.ODE.LogLipschitz
import TauCeti.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Flows of log-Lipschitz fields

Let `v : ℝ → E → E` be a time-dependent field which, for `s ∈ [a, b]`, is log-Lipschitz in space
with a constant `C` independent of `s` (`TauCeti.LogLipschitzWith`). If `v` is also continuous in
time and `E` is a Banach space, then `v` has a flow on `[a, b]` (`TauCeti.IsFlowOn`). The flow is
unique and jointly continuous, and its time maps are homeomorphisms. The time maps need not be
Lipschitz. At small scales both `φ t` and its inverse are Hölder continuous with exponent
`exp (-C (t - a))`, which decreases with time.

A flow depends continuously on its field: when a field changes by at most `ε`, its flow changes by
at most a power of `ε`. Hence the flows of fields that converge uniformly to `v` converge
uniformly to the flow of `v`, even if those fields are Lipschitz only with constants that tend to
infinity. This carries properties of flows of smooth fields over to flows of log-Lipschitz ones.

## Main results

* `TauCeti.exists_isFlowOn_of_logLipschitzWith`: existence.
* `TauCeti.exists_forall_isFlowOn_of_logLipschitzWith`: existence on a half-line `[a, ∞)`, for a
  field log-Lipschitz on every `[a, b]`.
* `TauCeti.IsFlowOn.eqOn_of_logLipschitzWith`: uniqueness.
* `TauCeti.IsFlowOn.dist_le_exp_mul_dist_rpow`, `TauCeti.IsFlowOn.holderOnWith_ball`: the time maps
  are Hölder continuous at small scales.
* `TauCeti.IsFlowOn.dist_le_exp_mul_dist_apply_rpow`: so are their inverses.
* `TauCeti.IsFlowOn.continuousOn_of_logLipschitzWith`: the flow is jointly continuous.
* `TauCeti.IsFlowOn.exists_homeomorph_of_logLipschitzWith`: the time maps are homeomorphisms.
* `TauCeti.IsFlowOn.dist_le_exp_mul_rpow_of_dist_le`,
  `TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith`: dependence on the field.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 3, §3.1 (flows of log-Lipschitz vector fields).
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2 (particle trajectories of Yudovich solutions).
-/

public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v φ ψ : ℝ → E → E} {a b t : ℝ}
  {C : ℝ≥0}

namespace IsFlowOn

section Estimates

variable (hφ : IsFlowOn v φ a b) (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s))

include hφ hLL

/-- **Uniqueness.** Two flows of the same log-Lipschitz field agree on the interval. -/
theorem eqOn_of_logLipschitzWith (hψ : IsFlowOn v ψ a b) : EqOn φ ψ (Icc a b) := fun t ht ↦ by
  funext x
  exact (hφ.isIntegralCurveOn x).eqOn_Icc_of_logLipschitz_of_left (hψ.isIntegralCurveOn x)
    (fun s hs hd ↦ (hLL s (Ioo_subset_Icc_self hs)).dist_le hd)
    (by rw [hφ.initial, hψ.initial]) ht

/-- **Hölder estimate for the time maps.** If `dist x y < exp (1 - exp (C (t - a)))`, then
`dist (φ t x) (φ t y)` is at most
`exp (1 - exp (-C (t - a))) * dist x y ^ exp (-C (t - a))`. -/
theorem dist_le_exp_mul_dist_rpow (ht : t ∈ Icc a b) {x y : E}
    (hxy : dist x y < Real.exp (1 - Real.exp (C * (t - a)))) :
    dist (φ t x) (φ t y) ≤
      Real.exp (1 - Real.exp (-(C * (t - a)))) * dist x y ^ Real.exp (-(C * (t - a))) := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := ((hφ.isIntegralCurveOn x).mono hsub).dist_le_exp_mul_dist_rpow ht.1
    ((hφ.isIntegralCurveOn y).mono hsub) (C := C)
    fun s hs hd ↦ (hLL s (hsub (Ioo_subset_Icc_self hs))).dist_le hd
  simp only [hφ.initial] at h
  exact h hxy

/-- **Hölder estimate for the inverses of the time maps.** If
`dist (φ t x) (φ t y) < exp (1 - exp (C (t - a)))`, then `dist x y` is at most
`exp (1 - exp (-C (t - a))) * dist (φ t x) (φ t y) ^ exp (-C (t - a))`. -/
theorem dist_le_exp_mul_dist_apply_rpow (ht : t ∈ Icc a b) {x y : E}
    (hxy : dist (φ t x) (φ t y) < Real.exp (1 - Real.exp (C * (t - a)))) :
    dist x y ≤ Real.exp (1 - Real.exp (-(C * (t - a)))) *
      dist (φ t x) (φ t y) ^ Real.exp (-(C * (t - a))) := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := ((hφ.isIntegralCurveOn x).mono hsub).dist_left_le_exp_mul_dist_rpow ht.1
    ((hφ.isIntegralCurveOn y).mono hsub) (C := C)
    fun s hs hd ↦ (hLL s (hsub (Ioo_subset_Icc_self hs))).dist_le hd
  simp only [hφ.initial] at h
  exact h hxy

/-- Each time map is Hölder continuous with exponent `exp (-C (t - a))` on every ball of radius
`exp (1 - exp (C (t - a))) / 2`. -/
theorem holderOnWith_ball (ht : t ∈ Icc a b) (x : E) :
    HolderOnWith (Real.exp (1 - Real.exp (-(C * (t - a))))).toNNReal
      (Real.exp (-(C * (t - a)))).toNNReal (φ t)
      (ball x (Real.exp (1 - Real.exp (C * (t - a))) / 2)) := by
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ (Real.exp_nonneg _)]
  refine hφ.dist_le_exp_mul_dist_rpow hLL ht ((dist_triangle_right y z x).trans_lt ?_)
  linarith [mem_ball.1 hy, mem_ball.1 hz]

/-- The time maps on `[a, b]` are uniformly equicontinuous. -/
theorem uniformEquicontinuous_of_logLipschitzWith :
    UniformEquicontinuous fun s : Icc a b ↦ φ s := by
  set θ := Real.exp (1 - Real.exp (C * (b - a)))
  refine Metric.uniformEquicontinuous_of_dist_le_mul_rpow (δ := min θ 1)
    (C := Real.exp (1 - Real.exp (-(C * (b - a))))) (by positivity)
    (Real.exp_pos (-(C * (b - a)))) fun s x y hxy ↦ ?_
  obtain ⟨s, hs⟩ := s
  refine (hφ.dist_le_exp_mul_dist_rpow hLL hs ?_).trans
    (Real.monotone_exp_one_sub_exp_neg_mul_sub_mul_rpow C.coe_nonneg a dist_nonneg
      (hxy.le.trans (min_le_right _ _)) hs.2)
  exact hxy.trans_le
    ((min_le_left _ _).trans (Real.antitone_exp_one_sub_exp_mul_sub C.coe_nonneg a hs.2))

/-- A flow of a log-Lipschitz field is jointly continuous on `[a, b] × E`. -/
theorem continuousOn_of_logLipschitzWith : ContinuousOn (uncurry φ) (Icc a b ×ˢ univ) :=
  (hφ.uniformEquicontinuous_of_logLipschitzWith hLL).equicontinuous.continuousOn_uncurry
    fun x ↦ (hφ.isIntegralCurveOn x).continuousOn

/-- **Change of the field.** Let `φ` be a flow of a log-Lipschitz field `v` and `ψ` a flow of a
field `w` with `dist (w s y) (v s y) ≤ ε` for all `s ∈ [a, b]` and all `y`. If
`ε < exp (1 - exp ((C + 1) (t - a)))`, then `dist (ψ t x) (φ t x)` is at most
`exp (1 - exp (-(C + 1) (t - a))) * ε ^ exp (-(C + 1) (t - a))`. No regularity of `w` is
assumed. -/
theorem dist_le_exp_mul_rpow_of_dist_le {w : ℝ → E → E} (hψ : IsFlowOn w ψ a b) {ε : ℝ≥0}
    (hw : ∀ s ∈ Icc a b, ∀ y, dist (w s y) (v s y) ≤ ε) (ht : t ∈ Icc a b)
    (hε : ε < Real.exp (1 - Real.exp ((C + 1) * (t - a)))) (x : E) :
    dist (ψ t x) (φ t x) ≤
      Real.exp (1 - Real.exp (-((C + 1) * (t - a)))) * ε ^ Real.exp (-((C + 1) * (t - a))) := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := ((hψ.isIntegralCurveOn x).mono hsub).dist_le_exp_mul_rpow_of_dist_le (ε₂ := 0) ht.1
    ((hφ.isIntegralCurveOn x).mono hsub) (fun s hs ↦ hLL s (hsub (Ioo_subset_Icc_self hs)))
    (fun s hs ↦ hw s (hsub (Ioo_subset_Icc_self hs)) _) (by simp)
  simp only [hφ.initial, hψ.initial, dist_self, NNReal.coe_zero, add_zero, zero_add] at h
  exact h hε

/-- **Convergence of flows.** If fields `w i` converge uniformly on `[a, b] × E` to a
log-Lipschitz field `v`, then their flows converge uniformly on `[a, b] × E` to the flow of `v`. No
regularity of the fields `w i` is assumed. -/
theorem tendstoUniformlyOn_of_logLipschitzWith {ι : Type*} {l : Filter ι} {w Ψ : ι → ℝ → E → E}
    (hΨ : ∀ i, IsFlowOn (w i) (Ψ i) a b)
    (hw : TendstoUniformlyOn (fun i ↦ uncurry (w i)) (uncurry v) l (Icc a b ×ˢ univ)) :
    TendstoUniformlyOn (fun i ↦ uncurry (Ψ i)) (uncurry φ) l (Icc a b ×ˢ univ) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_
  -- Choose `ε` for which the bound at time `b` is less than `η`.
  set θ := Real.exp (1 - Real.exp ((C + 1) * (b - a)))
  set σ := Real.exp (-((C + 1) * (b - a)))
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ Real.exp (1 - σ) * (ε : ℝ) ^ σ) (𝓝[>] 0) (𝓝 0) := by
    have h := ((NNReal.tendsto_coe.2 (tendsto_id (x := 𝓝 (0 : ℝ≥0)))).rpow_const (p := σ)
      (.inr (Real.exp_nonneg _))).const_mul (Real.exp (1 - σ))
    rw [NNReal.coe_zero, Real.zero_rpow (Real.exp_pos _).ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (ε : ℝ) < min θ 1 :=
    nhdsWithin_le_nhds <| (NNReal.tendsto_coe.2 tendsto_id).eventually
      (gt_mem_nhds (by simpa using by positivity))
  obtain ⟨ε, hεη, hεθ, hε⟩ :=
    ((hlim.eventually (gt_mem_nhds hη)).and (hsmall.and self_mem_nhdsWithin)).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hw ε (NNReal.coe_pos.2 hε)] with i hi
  rintro ⟨s, x⟩ ⟨hs, -⟩
  rw [dist_comm]
  refine (hφ.dist_le_exp_mul_rpow_of_dist_le hLL (hΨ i) (fun r hr y ↦ ?_) hs
    (hεθ.trans_le ((min_le_left _ _).trans
      (Real.antitone_exp_one_sub_exp_mul_sub (by positivity) a hs.2))) x).trans_lt
    (lt_of_le_of_lt (Real.monotone_exp_one_sub_exp_neg_mul_sub_mul_rpow (by positivity) a
      ε.coe_nonneg (hεθ.le.trans (min_le_right _ _)) hs.2) hεη)
  rw [dist_comm]
  exact (hi (r, y) ⟨hr, mem_univ _⟩).le

end Estimates

end IsFlowOn

section Complete

variable [CompleteSpace E]

/-- **Existence of the flow of a log-Lipschitz field.** On a Banach space, a field which is
continuous in time and log-Lipschitz in space on `[a, b]`, with a uniform constant, has a flow on
`[a, b]`. -/
theorem exists_isFlowOn_of_logLipschitzWith (hcont : ∀ x, ContinuousOn (v · x) (Icc a b))
    (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s)) : ∃ φ : ℝ → E → E, IsFlowOn v φ a b := by
  by_cases hab : a ≤ b
  · choose γ hγa hγ using
      exists_isIntegralCurveOn_of_logLipschitzWith (left_mem_Icc.2 hab) hcont hLL
    exact ⟨fun t x ↦ γ x t, hγa, hγ⟩
  · exact ⟨fun _ x ↦ x, fun _ ↦ rfl, fun _ t ht ↦ (hab (ht.1.trans ht.2)).elim⟩

/-- **Flows on a half-line.** On a Banach space, a field which is continuous in time on `[a, ∞)`
and log-Lipschitz in space on every `[a, b]`, with a constant that may depend on `b`, has a map
that is a flow on `[a, b]` for every `b`: the flows on the intervals `[a, b]` agree where they
overlap, by uniqueness, and glue. -/
theorem exists_forall_isFlowOn_of_logLipschitzWith (hcont : ∀ x, ContinuousOn (v · x) (Ici a))
    (hLL : ∀ b, ∃ C : ℝ≥0, ∀ s ∈ Icc a b, LogLipschitzWith C (v s)) :
    ∃ φ : ℝ → E → E, ∀ b, IsFlowOn v φ a b := by
  choose C hC using hLL
  -- For each `b` choose a flow `ψ b` on `[a, b]`, and follow `ψ t` at time `t`.
  choose ψ hψ using fun b ↦ exists_isFlowOn_of_logLipschitzWith
    (fun x ↦ (hcont x).mono Icc_subset_Ici_self) (hC b)
  refine ⟨fun t ↦ ψ t t, fun b ↦ (hψ b).congr (hψ a).initial fun t ht ↦ ?_⟩
  exact (((hψ b).mono ht.2).eqOn_of_logLipschitzWith (hC t) (hψ t) ⟨ht.1, le_rfl⟩).symm

/-- On a Banach space, each time map of a flow of a log-Lipschitz field is a homeomorphism. Its
inverse is Hölder continuous with exponent `exp (-C (t - a))` on every ball of radius
`exp (1 - exp (C (t - a))) / 2`, like the time map itself (`IsFlowOn.holderOnWith_ball`). -/
theorem IsFlowOn.exists_homeomorph_of_logLipschitzWith (hφ : IsFlowOn v φ a b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s))
    (ht : t ∈ Icc a b) :
    ∃ e : E ≃ₜ E, (e : E → E) = φ t ∧ ∀ x,
      HolderOnWith (Real.exp (1 - Real.exp (-(C * (t - a))))).toNNReal
        (Real.exp (-(C * (t - a)))).toNNReal e.symm
        (ball x (Real.exp (1 - Real.exp (C * (t - a))) / 2)) := by
  have hsurj : Surjective (φ t) := fun y ↦ by
    -- The integral curve that ends at `y` at time `t` is a trajectory of the flow.
    obtain ⟨γ, hγt, hγ⟩ := exists_isIntegralCurveOn_of_logLipschitzWith ht hcont hLL y
    refine ⟨γ a, hγt ▸ ?_⟩
    exact (hφ.isIntegralCurveOn (γ a)).eqOn_Icc_of_logLipschitz_of_left hγ
      (fun s hs hd ↦ (hLL s (Ioo_subset_Icc_self hs)).dist_le hd) (hφ.initial _) ht
  have hinj : Injective (φ t) := fun x y hxy ↦ dist_le_zero.1 <| by
    simpa [hxy, Real.zero_rpow (Real.exp_pos _).ne'] using
      hφ.dist_le_exp_mul_dist_apply_rpow hLL ht (x := x) (y := y)
        (by rw [hxy, dist_self]; exact Real.exp_pos _)
  let e := Equiv.ofBijective (φ t) ⟨hinj, hsurj⟩
  have he (y : E) : φ t (e.symm y) = y := e.apply_symm_apply y
  have hsymm (x y : E) (hxy : dist x y < Real.exp (1 - Real.exp (C * (t - a)))) :
      dist (e.symm x) (e.symm y) ≤
        Real.exp (1 - Real.exp (-(C * (t - a)))) * dist x y ^ Real.exp (-(C * (t - a))) := by
    simpa only [he] using hφ.dist_le_exp_mul_dist_apply_rpow hLL ht (x := e.symm x)
      (y := e.symm y) (by rwa [he, he])
  refine ⟨⟨e, ?_, ?_⟩, rfl, fun x ↦ HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  · exact (hφ.uniformEquicontinuous_of_logLipschitzWith hLL).equicontinuous.continuous ⟨t, ht⟩
  · exact ((Metric.uniformEquicontinuous_of_dist_le_mul_rpow (F := fun _ : Unit ↦ e.symm)
      (Real.exp_pos _) (Real.exp_pos _) fun _ ↦ hsymm).uniformContinuous ()).continuous
  · rw [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ (Real.exp_nonneg _)]
    refine hsymm y z ((dist_triangle_right y z x).trans_lt ?_)
    linarith [mem_ball.1 hy, mem_ball.1 hz]

end Complete

end TauCeti
