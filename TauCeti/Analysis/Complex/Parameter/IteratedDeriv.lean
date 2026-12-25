/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Taylor coefficients of a bounded holomorphic family

Let `Φ z y` be holomorphic in `z` on a disc around `c` and holomorphic in `y` on an open subset `U`
of a complex normed space, separately, and bounded uniformly in `z` and locally in `y`. Then the
derivatives in `z` at `c` of every order, hence the Taylor coefficients of the family, are
holomorphic in `y` (`TauCeti.differentiableOn_iteratedDeriv_of_eventually_norm_le`). The space of
parameters may be infinite dimensional and no joint regularity is assumed.

## Main results

* `TauCeti.differentiableOn_iteratedDeriv_of_eventually_norm_le`: the derivatives in `z` of
  a locally bounded, separately holomorphic family are holomorphic in the parameter.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace TauCeti

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- If a power series with coefficients `‖a k‖ ≤ C / r ^ k` has the sum `x` at `t ≠ 0`, then
`t⁻ⁿ (x - ∑ k < n, t ^ k • a k)` differs from `a n` by `O(‖t‖)`, with an explicit constant. -/
private theorem norm_inv_pow_smul_sub_sum_sub_le {a : ℕ → E} {x : E} {t : ℂ} {r C : ℝ} (hr : 0 < r)
    (ha : ∀ k, ‖a k‖ ≤ C / r ^ k) (ht₀ : t ≠ 0) (ht : ‖t‖ < r)
    (hx : HasSum (fun k ↦ t ^ k • a k) x) (n : ℕ) :
    ‖t⁻¹ ^ n • (x - ∑ k ∈ Finset.range n, t ^ k • a k) - a n‖ ≤
      ‖t‖ * (C / r ^ (n + 1) / (1 - ‖t‖ / r)) := by
  have h := norm_sub_le_of_geometric_bound_of_hasSum (C := C) ((div_lt_one hr).mpr ht) (fun k ↦ by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (ha k) (by positivity)).trans_eq
      (by rw [div_pow]; ring)) hx (n + 1)
  have hinv : t⁻¹ ^ n • t ^ n • a n = a n := by
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ht₀, one_pow, one_smul]
  rw [Finset.sum_range_succ, ← norm_neg, neg_sub, ← sub_sub] at h
  rw [← hinv, ← smul_sub, norm_smul, norm_pow, norm_inv]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  have : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht₀
  rw [div_pow, pow_succ ‖t‖, inv_pow]
  field_simp

/-- The case of a uniform bound `C` of
`TauCeti.differentiableOn_iteratedDeriv_of_eventually_norm_le`. -/
private theorem differentiableOn_iteratedDeriv_of_forall_norm_le [CompleteSpace E] {Φ : ℂ → V → E}
    {U : Set V} (hU : IsOpen U) {c : ℂ} {r C : ℝ} (hr : 0 < r)
    (hz : ∀ y ∈ U, DifferentiableOn ℂ (fun z ↦ Φ z y) (ball c r))
    (hy : ∀ z ∈ ball c r, DifferentiableOn ℂ (Φ z) U)
    (hC : ∀ z ∈ ball c r, ∀ y ∈ U, ‖Φ z y‖ ≤ C) (n : ℕ) :
    DifferentiableOn ℂ (fun y ↦ iteratedDeriv n (fun z ↦ Φ z y) c) U := by
  -- With `a k y` the `k`-th Taylor coefficient, `a n` is the uniform limit, as `t → 0`, of
  -- `t⁻ⁿ (Φ (c + t) y - ∑ k < n, t ^ k • a k y)`, which is holomorphic by strong induction.
  set a : ℕ → V → E := fun k y ↦ (k ! : ℂ)⁻¹ • iteratedDeriv k (fun z ↦ Φ z y) c with ha
  suffices h : ∀ n, DifferentiableOn ℂ (a n) U by
    refine ((h n).const_smul (n ! : ℂ)).congr fun y _ ↦ ?_
    rw [Pi.smul_apply, ha, smul_inv_smul₀ (mod_cast n.factorial_ne_zero)]
  have hbound (k : ℕ) {y : V} (hyU : y ∈ U) : ‖a k y‖ ≤ C / r ^ k := by
    have h := (hz y hyU).norm_iteratedDeriv_le_of_forall_mem_ball_norm_le hr
      (fun z hz' ↦ hC z hz' y hyU) k
    have hk : (0 : ℝ) < k ! := by positivity
    rw [ha, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hk]
    exact h.trans_eq (by ring)
  have hsum {t : ℂ} (ht : ‖t‖ < r) {y : V} (hyU : y ∈ U) :
      HasSum (fun k ↦ t ^ k • a k y) (Φ (c + t) y) := by
    have h := Complex.hasSum_taylorSeries_on_ball (hz y hyU) (z := c + t) (by simpa using ht)
    simpa only [ha, add_sub_cancel_left, smul_comm (_ ^ _ : ℂ)] using h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hlim : Tendsto (fun t : ℂ ↦ ‖t‖ * (C / r ^ (n + 1) / (1 - ‖t‖ / r))) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℂ ↦ ‖t‖ * (C / r ^ (n + 1) / (1 - ‖t‖ / r))) 0 := by
      fun_prop (disch := simp)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 ∧ ‖t‖ < r :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      (continuous_norm.tendsto' 0 0 norm_zero |>.eventually (gt_mem_nhds hr)))
  have hunif : TendstoUniformlyOn
      (fun (t : ℂ) y ↦ t⁻¹ ^ n • (Φ (c + t) y - ∑ k ∈ Finset.range n, t ^ k • a k y)) (a n)
      (𝓝[≠] 0) U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε), hsmall] with t ht hts y hyU
    rw [dist_comm, dist_eq_norm]
    exact (norm_inv_pow_smul_sub_sum_sub_le hr (hbound · hyU) hts.1 hts.2 (hsum hts.2 hyU)
      n).trans_lt ht
  refine hunif.differentiableOn (hsmall.mono fun t ht ↦ ?_) hU
  exact ((hy (c + t) (by simpa using ht.2)).sub
    (.fun_sum fun k hk ↦ (ih k (Finset.mem_range.mp hk)).const_smul _)).const_smul _

/-- **Taylor coefficients of a bounded holomorphic family are holomorphic in the parameter.** Let
`Φ · y` be complex differentiable on `ball c r` for every `y ∈ U` and `Φ z` be complex
differentiable on the open set `U` for every `z ∈ ball c r`, and let `Φ` be bounded on
`ball c r × V` for a neighbourhood `V` of every point of `U`. Then `y ↦ iteratedDeriv n (Φ · y) c`
is complex differentiable on `U` for every `n`. -/
theorem differentiableOn_iteratedDeriv_of_eventually_norm_le [CompleteSpace E] {Φ : ℂ → V → E}
    {U : Set V} (hU : IsOpen U) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ y ∈ U, DifferentiableOn ℂ (fun z ↦ Φ z y) (ball c r))
    (hy : ∀ z ∈ ball c r, DifferentiableOn ℂ (Φ z) U)
    (hC : ∀ y₀ ∈ U, ∃ C, ∀ᶠ y in 𝓝 y₀, ∀ z ∈ ball c r, ‖Φ z y‖ ≤ C) (n : ℕ) :
    DifferentiableOn ℂ (fun y ↦ iteratedDeriv n (fun z ↦ Φ z y) c) U := by
  intro y₀ hy₀
  obtain ⟨C, hC⟩ := hC y₀ hy₀
  obtain ⟨V, hV, hVo, hy₀V⟩ := _root_.eventually_nhds_iff.1 (hC.and (hU.mem_nhds hy₀))
  exact ((differentiableOn_iteratedDeriv_of_forall_norm_le hVo hr (fun y h ↦ hz y (hV y h).2)
    (fun z h ↦ (hy z h).mono fun y h' ↦ (hV y h').2) (fun z h y h' ↦ (hV y h').1 z h) n) y₀
      hy₀V).differentiableAt (hVo.mem_nhds hy₀V) |>.differentiableWithinAt

end TauCeti
