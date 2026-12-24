/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Wronskian criterion for analytic functions

A finite family of analytic functions on a connected open set `U ⊆ 𝕜`, over `𝕜 = ℝ` or `ℂ`, is
linearly independent on `U` if and only if its Wronskian `det (f_i^{(j)})` does not vanish
identically on `U`. The Wronskian may still have zeros in `U`; the criterion only asserts that it
is not the zero function. Over `ℂ` it applies to holomorphic functions on an open set, which are
analytic there (`DifferentiableOn.analyticOnNhd`).

One direction holds for `C^(n-1)` functions over any nontrivially normed field
(`TauCeti.linearIndependent_domRestrict_of_derivWronskian_ne_zero`). The converse needs
analyticity: it fails for real `C²` functions, since `x ^ 3` and `|x| ^ 3` are independent on `ℝ`
with vanishing Wronskian.

## Main results

* `TauCeti.exists_derivWronskian_ne_zero`: a linearly independent family of analytic functions
  on a connected open set has a point of that set where its Wronskian is nonzero.
* `TauCeti.linearIndependent_domRestrict_iff_exists_derivWronskian_ne_zero`: the Wronskian
  criterion for linear independence of analytic functions on a connected open set.

## Implementation notes

The analytic direction is proved by induction on the size of the family. Near a point where the
first member `f₀` does not vanish, the Wronskian of `f` is `f₀ ^ (n + 1)` times the Wronskian of
the derivatives of the quotients `f_{i+1} / f₀`
(`TauCeti.derivWronskian_eq_pow_mul_derivWronskian_deriv_div`). A linear relation among these
derivatives on a ball integrates to a relation among the `f_i` there, which the identity theorem
propagates to all of `U`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, Lemma 2.2(a), p. 7.
-/

public section

open Filter Topology Set

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- If `f` is linearly independent and analytic on the preconnected neighborhood `U` of `z₀`, and
`f 0 z₀ ≠ 0`, then on some ball around `z₀` inside `U` on which `f 0` does not vanish, the
derivatives of the quotients `f (i + 1) / f 0` are linearly independent. -/
private theorem exists_ball_linearIndependent_domRestrict_deriv_div {U : Set 𝕜} {z₀ : 𝕜}
    (hU : U ∈ 𝓝 z₀) (hUc : IsPreconnected U) {f : Fin (n + 1) → 𝕜 → 𝕜}
    (hf : ∀ i, AnalyticOnNhd 𝕜 (f i) U) (hli : LinearIndependent 𝕜 fun i ↦ U.domRestrict (f i))
    (h0 : f 0 z₀ ≠ 0) :
    ∃ r > 0, Metric.ball z₀ r ⊆ U ∧ (∀ z ∈ Metric.ball z₀ r, f 0 z ≠ 0) ∧
      LinearIndependent 𝕜 fun i : Fin n ↦
        (Metric.ball z₀ r).domRestrict (deriv fun y ↦ f i.succ y / f 0 y) := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU ((hf 0 z₀ (mem_of_mem_nhds hU)).continuousAt.eventually_ne h0))
  set B := Metric.ball z₀ r
  have hBU : B ⊆ U := fun z hz ↦ (hrV hz).1
  have hB0 : ∀ z ∈ B, f 0 z ≠ 0 := fun z hz ↦ (hrV hz).2
  refine ⟨r, hr, hBU, hB0, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  have hq : ∀ i : Fin n, AnalyticOnNhd 𝕜 (fun y ↦ f i.succ y / f 0 y) B :=
    fun i ↦ ((hf i.succ).mono hBU).div ((hf 0).mono hBU) hB0
  -- The combination `∑ c i * f (i + 1) / f 0` has derivative zero on `B`, so it is constant.
  let H : 𝕜 → 𝕜 := fun y ↦ ∑ i : Fin n, c i * (f i.succ y / f 0 y)
  have hH : DifferentiableOn 𝕜 H B :=
    DifferentiableOn.fun_sum fun i _ ↦ (hq i).differentiableOn.const_mul (c i)
  have hH' : B.EqOn (deriv H) 0 := by
    intro z hz
    have hdz : ∀ i : Fin n, DifferentiableAt 𝕜 (fun y ↦ f i.succ y / f 0 y) z :=
      fun i ↦ (hq i z hz).differentiableAt
    have hcz := congrFun hc ⟨z, hz⟩
    simp only [Finset.sum_apply, Pi.smul_apply, domRestrict_apply, smul_eq_mul,
      Pi.zero_apply] at hcz
    simp only [H, Pi.zero_apply]
    rw [deriv_fun_sum fun i _ ↦ (hdz i).const_mul (c i)]
    simpa only [deriv_const_mul _ (hdz _)] using hcz
  obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z₀ r).isPreconnected hH hH'
  -- Hence `-a • f 0 + ∑ c i • f (i + 1)` vanishes on `B`, and so on `U` by the identity theorem.
  let d : Fin (n + 1) → 𝕜 := Fin.cons (-a) c
  have hrel : EqOn (fun z ↦ ∑ i, d i * f i z) 0 U := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := 𝕜) ?_ hUc
      (mem_of_mem_nhds hU) ?_
    · exact Finset.analyticOnNhd_fun_sum _ fun i _ ↦ analyticOnNhd_const.mul (hf i)
    · filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      have hz0 := hB0 z hz
      have haz := ha z hz
      simp only [H] at haz
      simp only [Fin.sum_univ_succ, d, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, ← haz]
      rw [neg_mul, neg_add_eq_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hd := Fintype.linearIndependent_iff.mp hli d <| funext fun z ↦ by
    simpa [Finset.sum_apply] using hrel z.property
  intro i
  simpa [d] using hd i.succ

/-- **Wronskian criterion**, analytic direction. A linearly independent family of analytic
functions on a connected open set `U ⊆ 𝕜` has nonzero Wronskian at some point of `U`. -/
theorem exists_derivWronskian_ne_zero {U : Set 𝕜} (hU : IsOpen U) (hUc : IsConnected U)
    {f : Fin n → 𝕜 → 𝕜} (hf : ∀ i, AnalyticOnNhd 𝕜 (f i) U)
    (hli : LinearIndependent 𝕜 fun i ↦ U.domRestrict (f i)) :
    ∃ z ∈ U, derivWronskian f z ≠ 0 := by
  induction n generalizing U with
  | zero =>
    obtain ⟨z, hz⟩ := hUc.nonempty
    exact ⟨z, hz, by simp⟩
  | succ n ih =>
    -- `f 0` is not identically zero on `U`; take a ball in `U` on which it does not vanish.
    obtain ⟨z₀, hz₀U, hz₀⟩ : ∃ z ∈ U, f 0 z ≠ 0 := by
      by_contra! h
      exact hli.ne_zero 0 (funext fun z ↦ h z z.property)
    obtain ⟨r, hr, hBU, hB0, hli'⟩ := exists_ball_linearIndependent_domRestrict_deriv_div
      (hU.mem_nhds hz₀U) hUc.isPreconnected hf hli hz₀
    -- Apply the induction hypothesis to the derivatives of the quotients `f (i + 1) / f 0`.
    obtain ⟨z, hzB, hz⟩ := ih Metric.isOpen_ball (Metric.isConnected_ball hr)
      (fun i ↦ (((hf i.succ).mono hBU).div ((hf 0).mono hBU) hB0).deriv) hli'
    refine ⟨z, hBU hzB, ?_⟩
    rw [derivWronskian_eq_pow_mul_derivWronskian_deriv_div
      (fun i ↦ (hf i z (hBU hzB)).contDiffAt) (hB0 z hzB)]
    exact mul_ne_zero (pow_ne_zero _ (hB0 z hzB)) hz

/-- **Wronskian criterion.** A finite family of analytic functions on a connected open set
`U ⊆ 𝕜` is linearly independent on `U` if and only if its Wronskian is nonzero at some point
of `U`. -/
theorem linearIndependent_domRestrict_iff_exists_derivWronskian_ne_zero {U : Set 𝕜}
    (hU : IsOpen U) (hUc : IsConnected U) {f : Fin n → 𝕜 → 𝕜}
    (hf : ∀ i, AnalyticOnNhd 𝕜 (f i) U) :
    (LinearIndependent 𝕜 fun i ↦ U.domRestrict (f i)) ↔ ∃ z ∈ U, derivWronskian f z ≠ 0 := by
  refine ⟨exists_derivWronskian_ne_zero hU hUc hf, fun ⟨z, hz, hW⟩ ↦ ?_⟩
  exact linearIndependent_domRestrict_of_derivWronskian_ne_zero (hU.mem_nhds hz)
    (fun i ↦ (hf i z hz).contDiffAt) hW

end TauCeti
