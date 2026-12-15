/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Wronskian criterion for holomorphic functions

A finite family of holomorphic functions on a connected open set `U ⊆ ℂ` is linearly independent
on `U` if and only if its Wronskian `det (f_i^{(j)})` does not vanish identically on `U`. The
Wronskian may still have zeros in `U`; the criterion only asserts that it is not the zero function.

One direction holds for `C^(n-1)` functions over any nontrivially normed field
(`TauCeti.linearIndependent_domRestrict_of_derivWronskian_ne_zero`). The converse is analytic:
it fails for real `C²` functions, since `x ^ 3` and `|x| ^ 3` are independent on `ℝ` with
vanishing Wronskian.

## Main results

* `TauCeti.exists_derivWronskian_ne_zero`: a linearly independent family of holomorphic functions
  on a connected open set has a point of that set where its Wronskian is nonzero.
* `TauCeti.linearIndependent_domRestrict_iff_exists_derivWronskian_ne_zero`: the Wronskian
  criterion for linear independence of holomorphic functions on a connected open set.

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

variable {n : ℕ}

/-- If `f` is linearly independent on the preconnected open set `U` and `f 0` does not vanish on
the nonempty open preconnected subset `B`, then the derivatives of the quotients `f (i + 1) / f 0`
are linearly independent on `B`. -/
private theorem linearIndependent_domRestrict_deriv_div {U B : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) {f : Fin (n + 1) → ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hli : LinearIndependent ℂ fun i ↦ U.domRestrict (f i)) (hB : IsOpen B)
    (hBc : IsConnected B) (hBU : B ⊆ U) (hB0 : ∀ z ∈ B, f 0 z ≠ 0) :
    LinearIndependent ℂ fun i : Fin n ↦ B.domRestrict (deriv fun y ↦ f i.succ y / f 0 y) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hq : ∀ i : Fin n, DifferentiableOn ℂ (fun y ↦ f i.succ y / f 0 y) B :=
    fun i ↦ ((hf i.succ).mono hBU).div ((hf 0).mono hBU) hB0
  -- The combination `∑ c i * f (i + 1) / f 0` has derivative zero on `B`, so it is constant.
  let H : ℂ → ℂ := fun y ↦ ∑ i : Fin n, c i * (f i.succ y / f 0 y)
  have hH : DifferentiableOn ℂ H B :=
    DifferentiableOn.fun_sum fun i _ ↦ (hq i).const_mul (c i)
  have hH' : B.EqOn (deriv H) 0 := by
    intro z hz
    have hdz : ∀ i : Fin n, DifferentiableAt ℂ (fun y ↦ f i.succ y / f 0 y) z :=
      fun i ↦ (hq i).differentiableAt (hB.mem_nhds hz)
    have hcz := congrFun hc ⟨z, hz⟩
    simp only [Finset.sum_apply, Pi.smul_apply, domRestrict_apply, smul_eq_mul,
      Pi.zero_apply] at hcz
    simp only [H, Pi.zero_apply]
    rw [deriv_fun_sum fun i _ ↦ (hdz i).const_mul (c i)]
    simpa only [deriv_const_mul _ (hdz _)] using hcz
  obtain ⟨a, ha⟩ := hB.exists_is_const_of_deriv_eq_zero hBc.isPreconnected hH hH'
  -- Hence `-a • f 0 + ∑ c i • f (i + 1)` vanishes on `B`, and so on `U` by the identity theorem.
  let d : Fin (n + 1) → ℂ := Fin.cons (-a) c
  obtain ⟨z₀, hz₀⟩ := hBc.nonempty
  have hrel : EqOn (fun z ↦ ∑ i, d i * f i z) 0 U := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ) ?_ hUc (hBU hz₀) ?_
    · exact (DifferentiableOn.fun_sum fun i _ ↦ (hf i).const_mul (d i)).analyticOnNhd hU
    · filter_upwards [hB.mem_nhds hz₀] with z hz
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

/-- **Wronskian criterion**, analytic direction. A linearly independent family of holomorphic
functions on a connected open set `U ⊆ ℂ` has nonzero Wronskian at some point of `U`. -/
theorem exists_derivWronskian_ne_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    {f : Fin n → ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hli : LinearIndependent ℂ fun i ↦ U.domRestrict (f i)) :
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
    have hV : IsOpen (U ∩ f 0 ⁻¹' {0}ᶜ) :=
      (hf 0).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z₀ ⟨hz₀U, hz₀⟩
    have hBU : Metric.ball z₀ r ⊆ U := fun z hz ↦ (hrV hz).1
    have hB0 : ∀ z ∈ Metric.ball z₀ r, f 0 z ≠ 0 := fun z hz ↦ (hrV hz).2
    -- Apply the induction hypothesis to the derivatives of the quotients `f (i + 1) / f 0`.
    obtain ⟨z, hzB, hz⟩ := ih Metric.isOpen_ball (Metric.isConnected_ball hr)
      (fun i ↦ ((((hf i.succ).mono hBU).div ((hf 0).mono hBU) hB0)).deriv Metric.isOpen_ball)
      (linearIndependent_domRestrict_deriv_div hU hUc.isPreconnected hf hli Metric.isOpen_ball
        (Metric.isConnected_ball hr) hBU hB0)
    refine ⟨z, hBU hzB, ?_⟩
    have hfz : ∀ i, ContDiffAt ℂ n (f i) z :=
      fun i ↦ ((hf i).contDiffOn hU).contDiffAt (hU.mem_nhds (hBU hzB))
    rw [derivWronskian_eq_pow_mul_derivWronskian_deriv_div hfz (hB0 z hzB)]
    exact mul_ne_zero (pow_ne_zero _ (hB0 z hzB)) hz

/-- **Wronskian criterion.** A finite family of holomorphic functions on a connected open set
`U ⊆ ℂ` is linearly independent on `U` if and only if its Wronskian is nonzero at some point
of `U`. -/
theorem linearIndependent_domRestrict_iff_exists_derivWronskian_ne_zero {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) {f : Fin n → ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) :
    (LinearIndependent ℂ fun i ↦ U.domRestrict (f i)) ↔ ∃ z ∈ U, derivWronskian f z ≠ 0 := by
  refine ⟨exists_derivWronskian_ne_zero hU hUc hf, fun ⟨z, hz, hW⟩ ↦ ?_⟩
  exact linearIndependent_domRestrict_of_derivWronskian_ne_zero (hU.mem_nhds hz)
    (fun i ↦ ((hf i).contDiffOn hU).contDiffAt (hU.mem_nhds hz)) hW

end TauCeti
