/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.DyadicSystem
import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.DyadicSystem.StoppingCubes
import TauCeti.MeasureTheory.Integral.Lebesgue.Superlevel

/-!
# Weak and strong type bounds for the dyadic maximal function of a dyadic system

Let `𝒟` be a dyadic system on a pseudometric measurable space `X`, let `ν` be any measure on `X`,
and let `M_𝒟 f` be the dyadic maximal function of `f : X → F` for `ν`. The cubes of `𝒟` that are
maximal among those of level at least `-N` on which the average of `‖f‖ₑ` exceeds `t` are pairwise
disjoint, and as `N → ∞` they exhaust `{t < M_𝒟 f}`. This gives the bounds below with the constants
of the standard dyadic cubes on `ℝⁿ`. The measure `ν` need be neither doubling nor locally finite,
and `f` need not be measurable.

## Main results

* `TauCeti.DyadicSystem.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral`: the weak type
  `(1, 1)` bound on the superlevel set, `t * ν {t < M_𝒟 f} ≤ ∫⁻ x in {t < M_𝒟 f}, ‖f x‖ₑ ∂ν`.
* `TauCeti.DyadicSystem.mul_measure_lt_dyadicMaximalFunction_le`: the weak type `(1, 1)` bound
  `t * ν {t < M_𝒟 f} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν`.
* `TauCeti.DyadicSystem.rpow_mul_measure_lt_dyadicMaximalFunction_le`: the weak type `(p, p)` bound
  with constant `1`, for `1 ≤ p < ∞`.
* `TauCeti.DyadicSystem.lintegral_dyadicMaximalFunction_rpow_le`: the strong type `(p, p)` bound
  `∫⁻ x, M_𝒟 f x ^ p ∂ν ≤ (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν`, for `1 < p < ∞`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter I and Chapter IV.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.DyadicSystem

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [ENorm F]

/-- **Weak type `(1, 1)` on the superlevel set.** For every measure `ν`, every `f : X → F` and every
`t`, `t * ν {t < M_𝒟 f} ≤ ∫⁻ x in {t < M_𝒟 f}, ‖f x‖ₑ ∂ν`. -/
theorem mul_measure_lt_dyadicMaximalFunction_le_setLIntegral (𝒟 : DyadicSystem X μ)
    (ν : Measure X) (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤
      ∫⁻ x in {x | t < 𝒟.dyadicMaximalFunction ν f x}, ‖f x‖ₑ ∂ν := by
  let B (l : ℤ) := {x | ∃ k ∈ Ici l, t < ⨍⁻ y in 𝒟.cube k (𝒟.centerOf k x), ‖f y‖ₑ ∂ν}
  have hmono : Antitone B := by
    rintro l m hlm x ⟨k, hk, hx⟩
    exact ⟨k, hlm.trans hk, hx⟩
  have hcover : {x | t < 𝒟.dyadicMaximalFunction ν f x} = ⋃ l, B l := by
    ext x
    simp only [mem_ofPred_eq, dyadicMaximalFunction_eq_iSup_centerOf, lt_iSup_iff,
      mem_iUnion, B, mem_Ici]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [hcover, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun l ↦ le_trans ?_ (lintegral_mono_set (subset_iUnion B l))
  have h := 𝒟.mul_measure_biUnion_calderonZygmundCubes_le
    (ν := ν) (g := (‖f ·‖ₑ)) (t := t) (s := Ici l)
  rw [𝒟.biUnion_calderonZygmundCubes_eq (fun _ ↦ ⟨l, fun _ hk ↦ hk.1⟩)] at h
  exact h

/-- **The weak type `(1, 1)` bound for the dyadic maximal function of a dyadic system**, with
constant `1`, for every measure `ν`, every `f : X → F` and every `t`. -/
theorem mul_measure_lt_dyadicMaximalFunction_le (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) (t : ℝ≥0∞) :
    t * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤ ∫⁻ x, ‖f x‖ₑ ∂ν :=
  (𝒟.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral ν f t).trans
    (setLIntegral_le_lintegral _ _)

/-- **The weak type `(p, p)` bound for the dyadic maximal function of a dyadic system**, with
constant `1`, for `1 ≤ p < ∞`, every measure `ν`, every `f : X → F` and every `t`. -/
theorem rpow_mul_measure_lt_dyadicMaximalFunction_le (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) {p : ℝ} (hp : 1 ≤ p) (t : ℝ≥0∞) :
    t ^ p * ν {x | t < 𝒟.dyadicMaximalFunction ν f x} ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  -- By Jensen's inequality, `t < M_𝒟 f x` implies `t ^ p < M_𝒟 (‖f‖ₑ ^ p) x`.
  have hsub : {x | t < 𝒟.dyadicMaximalFunction ν f x} ⊆
      {x | t ^ p < 𝒟.dyadicMaximalFunction ν (fun y ↦ ‖f y‖ₑ ^ p) x} := fun x hx ↦ by
    rw [mem_ofPred_eq, 𝒟.lt_dyadicMaximalFunction_iff] at hx ⊢
    obtain ⟨k, z, hxz, hlt⟩ := hx
    refine ⟨k, z, hxz, ?_⟩
    simpa only [eNorm_eq_self] using
      (ENNReal.rpow_lt_rpow hlt (one_pos.trans_le hp)).trans_le (rpow_laverage_le_laverage_rpow hp)
  calc t ^ p * ν {x | t < 𝒟.dyadicMaximalFunction ν f x}
      ≤ t ^ p * ν {x | t ^ p < 𝒟.dyadicMaximalFunction ν (fun y ↦ ‖f y‖ₑ ^ p) x} := by gcongr
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
      simpa only [eNorm_eq_self] using
        𝒟.mul_measure_lt_dyadicMaximalFunction_le ν (fun y ↦ ‖f y‖ₑ ^ p) (t ^ p)

/-- **The strong type `(p, p)` bound for the dyadic maximal function of a dyadic system.** For
`1 < p < ∞`, every measure `ν` and every `f : X → F`,
`∫⁻ x, M_𝒟 f x ^ p ∂ν ≤ (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν`. -/
theorem lintegral_dyadicMaximalFunction_rpow_le (𝒟 : DyadicSystem X μ) (ν : Measure X)
    (f : X → F) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, 𝒟.dyadicMaximalFunction ν f x ^ p ∂ν ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := one_pos.trans hp
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (div_pos hp0 (sub_pos.2 hp)))
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  obtain ⟨v, hvm, hvle, hvM⟩ := 𝒟.exists_measurable_le_dyadicMaximalFunction_eq ν f
  rw [← hvM]
  refine (lintegral_rpow_le_of_mul_meas_ofReal_lt_le_setLIntegral hp
    (𝒟.measurable_dyadicMaximalFunction ν v).aemeasurable hvm.aemeasurable (fun t ht ↦ ?_)
    fun t _ ↦ by simpa only [eNorm_eq_self] using
      𝒟.mul_measure_lt_dyadicMaximalFunction_le_setLIntegral ν v (ENNReal.ofReal t)).trans ?_
  · rw [hvM]
    exact (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top htop
      (𝒟.rpow_mul_measure_lt_dyadicMaximalFunction_le ν f hp.le _))
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne').ne
  · gcongr with x
    exact hvle x

end TauCeti.DyadicSystem
