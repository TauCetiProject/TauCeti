/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener.Space
import TauCeti.Analysis.Fourier.PaleyWiener.Multiplication

/-!
# Extending norm identities to the Paley–Wiener space

The functions `F ∈ PW_t` with `z F ∈ PW_t` are dense in `PW_t` for the norm of `L²(ℝ)`, and they
decay fast enough on the real line that `(1 + x²) |F(x)|² → 0`. This file extends norm identities
from these functions to all of `PW_t`: if `μ` is any measure on `ℝ` and `ν` is bounded by a multiple
of Lebesgue measure, then `‖F‖_{L²(μ)} = ‖F‖_{L²(ν)}` for all `F ∈ PW_t` as soon as it holds when
`z F ∈ PW_t`. Nothing is assumed on `μ`: that `PW_t ⊆ L²(μ)` is part of the conclusion, by Fatou's
lemma.

## Main results

* `TauCeti.tendsto_one_add_sq_mul_norm_sq_of_mul_mem_paleyWienerSpace`: the decay on the real line.
* `TauCeti.exists_seq_tendsto_eLpNorm_sub_of_mem_paleyWienerSpace`: density, for sequences.
* `TauCeti.eLpNorm_eq_of_forall_mul_mem_paleyWienerSpace`: the extension of norm identities.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {t : ℝ} {F : ℂ → ℂ}

/-- If `F` and `z F` are in the Paley–Wiener space, then `(1 + x²) |F(x)|² → 0` as `x → ±∞`. -/
theorem tendsto_one_add_sq_mul_norm_sq_of_mul_mem_paleyWienerSpace (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) (hzF : (fun z ↦ z * F z) ∈ paleyWienerSpace t ht) :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2) * ‖F x‖ ^ 2) (cocompact ℝ) (𝓝 0) := by
  have h := ((tendsto_cocompact_of_mem_paleyWienerSpace ht hF).norm.pow 2).add
    ((tendsto_cocompact_of_mem_paleyWienerSpace ht hzF).norm.pow 2)
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at h
  refine h.congr fun x ↦ ?_
  rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Density of the domain of multiplication by `z`**: each `F ∈ PW_t` is the limit in `L²(ℝ)` of
functions `Fₙ ∈ PW_t` with `z Fₙ ∈ PW_t`. -/
theorem exists_seq_tendsto_eLpNorm_sub_of_mem_paleyWienerSpace (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) :
    ∃ u : ℕ → ℂ → ℂ, (∀ n, u n ∈ paleyWienerSpace t ht) ∧
      (∀ n, (fun z ↦ z * u n z) ∈ paleyWienerSpace t ht) ∧
      Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ (u n - F) x) 2 volume) atTop (𝓝 0) := by
  have hL := memLp_of_mem_paleyWienerSpace ht hF
  have hmem : hL.toLp _ ∈ (paleyWienerBoundarySpace t ht : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
    (mem_paleyWienerBoundarySpace_iff ht).2 ⟨F, hF, hL.coeFn_toLp⟩
  rw [← closure_paleyWienerBoundarySpace_mul_mem ht, mem_closure_iff_seq_limit] at hmem
  obtain ⟨G, hG, hlim⟩ := hmem
  choose u hu hzu hGu using hG
  refine ⟨u, hu, hzu, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm G _ hL).1 hlim).congr fun n ↦ ?_⟩
  refine eLpNorm_congr_ae ?_
  filter_upwards [hGu n] with x hx
  rw [Pi.sub_apply, Pi.sub_apply, hx]

/-- The restriction to the real line of a member of the Paley–Wiener space is strongly
measurable. -/
private theorem aestronglyMeasurable_ofReal (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht)
    (μ : Measure ℝ) : AEStronglyMeasurable (fun x : ℝ ↦ F x) μ :=
  ((differentiable_of_mem_paleyWienerSpace ht hF).continuous.comp
    continuous_ofReal).aestronglyMeasurable

/-- For `ν` bounded by a multiple of Lebesgue measure, `L²(ℝ)`-convergence implies
`L²(ν)`-convergence. -/
private theorem tendsto_eLpNorm_of_le_smul_volume {ν : Measure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ν ≤ c • volume) {f : ℕ → ℝ → ℂ}
    (h : Tendsto (fun n ↦ eLpNorm (f n) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) 2 ν) atTop (𝓝 0) := by
  have h' := ENNReal.Tendsto.const_mul h (.inr (ENNReal.rpow_ne_top_of_nonneg
    (y := (1 / 2 : ℝ≥0∞).toReal) ENNReal.toReal_nonneg hc))
  rw [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ ↦ zero_le)
    fun n ↦ (eLpNorm_mono_measure _ hν).trans (eLpNorm_smul_measure_le _ _ _ _)

section Extension

variable {μ ν : Measure ℝ} {c : ℝ≥0∞} (ht : 0 ≤ t) (hc : c ≠ ∞) (hν : ν ≤ c • volume)
  (h : ∀ F ∈ paleyWienerSpace t ht, (fun z ↦ z * F z) ∈ paleyWienerSpace t ht →
    eLpNorm (fun x : ℝ ↦ F x) 2 μ = eLpNorm (fun x : ℝ ↦ F x) 2 ν)
include hc hν h

/-- One inequality in `TauCeti.eLpNorm_eq_of_forall_mul_mem_paleyWienerSpace`, by Fatou's lemma. -/
private theorem eLpNorm_le_of_forall_mul_mem (hF : F ∈ paleyWienerSpace t ht) :
    eLpNorm (fun x : ℝ ↦ F x) 2 μ ≤ eLpNorm (fun x : ℝ ↦ F x) 2 ν := by
  obtain ⟨u, hu, hzu, hlim⟩ := exists_seq_tendsto_eLpNorm_sub_of_mem_paleyWienerSpace ht hF
  have hpt (x : ℝ) : Tendsto (fun n ↦ u n x) atTop (𝓝 (F x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_apply_le_of_mem_paleyWienerSpace ht (sub_mem (hu n) hF) x) ?_)
    simpa using (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul
      √(t / Real.pi)).mul_const (Real.exp (t * |(x : ℂ).im|))
  have hsum : Tendsto (fun n ↦ eLpNorm (fun x : ℝ ↦ F x) 2 ν +
      eLpNorm (fun x : ℝ ↦ (u n - F) x) 2 ν) atTop (𝓝 (eLpNorm (fun x : ℝ ↦ F x) 2 ν)) := by
    simpa using (tendsto_eLpNorm_of_le_smul_volume hc hν hlim).const_add _
  calc eLpNorm (fun x : ℝ ↦ F x) 2 μ
      ≤ atTop.liminf fun n ↦ eLpNorm (fun x : ℝ ↦ u n x) 2 μ :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ aestronglyMeasurable_ofReal ht (hu n) μ) _
          (aestronglyMeasurable_ofReal ht hF μ) (.of_forall hpt)
    _ ≤ atTop.liminf fun n ↦ eLpNorm (fun x : ℝ ↦ F x) 2 ν +
          eLpNorm (fun x : ℝ ↦ (u n - F) x) 2 ν := by
        refine liminf_le_liminf (.of_forall fun n ↦ ?_)
        rw [h _ (hu n) (hzu n)]
        refine le_of_eq_of_le ?_ (eLpNorm_add_le one_le_two)
        congr 1 with x
        simp
    _ = eLpNorm (fun x : ℝ ↦ F x) 2 ν := hsum.liminf_eq

/-- **Extension of norm identities to the Paley–Wiener space.** Let `ν` be a measure on `ℝ` bounded
by a multiple of Lebesgue measure and let `μ` be any measure on `ℝ`. If the norms of `L²(μ)` and
`L²(ν)` agree on the functions `F ∈ PW_t` with `z F ∈ PW_t`, then they agree on `PW_t`. -/
theorem eLpNorm_eq_of_forall_mul_mem_paleyWienerSpace (hF : F ∈ paleyWienerSpace t ht) :
    eLpNorm (fun x : ℝ ↦ F x) 2 μ = eLpNorm (fun x : ℝ ↦ F x) 2 ν := by
  refine le_antisymm (eLpNorm_le_of_forall_mul_mem ht hc hν h hF) ?_
  obtain ⟨u, hu, hzu, hlim⟩ := exists_seq_tendsto_eLpNorm_sub_of_mem_paleyWienerSpace ht hF
  have h0 := tendsto_eLpNorm_of_le_smul_volume hc hν hlim
  refine ge_of_tendsto' (by simpa using (h0.const_add (eLpNorm (fun x : ℝ ↦ F x) 2 μ)).add h0)
    fun n ↦ ?_
  calc eLpNorm (fun x : ℝ ↦ F x) 2 ν
      ≤ eLpNorm (fun x : ℝ ↦ u n x) 2 ν + eLpNorm (fun x : ℝ ↦ (u n - F) x) 2 ν := by
        refine le_of_eq_of_le ?_ (eLpNorm_sub_le one_le_two)
        congr 1 with x
        simp
    _ ≤ eLpNorm (fun x : ℝ ↦ F x) 2 μ + eLpNorm (fun x : ℝ ↦ (u n - F) x) 2 ν +
          eLpNorm (fun x : ℝ ↦ (u n - F) x) 2 ν := by
        gcongr
        rw [← h _ (hu n) (hzu n)]
        refine le_trans (le_of_eq_of_le ?_ (eLpNorm_add_le one_le_two)) (add_le_add_right
          (eLpNorm_le_of_forall_mul_mem ht hc hν h (sub_mem (hu n) hF)) _)
        congr 1 with x
        simp

end Extension

end TauCeti
