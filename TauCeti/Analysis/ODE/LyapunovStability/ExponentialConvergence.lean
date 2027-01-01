/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Normed.Algebra.Exponential.UniformDecay
import TauCeti.Analysis.ODE.Gronwall.Bootstrap

/-!
# Exponential convergence to a linearly stable equilibrium

Let `v` be a vector field on a Banach space `F` which has derivative `B` at `y₀`, with
`exp (s B) → 0` as `s → ∞`. Every solution of `Y' = v Y` on `[a, ∞)` that converges to `y₀`
converges exponentially fast: `‖Y τ - y₀‖ ≤ M e^{-c τ}` for some `c > 0`
(`HasFDerivAt.exists_norm_sub_le_mul_exp_of_tendsto`). The field need not be continuous away from
`y₀`, and `v y₀ = 0` is a consequence of the convergence.

In finite dimensions and for a `C¹` field, the solutions that start near `y₀` do converge
(`TauCeti.isExponentiallyStable_of_re_neg`); here the convergence is a hypothesis.

## Proof

By the uniform decay `‖exp (s B)‖ ≤ C e^{-2 c s}` and variation of constants, in the form of a
mean value inequality for `σ ↦ exp ((t - σ) B) (Y σ - y₀)`, a bound `M e^{-c (σ - S)}` on `[S, t]`
improves at time `t` to `(C ‖Y S - y₀‖ + M / 2) e^{-c (t - S)}`, if `S` is so large that the
nonlinear part of `v` is small along `Y` on `[S, ∞)`.

## References

* F. Verhulst, *Methods and Applications of Singular Perturbations*, Texts in Applied Mathematics
  50, Springer, 2005, §8.3.
-/

public section

open Asymptotics Filter Set Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- One step of the bootstrap: a bound `M e^{-c (σ - S)}` on `[S, t]` improves at time `t`. -/
private theorem norm_le_of_forall_norm_sub_apply_le {B : F →L[ℝ] F} {z z' : ℝ → F}
    {C c M S t : ℝ} (hc : 0 < c) (hSt : S ≤ t)
    (hB : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • B)‖ ≤ C * Real.exp (-(2 * c) * s))
    (hz : ∀ σ ∈ Ici S, HasDerivWithinAt z (z' σ) (Ici σ) σ) (hzc : ContinuousOn z (Icc S t))
    (hrem : ∀ σ ∈ Ici S, ‖z' σ - B (z σ)‖ ≤ c / (2 * C) * ‖z σ‖)
    (hzM : ∀ σ ∈ Icc S t, ‖z σ‖ ≤ M * Real.exp (-c * (σ - S))) :
    ‖z t‖ ≤ (C * ‖z S‖ + M / 2) * Real.exp (-c * (t - S)) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hzM S (left_mem_Icc.2 hSt))
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [Subsingleton.elim (z t) 0, Subsingleton.elim (z S) 0, norm_zero, mul_zero, zero_add]
    positivity
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (by simpa using hB 0 le_rfl)
  have hE (σ : ℝ) : HasDerivAt (fun σ : ℝ ↦ NormedSpace.exp ((t - σ) • B))
      (-(NormedSpace.exp ((t - σ) • B) * B)) σ :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) B (t - σ)).comp_const_sub t σ
  have hφ (σ : ℝ) (hσ : σ ∈ Ico S t) :
      HasDerivWithinAt (fun σ ↦ NormedSpace.exp ((t - σ) • B) (z σ))
        (NormedSpace.exp ((t - σ) • B) (z' σ - B (z σ))) (Ici σ) σ :=
    ((hE σ).hasDerivWithinAt.clm_apply (hz σ hσ.1)).congr_deriv (by
      rw [map_sub, neg_apply, mul_apply_eq_comp]; abel)
  have hG (σ : ℝ) : HasDerivAt (fun σ : ℝ ↦ C * ‖z S‖ * Real.exp (-c * (t - S)) +
        M / 2 * Real.exp (-c * (t - S)) * Real.exp (-c * (t - σ)))
      (M / 2 * Real.exp (-c * (t - S)) * (Real.exp (-c * (t - σ)) * c)) σ := by
    simpa using ((((hasDerivAt_id σ).const_sub t).const_mul (-c)).exp.const_mul
      (M / 2 * Real.exp (-c * (t - S)))).const_add (C * ‖z S‖ * Real.exp (-c * (t - S)))
  have hexp {r : ℝ} (hr : 0 ≤ r) : Real.exp (-(2 * c) * r) ≤ Real.exp (-c * r) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hbound (σ : ℝ) (hσ : σ ∈ Ico S t) :
      ‖NormedSpace.exp ((t - σ) • B) (z' σ - B (z σ))‖ ≤
        M / 2 * Real.exp (-c * (t - S)) * (Real.exp (-c * (t - σ)) * c) := by
    have hsplit : Real.exp (-(2 * c) * (t - σ)) * Real.exp (-c * (σ - S)) =
        Real.exp (-c * (t - S)) * Real.exp (-c * (t - σ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ ≤ C * Real.exp (-(2 * c) * (t - σ)) *
          (c / (2 * C) * (M * Real.exp (-c * (σ - S)))) := by
          refine ContinuousLinearMap.le_of_opNorm_le_of_le _ (hB _ (sub_nonneg.2 hσ.2.le))
            ((hrem σ hσ.1).trans ?_)
          gcongr
          exact hzM σ (Ico_subset_Icc_self hσ)
      _ = C * (c / (2 * C)) * M *
          (Real.exp (-(2 * c) * (t - σ)) * Real.exp (-c * (σ - S))) := by ring
      _ = _ := by rw [hsplit]; field_simp
  have hstart : ‖NormedSpace.exp ((t - S) • B) (z S)‖ ≤ C * ‖z S‖ * Real.exp (-c * (t - S)) +
      M / 2 * Real.exp (-c * (t - S)) * Real.exp (-c * (t - S)) := by
    refine ((ContinuousLinearMap.le_of_opNorm_le _ ((hB _ (sub_nonneg.2 hSt)).trans
      (mul_le_mul_of_nonneg_left (hexp (sub_nonneg.2 hSt)) hC.le)) _).trans_eq
        (mul_right_comm _ _ _)).trans (le_add_of_nonneg_right (by positivity))
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (((continuous_iff_continuousAt.2 fun σ ↦ (hE σ).continuousAt).continuousOn).clm_apply hzc)
    hφ hstart hG hbound (right_mem_Icc.2 hSt)
  simpa [add_mul] using h

/-- **Exponential convergence to a linearly stable equilibrium.** Let `v` have derivative `B` at
`y₀`, where `exp (s B) → 0` as `s → ∞`. If a solution `Y` of `Y' = v Y` on `[a, ∞)` tends to `y₀`,
then `‖Y τ - y₀‖ ≤ M e^{-c τ}` for all `τ ≥ a`, with constants `M` and `c > 0` that may depend on
the solution. -/
theorem _root_.HasFDerivAt.exists_norm_sub_le_mul_exp_of_tendsto {v : F → F} {B : F →L[ℝ] F}
    {y₀ : F} {Y : ℝ → F} {a : ℝ} (hv : HasFDerivAt v B y₀)
    (hB : Tendsto (fun s : ℝ ↦ NormedSpace.exp (s • B)) atTop (𝓝 0))
    (hY : IsIntegralCurveOn Y (fun _ ↦ v) (Ici a)) (hlim : Tendsto Y atTop (𝓝 y₀)) :
    ∃ M : ℝ, ∃ c > (0 : ℝ), ∀ τ ∈ Ici a, ‖Y τ - y₀‖ ≤ M * Real.exp (-c * τ) := by
  obtain ⟨C, ω, hC, hω, hdecay⟩ := (isCompact_singleton (x := ())).exists_norm_exp_smul_le
    (A := fun _ ↦ B) continuousOn_const fun _ _ ↦ hB
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, ω = 2 * c := ⟨ω / 2, half_pos hω, by ring⟩
  have hv0 : v y₀ = 0 := apply_eq_zero_of_tendsto_atTop_of_hasDerivAt hv.continuousAt
    ((eventually_gt_atTop a).mono fun t ht ↦ (hY t ht.le).hasDerivAt (Ici_mem_nhds ht)) hlim
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hlim.eventually
    (hv.isLittleO.def (by positivity : 0 < c / (2 * C)))).and (eventually_ge_atTop a))
  have haS : a ≤ S := (hS S le_rfl).2
  have hzc : ContinuousOn (fun τ ↦ Y τ - y₀) (Ici a) := hY.continuousOn.sub continuousOn_const
  -- Exponential decay from time `S` on, by the bootstrap.
  have hlate (t : ℝ) (ht : S ≤ t) :
      ‖Y t - y₀‖ ≤ 2 * (C * ‖Y S - y₀‖) * Real.exp (-c * (t - S)) := by
    have hsub : Icc S t ⊆ Ici a := fun σ hσ ↦ haS.trans hσ.1
    refine (le_two_mul_exp_add_of_forall_le (Q := 0) ht (hzc.mono hsub).norm (by positivity)
      fun τ hτ M _ hzM ↦ ?_).trans_eq (add_zero _)
    simp only [add_zero] at hzM ⊢
    refine norm_le_of_forall_norm_sub_apply_le hc hτ.1 (fun s hs ↦ hdecay () rfl s hs)
      (z' := fun σ ↦ v (Y σ)) (fun σ hσ ↦ ?_)
      (hzc.mono ((Icc_subset_Icc_right hτ.2).trans hsub)) (fun σ hσ ↦ ?_) hzM
    · exact ((hY σ (haS.trans hσ)).mono (Ici_subset_Ici.2 (haS.trans hσ))).sub_const y₀
    · simpa [hv0] using (hS σ hσ).1
  -- On `[a, S]` the solution is bounded.
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a S)
    (hzc.mono Icc_subset_Ici_self)
  refine ⟨max M₁ (2 * (C * ‖Y S - y₀‖)) * Real.exp (c * S), c, hc, fun τ hτ ↦ ?_⟩
  have hexp : Real.exp (c * S) * Real.exp (-c * τ) = Real.exp (-c * (τ - S)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_assoc, hexp]
  rcases le_total S τ with h | h
  · exact (hlate τ h).trans (by gcongr; exact le_max_right _ _)
  · have h0 : 0 ≤ max M₁ (2 * (C * ‖Y S - y₀‖)) :=
      le_max_of_le_right (by positivity)
    refine ((hM₁ τ ⟨hτ, h⟩).trans (le_max_left _ _)).trans (le_mul_of_one_le_right h0 ?_)
    exact Real.one_le_exp (by nlinarith)

end TauCeti
