/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.Regularity.Hessian.Freezing
public import TauCeti.Analysis.PDE.Regularity.Hessian.IntegrabilityGain
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Interior `W^{2,q}` regularity for continuous principal coefficients

Let `E` be a finite-dimensional real inner product space, `Ω ⊆ E` open and `1 < p, q < ∞`. Let `a`
be a field of endomorphisms of `E`, continuous on `Ω` and elliptic at each point of `Ω`:
`λₓ ‖ξ‖² ≤ ⟪a(x) ξ, ξ⟫` for some `λₓ > 0`. This file proves the interior part of
Gilbarg–Trudinger, Lemma 9.16: a strong solution `u ∈ W^{2,p}(Ω)` of

`tr (a D²u) = f`

with `f`, `u` and the weak gradient `∇u` in `L^q(Ω)` lies in `W^{2,q}` near every point of `Ω`
(`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`). The exponents
`p` and `q` are unrelated: the statement improves integrability when `q > p` and is a localization
statement when `q < p`.

Lower-order terms are covered: if `u` solves `tr (a D²u) + ⟪b, ∇u⟫ + c u = f` with bounded
measurable `b` and `c`, then `tr (a D²u) = f - ⟪b, ∇u⟫ - c u`, and the right side lies in `L^q(Ω)`
because `u` and `∇u` do.

## The argument

Fix `x₀ ∈ Ω`, freeze the coefficient at `A = a(x₀)` with ellipticity constant `λ`, and let `δ` be
the constant of the whole-space integrability gain for a frozen elliptic operator
(`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`). By continuity
there is `ρ > 0` with `K = closedBall x₀ (2ρ) ⊆ Ω` and `‖a(x) - A‖ ≤ δ λ` on `K`. Let `ζ` be a
smooth cutoff equal to `1` on `closedBall x₀ ρ` and supported in `B(x₀, 2ρ)`. The product `ζ u`,
extended by zero, is an element `w` of `W^{2,p}(E)` with weak Hessian `ζ D²u + T` on `K` and `0`
off `K`, where `T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ` is the Leibniz remainder
(`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`). So `w` solves

`tr (ã D²w) = 1_K (ζ f + tr (a T))`,

where `ã = a` on `K` and `ã = A` off `K`, so that `‖ã - A‖ ≤ δ λ` everywhere. The right side lies
in `L^q(E)` since `a` is bounded on `K` and `u, ∇u ∈ L^q(Ω)`, and so does the value `ζ u` of `w`.
The whole-space theorem places `w` in `W^{2,q}(E)`, and on `B(x₀, ρ)`, where `ζ = 1`, `w` is `u`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16, and the proof of Theorem 9.11 (freezing the coefficients and localizing by a
  cutoff).
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {Omega : Opens E}

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- By continuity, a coefficient continuous on `Ω` stays within `ε` of its value at `x₀` on a
closed ball `closedBall x₀ (2ρ) ⊆ Ω`. -/
private theorem exists_closedBall_subset_and_norm_sub_le {a : E → E →L[ℝ] E}
    (ha : ContinuousOn a Omega) {x₀ : E} (hx₀ : x₀ ∈ Omega) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, closedBall x₀ (2 * ρ) ⊆ Omega ∧
      ∀ x ∈ closedBall x₀ (2 * ρ), ‖a x - a x₀‖ ≤ ε := by
  obtain ⟨η, hη, hηΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨θ, hθ, hθa⟩ :=
    Metric.continuousAt_iff.1 (ha.continuousAt (Omega.isOpen.mem_nhds hx₀)) ε hε
  have hm : 0 < min η θ := lt_min hη hθ
  have hlt : ∀ x ∈ closedBall x₀ (2 * (min η θ / 3)), dist x x₀ < min η θ := fun x hx ↦ by
    rw [mem_closedBall] at hx
    linarith
  refine ⟨min η θ / 3, by positivity, fun x hx ↦ hηΩ ?_, fun x hx ↦ ?_⟩
  · exact mem_ball.2 ((hlt x hx).trans_le (min_le_left _ _))
  · rw [← dist_eq_norm]
    exact (hθa ((hlt x hx).trans_le (min_le_right _ _))).le

/-- **Interior `W^{2,q}` regularity for continuous principal coefficients** (Gilbarg–Trudinger,
Lemma 9.16). Let `1 < p, q < ∞`, let `Ω ⊆ E` be open, and let `a` be a field of endomorphisms of
`E`, continuous on `Ω`, with `λₓ ‖ξ‖² ≤ ⟪a(x) ξ, ξ⟫` for some `λₓ > 0` at each `x ∈ Ω`. Let
`u ∈ W^{2,p}(Ω)` solve `tr (a D²u) = f` almost everywhere on `Ω`, where `f`, the value of `u` and
its weak gradient `∇u = TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` lie in
`L^q(Ω)`. Then every `x₀ ∈ Ω` has a ball `B(x₀, ρ) ⊆ Ω` on which `u` lies in `W^{2,q}`: some
`v ∈ W^{2,q}(B(x₀, ρ))` has the value and the weak Hessian of `u` there.

No relation between `p` and `q` is assumed, and `a` need not be symmetric. Lower-order terms
`⟪b, ∇u⟫ + c u` with bounded measurable `b` and `c` are covered by moving them into `f`, which
keeps `f` in `L^q(Ω)` because `u` and `∇u` lie there. -/
theorem exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) {a : E → E →L[ℝ] E}
    (ha : ContinuousOn a Omega) (hell : ∀ x ∈ Omega, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure E) Omega p 2) {f : E → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set E)))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set E)))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set E)))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 u x)) = f x)
    {x₀ : E} (hx₀ : x₀ ∈ Omega) :
    ∃ ρ > 0, ball x₀ ρ ⊆ Omega ∧
      ∃ v : Wkp (volume : Measure E) ⟨ball x₀ ρ, isOpen_ball⟩ q 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : E → IteratedGradient E 1) =ᵐ[volume.restrict (ball x₀ ρ)]
          Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, hgain⟩ :=
    exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le (E := E) hp hp_top hq
      hq_top
  obtain ⟨lam, hlam, hA⟩ := hell x₀ hx₀
  obtain ⟨ρ, hρ, hKΩ, hosc⟩ := exists_closedBall_subset_and_norm_sub_le ha hx₀ (mul_pos hδ hlam)
  set K := closedBall x₀ (2 * ρ)
  have hKm : MeasurableSet K := isClosed_closedBall.measurableSet
  have hBK : ball x₀ ρ ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : ρ ≤ 2 * ρ))
  -- A cutoff `ζ`, equal to `1` on `closedBall x₀ ρ` and supported in `B(x₀, 2ρ)`.
  obtain ⟨zeta, hzeta, -, hone, hcpt, hts⟩ :=
    (isCompact_closedBall x₀ ρ).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : ρ < 2 * ρ))
  have hzetaTop : MemLp zeta ∞ volume := hzeta.continuous.memLp_top_of_hasCompactSupport hcpt _
  obtain ⟨w, hwv, hwD, hR⟩ := Wkp.exists_value_ae_eq_indicator_mul hp_top hKΩ hzeta hcpt
    (hts.trans ball_subset_closedBall) u
  -- The whole-space integrability gain for `w = ζ u` and the coefficient `A + 1_K (a - A)`.
  obtain ⟨hb, hbδ⟩ := aestronglyMeasurable_add_indicator_sub_and_norm_sub_le (μ := volume) hKm
    ((ha.mono hKΩ).aestronglyMeasurable hKm) (mul_pos hδ hlam).le hosc
  obtain ⟨v₀, hv₀, -⟩ := hgain (a x₀) lam hlam hA _ hb (ae_of_all _ hbδ) w _
    (inter_eq_right.2 hKΩ ▸ memLp_indicator_mul_add_traceCLM_comp_leibnizRemainder
      (isCompact_closedBall x₀ (2 * ρ)) hzeta hzetaTop
      (ha.aestronglyMeasurable Omega.isOpen.measurableSet) (Λ := ‖a x₀‖ + δ * lam) (fun x hx ↦
        (norm_le_norm_add_norm_sub' (a x) (a x₀)).trans (by linarith [hosc x hx.2])) u hf huq hgq
      hR)
    (((memLp_indicator_iff_restrict hKm.nullMeasurableSet).2
      ((hzetaTop.restrict K).fun_mul (huq.mono_measure (Measure.restrict_mono hKΩ le_rfl)))).ae_eq
        hwv.symm)
    ((inter_eq_right.2 hKΩ ▸ ae_traceCLM_comp_eq_indicator_of_eqOn
      (hts.trans ball_subset_closedBall) (fun x hx ↦ by rw [indicator_of_mem hx.2, add_sub_cancel])
      ((ae_restrict_iff' Omega.isOpen.measurableSet).1
        (htr.mono fun x hx ↦ (traceCLM_apply _).trans hx)) hwD).mono
      fun x hx ↦ (traceCLM_apply _).symm.trans hx)
  -- On `B(x₀, ρ)`, where `ζ = 1`, the value of `w` is that of `u`.
  have hBΩ : (⟨ball x₀ ρ, isOpen_ball⟩ : Opens E) ≤ Omega := fun x hx ↦ hKΩ (hBK hx)
  have hval : (Wkp.value 2 v₀ : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 u := by
    filter_upwards [ae_restrict_of_ae (hv₀.trans hwv), ae_restrict_mem measurableSet_ball]
      with x h hx
    rw [h, indicator_of_mem (hBK hx), interior_subset (hone (ball_subset_closedBall hx)), one_mul]
  exact ⟨ρ, hρ, hBK.trans hKΩ, Wkp.restrictL le_top 2 v₀,
    (Wkp.value_restrictL_ae le_top 2 v₀).trans hval,
    Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq le_top hBΩ 1 hval⟩

end TauCeti
