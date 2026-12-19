/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Potential
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Smooth division under the conjugate Wirtinger derivative

When the conjugate Wirtinger derivative of a function `f` factors as `(z - a) • η z`
near `a`, the local Cauchy transform removes the inhomogeneous term. Holomorphic division
of the remainder then factors `f z - f a` as `(z - a) • g z`. The quotient is `C^n` at `a`
when `η` is `C^n` near `a`, and its conjugate Wirtinger derivative is `η` near `a`. This is the
local smooth division used for exactness of the positive point twist.
-/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- If `∂bar f = (z - a) • η` near `a`, there is a quotient `g` of `f - f a` by `z - a`
such that `∂bar g = η` near `a`. The quotient is `C^n` at `a` if the source `η` is `C^n`
on an open neighbourhood of `a`, with `n ≥ 1`. -/
private theorem exists_contDiffAt_sub_smul_and_conjWirtingerDeriv_apply_one_eventually_eq
    {n : ℕ∞} (hn : 1 ≤ n) {U : Set ℂ} (hU : IsOpen U) {f η : ℂ → F} {a : ℂ} (ha : a ∈ U)
    (hf : DifferentiableOn ℝ f U) (hη : ContDiffOn ℝ n η U)
    (heq : ∀ᶠ z in 𝓝 a, conjWirtingerDeriv f z 1 = (z - a) • η z) :
    ∃ g : ℂ → F, ContDiffAt ℝ n g a ∧ ∀ᶠ z in 𝓝 a,
      f z - f a = (z - a) • g z ∧ conjWirtingerDeriv g z 1 = η z := by
  obtain ⟨u, hu, hdu⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eventually_eq hn hU hη ha
  let c : ℂ → ℂ := fun z ↦ z - a
  let r : ℂ → F := f - (fun z ↦ c z • u z)
  have hc (z : ℂ) : DifferentiableAt ℂ c z := differentiableAt_id.sub_const a
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hu' (z : ℂ) : DifferentiableAt ℝ u z := hu.differentiable (by exact_mod_cast hn0) z
  have hr : AnalyticAt ℂ r a := by
    have hUev : ∀ᶠ z in 𝓝 a, z ∈ U := hU.mem_nhds ha
    obtain ⟨δ, hδ, hV⟩ := Metric.eventually_nhds_iff_ball.1 (hUev.and (heq.and hdu))
    have hcu : Differentiable ℝ (fun z ↦ c z • u z) :=
      fun z ↦ ((hc z).restrictScalars ℝ).fun_smul (hu' z)
    have hrV : DifferentiableOn ℂ r (Metric.ball a δ) := by
      apply differentiableOn_sub_of_conjWirtingerDeriv_eq Metric.isOpen_ball
        (hf.mono fun z hz ↦ (hV z hz).1) hcu.differentiableOn
      intro z hz
      obtain ⟨-, hfz, huz⟩ := hV z hz
      rw [conjWirtingerDeriv_smul_apply ((hc z).restrictScalars ℝ) (hu' z),
        (hc z).conjWirtingerDeriv_eq_zero]
      simp [c, hfz, huz]
    exact hrV.analyticAt (Metric.ball_mem_nhds _ hδ)
  have hq : AnalyticAt ℂ (dslope r a) a := hr.dslope a
  refine ⟨dslope r a + u, (hq.contDiffAt.restrict_scalars (𝕜 := ℝ)).add hu.contDiffAt, ?_⟩
  filter_upwards [hq.eventually_analyticAt, hdu] with z hz huz
  constructor
  · have hra : r a = f a := by simp [r, c]
    rw [Pi.add_apply, smul_add, sub_smul_dslope, hra]
    simp only [r, Pi.sub_apply, c]
    abel
  · have hz' := hz.differentiableAt
    rw [conjWirtingerDeriv_add (hz'.restrictScalars ℝ) (hu' z), hz'.conjWirtingerDeriv_eq_zero]
    simp [huz]

/-- The canonical divided difference `dslope f a` is the quotient of the previous lemma. -/
private theorem contDiffAt_dslope_and_conjWirtingerDeriv_dslope_apply_one_eventually_eq
    {n : ℕ∞} (hn : 1 ≤ n) {U : Set ℂ} (hU : IsOpen U) {f η : ℂ → F} {a : ℂ} (ha : a ∈ U)
    (hf : DifferentiableOn ℝ f U) (hη : ContDiffOn ℝ n η U)
    (heq : ∀ᶠ z in 𝓝 a, conjWirtingerDeriv f z 1 = (z - a) • η z) :
    ContDiffAt ℝ n (dslope f a) a ∧
      ∀ᶠ z in 𝓝 a, conjWirtingerDeriv (dslope f a) z 1 = η z := by
  obtain ⟨g, hg, hq⟩ :=
    exists_contDiffAt_sub_smul_and_conjWirtingerDeriv_apply_one_eventually_eq hn hU ha hf hη heq
  have hfa : DifferentiableAt ℂ f a := by
    refine (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      ((hf a ha).differentiableAt (hU.mem_nhds ha))).2 ?_
    simpa using heq.self_of_nhds
  have hcancel {z : ℂ} (hz : z ≠ a) (h : f z - f a = (z - a) • g z) :
      dslope f a z = g z :=
    smul_right_injective F (sub_ne_zero.2 hz) ((sub_smul_dslope f a z).trans h)
  have hpunct : dslope f a =ᶠ[𝓝[≠] a] g := by
    filter_upwards [hq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hza
    exact hcancel hza hz.1
  have hcenter : dslope f a a = g a :=
    tendsto_nhds_unique_of_eventuallyEq
      ((continuousAt_dslope_same.2 hfa).mono_left nhdsWithin_le_nhds)
      (hg.continuousAt.mono_left nhdsWithin_le_nhds) hpunct
  have hfull := eventuallyEq_nhds_of_eventuallyEq_nhdsNE hpunct hcenter
  refine ⟨hg.congr_of_eventuallyEq hfull, ?_⟩
  filter_upwards [hfull.eventuallyEq_nhds, hq] with z hz he
  rw [hz.conjWirtingerDeriv_eq, he.2]

/-- If `∂bar f z = (z - a) • η z` near `a`, with `f` real-differentiable and `η` `C^n` on an
open neighbourhood `U` of `a` (`1 ≤ n`), then `dslope f a` is `C^n` at `a`. -/
theorem contDiffAt_dslope_of_conjWirtingerDeriv_apply_one_eq_smul
    {n : ℕ∞} (hn : 1 ≤ n) {U : Set ℂ} (hU : IsOpen U) {f η : ℂ → F} {a : ℂ} (ha : a ∈ U)
    (hf : DifferentiableOn ℝ f U) (hη : ContDiffOn ℝ n η U)
    (heq : ∀ᶠ z in 𝓝 a, conjWirtingerDeriv f z 1 = (z - a) • η z) :
    ContDiffAt ℝ n (dslope f a) a :=
  (contDiffAt_dslope_and_conjWirtingerDeriv_dslope_apply_one_eventually_eq hn hU ha hf hη heq).1

/-- If `∂bar f z = (z - a) • η z` near `a`, with `f` real-differentiable and `η` `C^n` on an
open neighbourhood `U` of `a` (`1 ≤ n`), then `∂bar (dslope f a) = η` near `a`. -/
theorem conjWirtingerDeriv_dslope_apply_one_eventually_eq_of_conjWirtingerDeriv_apply_one_eq_smul
    {n : ℕ∞} (hn : 1 ≤ n) {U : Set ℂ} (hU : IsOpen U) {f η : ℂ → F} {a : ℂ} (ha : a ∈ U)
    (hf : DifferentiableOn ℝ f U) (hη : ContDiffOn ℝ n η U)
    (heq : ∀ᶠ z in 𝓝 a, conjWirtingerDeriv f z 1 = (z - a) • η z) :
    ∀ᶠ z in 𝓝 a, conjWirtingerDeriv (dslope f a) z 1 = η z :=
  (contDiffAt_dslope_and_conjWirtingerDeriv_dslope_apply_one_eventually_eq hn hU ha hf hη heq).2

end TauCeti
