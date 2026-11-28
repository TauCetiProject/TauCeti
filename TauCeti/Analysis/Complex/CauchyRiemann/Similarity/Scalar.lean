/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Similarity.Weak
public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Basic
public import TauCeti.Analysis.Sobolev.Local.Norm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Scalar and weak vector similarity

On the complex line, the smooth equation `bar∂ f = a f` is the weak vector equation with
`J = i` and zeroth-order term multiplication by `-2a`. The factor from the scalar integrating
potential is multiplication by its exponential, which is locally Sobolev and takes values
in units. Any weak vector factorization gives the same analytic order as the scalar one.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {p : ℝ≥0∞} {k : ℕ∞} {Ω : Opens ℂ} {a f : ℂ → ℂ} {z₀ : ℂ}

local notation "J" => (I • ContinuousLinearMap.id ℝ ℂ)
local notation "C" a => (fun z : ℂ ↦ (-(2 : ℂ) * a z) • ContinuousLinearMap.id ℝ ℂ)
local notation "Φ" g => (fun z : ℂ ↦ exp (g z) • ContinuousLinearMap.id ℝ ℂ)
local notation "σ" g:max f:max => (fun z : ℂ ↦ exp (-g z) * f z)

/-- A classical scalar solution `bar∂ f = a f` is exactly a weak linear solution with the
constant structure `i` and multiplication by `-2a` as the zeroth-order coefficient. -/
theorem isWeakLinearCauchyRiemannOn_scalar_iff
    (hf : ContDiffOn ℝ 1 f Ω) (ha : ContinuousOn a Ω) :
    IsWeakLinearCauchyRiemannOn p Ω (fun _ ↦ J) (C a) f ↔
      ∀ z ∈ Ω, conjWirtingerDeriv f z 1 = a z * f z := by
  have hC : ContinuousOn (C a) Ω :=
    (continuousOn_const.mul ha).smul continuousOn_const
  change IsWeakCauchyRiemannOn p Ω (fun _ _ ↦ J) (fun z w ↦ -(C a) z w) f ↔ _
  rw [isWeakCauchyRiemannOn_iff_of_contDiffOn hf continuousOn_const
    ((hC.clm_apply hf.continuousOn).neg)]
  refine forall₂_congr fun z _ ↦ ?_
  simp only [conjWirtingerDeriv_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one, neg_mul, neg_neg]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

private theorem scalar_similarity_apply (g f : ℂ → ℂ) (z : ℂ) :
    (Φ g) z ((σ g f) z) = f z := by
  simp [← mul_assoc, ← exp_add]

/-- The exponential from the scalar integrating potential gives the scalar solution a
factorization in the weak vector form. The exponential has finite `W^{1,p}` norm on the disc,
where its multiplication map is invertible and commutes with the complex structure. -/
theorem exists_scalar_exp_similarity_of_conjWirtingerDeriv_apply_one_eq_mul
    (hk : 1 ≤ k) (ha : ContDiffOn ℝ k a Ω) (hf : DifferentiableOn ℝ f Ω)
    (heq : ∀ z ∈ Ω, conjWirtingerDeriv f z 1 = a z * f z) (hz₀ : z₀ ∈ Ω) :
    ∃ r > 0, ball z₀ r ⊆ Ω ∧ ∃ g : ℂ → ℂ, ContDiff ℝ k g ∧
      eLpNormWkp p (ball z₀ r) 1 (fun z ↦ exp (g z)) ≠ ⊤ ∧
      ContinuousOn (Φ g) (ball z₀ r) ∧ MemWkpLoc p (ball z₀ r) 1 (Φ g) ∧
      (∀ z ∈ ball z₀ r, IsUnit ((Φ g) z) ∧ J ∘L (Φ g) z = (Φ g) z ∘L J) ∧
      DifferentiableOn ℂ (σ g f) (ball z₀ r) ∧
      EqOn f (fun z ↦ (Φ g) z ((σ g f) z)) (ball z₀ r) := by
  obtain ⟨g, hg, hσ⟩ :=
    exists_contDiff_analyticAt_exp_neg_mul_of_conjWirtingerDeriv_apply_one_eq_mul
      hk Ω.isOpen ha hf heq hz₀
  have hnear := (Complex.analyticAt_iff_eventually_differentiableAt.1 hσ).and
    (Ω.isOpen.mem_nhds hz₀)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnear
  have hexp : ContDiff ℝ 1 (fun z ↦ exp (g z)) := (hg.of_le (by exact_mod_cast hk)).cexp
  have hloc : MemWkpLoc p univ 1 (fun z ↦ exp (g z)) :=
    hexp.contDiffOn.memWkpLoc (Ω := ⊤) (by simp)
  have hnorm : eLpNormWkp p (ball z₀ r) 1 (fun z ↦ exp (g z)) ≠ ⊤ :=
    hloc.eLpNormWkp_ne_top_of_closure_subset isCompact_closure_ball (subset_univ _)
  have hΦ : ContDiff ℝ 1 (Φ g) := hexp.smul contDiff_const
  refine ⟨r, hr, fun z hz ↦ (hball hz).2, g, hg, hnorm, hΦ.continuous.continuousOn,
    hΦ.contDiffOn.memWkpLoc (Ω := ⊤) (by simp), fun z _ ↦ ⟨?_, ?_⟩,
    fun z hz ↦ (hball hz).1.differentiableWithinAt, fun z _ ↦ (scalar_similarity_apply g f z).symm⟩
  · exact ContinuousLinearMap.isUnit_smul_id_of_ne_zero (exp_ne_zero _)
  · ext w
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

/-- The analytic order of any vector similarity factor agrees with the order obtained
by normalizing the scalar solution with a continuous integrating potential. -/
theorem analyticOrderAt_eq_exp_neg_mul_of_eventually_eq_clm_apply
    {g τ : ℂ → ℂ} {Ψ : ℂ → ℂ →L[ℝ] ℂ}
    (hg : ContinuousAt g z₀) (hσ : AnalyticAt ℂ (σ g f) z₀)
    (hΨ : ContinuousAt Ψ z₀) (hunit : IsUnit (Ψ z₀)) (hτ : AnalyticAt ℂ τ z₀)
    (heq : ∀ᶠ z in 𝓝 z₀, f z = Ψ z (τ z)) :
    analyticOrderAt τ z₀ = analyticOrderAt (σ g f) z₀ :=
  analyticOrderAt_eq_of_eventually_eq_clm_apply hΨ hunit hτ heq
    (hg.cexp.smul continuousAt_const)
    (ContinuousLinearMap.isUnit_smul_id_of_ne_zero (exp_ne_zero _))
    hσ (.of_forall fun z ↦ (scalar_similarity_apply g f z).symm)

/-- Applying weak vector similarity to a smooth scalar solution gives a factorization with
the same analytic order as its scalar exponential normalization. -/
theorem exists_weak_similarity_of_scalar_with_analyticOrderAt
    (hp : 2 < p) (hp_top : p ≠ ⊤)
    (ha : ContinuousOn a Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (heq : ∀ z ∈ Ω, conjWirtingerDeriv f z 1 = a z * f z) (hz₀ : z₀ ∈ Ω)
    {g : ℂ → ℂ} (hg : ContinuousAt g z₀) (hσ : AnalyticAt ℂ (σ g f) z₀) :
    ∃ r > 0, ball z₀ r ⊆ Ω ∧ ∃ (Ψ : ℂ → ℂ →L[ℝ] ℂ) (τ : ℂ → ℂ),
      ContinuousOn Ψ (ball z₀ r) ∧ MemWkpLoc p (ball z₀ r) 1 Ψ ∧
      (∀ z ∈ ball z₀ r, IsUnit (Ψ z)) ∧
      (∀ z ∈ ball z₀ r, J ∘L Ψ z = Ψ z ∘L J) ∧
      DifferentiableOn ℂ τ (ball z₀ r) ∧ EqOn f (fun z ↦ Ψ z (τ z)) (ball z₀ r) ∧
      analyticOrderAt τ z₀ = analyticOrderAt (σ g f) z₀ := by
  have hJ : J ∘L J = -ContinuousLinearMap.id ℝ ℂ := by
    ext w
    simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, neg_apply, smul_eq_mul]
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  have hC : MemLpLoc p Ω (C a) :=
    ((continuousOn_const.mul ha).smul continuousOn_const).memLpLoc
  have hweak := (isWeakLinearCauchyRiemannOn_scalar_iff (p := p) hf ha).2 heq
  obtain ⟨r, hr, hball, Ψ, τ, hΨc, hΨW, hu, hcomm, hτ, hτeq⟩ :=
    exists_similarity_of_isWeakLinearCauchyRiemannOn hp hp_top
      (memWkpLoc_const J) continuousOn_const (fun _ _ ↦ hJ) hC hweak hz₀
  have hz : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hnbhd := isOpen_ball.mem_nhds hz
  refine ⟨r, hr, hball, Ψ, τ, hΨc, hΨW, hu, hcomm, hτ, hτeq,
    analyticOrderAt_eq_exp_neg_mul_of_eventually_eq_clm_apply hg hσ
      ((hΨc z₀ hz).continuousAt hnbhd) (hu z₀ hz)
      (hτ.analyticOnNhd isOpen_ball z₀ hz) ?_⟩
  exact eventually_of_mem hnbhd fun z hz ↦ hτeq hz

end TauCeti
