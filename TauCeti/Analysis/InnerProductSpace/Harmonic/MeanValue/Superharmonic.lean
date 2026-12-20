/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.MeasureTheory.Integral.Average.Sphere
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.IntegrableOn

/-!
# Sphere means of superharmonic functions

Let `s` be superharmonic on `Ω` (`TauCeti.IsSuperharmonicOn`), possibly with poles of value `⊤`,
and let `closedBall x R ⊆ Ω`. Its means over the spheres about `x`, taken by continuous minorants
(`TauCeti.sphereMean`), are nonincreasing in the radius on `(0, R]`, bounded by `s x`, and tend to
`s x` as the radius tends to `0`. In the sign of subharmonic functions `u = -s`, these are the
nondecreasing sphere means of `u` with limit `u x`.

The comparison uses the Dirichlet problem on the ball. A continuous minorant `φ` of `s` on
`sphere x R` has a harmonic extension `h` to `ball x R`, continuous up to the sphere. The comparison
principle for superharmonic functions puts `h` below `s` in the ball, and the mean-value property of
`h` on the smaller spheres turns this into a comparison of means: the average of `φ` over
`sphere x R` is `h x`, which is also the average of `h` over every `sphere x r` with `r < R`. The
limit at the centre comes from lower semicontinuity of `s`.

## Main declarations

* `TauCeti.IsSuperharmonicOn.sphereMean_le`: the super-mean-value inequality on spheres.
* `TauCeti.IsSuperharmonicOn.antitoneOn_sphereMean`: the sphere means are nonincreasing in the
  radius.
* `TauCeti.IsSuperharmonicOn.tendsto_sphereMean`: the sphere means tend to the value at the
  centre.
* `TauCeti.IsSuperharmonicOn.antitoneOn_ballMean`: the ball means are nonincreasing in the
  radius.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorem 4.18.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {s : E → EReal} {Ω : Set E} {x : E} {R : ℝ}

/-- A continuous minorant `φ` of a superharmonic function `s` on `sphere x R` has a harmonic
extension `h` to `ball x R` that lies below `s` in the ball, with `h x` the average of `φ` over the
sphere. -/
private theorem IsSuperharmonicOn.exists_harmonicOnNhd_le [Nontrivial E]
    (hs : IsSuperharmonicOn s Ω) (hR : 0 < R) (hsub : closedBall x R ⊆ Ω) {φ : C(E, ℝ)}
    (hφ : ∀ y ∈ sphere x R, (φ y : EReal) ≤ s y) :
    ∃ h : E → ℝ, HarmonicOnNhd h (ball x R) ∧ (∀ y ∈ ball x R, (h y : EReal) ≤ s y) ∧
      ⨍ θ, φ (x + R • (θ : E)) ∂μ.toSphere = h x := by
  obtain ⟨h, hh, hhc, hheq⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (c := x)
      φ.continuous.continuousOn
  refine ⟨h, hh, hh.subharmonicOn.le_of_liminf_sub_nonneg hs isOpen_ball
    (ball_subset_closedBall.trans hsub) (fun y hy ↦ ?_) fun hb ↦ (hb isBounded_ball).elim, ?_⟩
  · rw [frontier_ball x hR.ne'] at hy
    have hlsc : LowerSemicontinuousOn (fun z ↦ s z - h z) (closedBall x R) := by
      simp only [sub_eq_add_neg, ← EReal.coe_neg]
      exact (hs.lowerSemicontinuousOn.mono hsub).add'
        (continuous_coe_real_ereal.comp_continuousOn hhc.neg).lowerSemicontinuousOn
        fun _ _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    have h0 : (0 : EReal) ≤ s y - h y :=
      (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).2
        (hheq hy ▸ hφ y hy)
    have hy' : LowerSemicontinuousWithinAt (fun z ↦ s z - h z) (ball x R) y :=
      (hlsc y (sphere_subset_closedBall hy)).mono ball_subset_closedBall
    exact h0.trans hy'.le_liminf
  · have hmem (θ : sphere (0 : E) 1) : x + R • (θ : E) ∈ sphere x R :=
      range_add_smul_coe_sphere x hR ▸ mem_range_self θ
    have hφh : (fun θ : sphere (0 : E) 1 ↦ φ (x + R • (θ : E))) =
        fun θ : sphere (0 : E) 1 ↦ h (x + R • (θ : E)) := funext fun θ ↦ (hheq (hmem θ)).symm
    rw [average_eq, hφh, hh.integral_toSphere_eq_of_continuousOn hhc hR, smul_smul,
      inv_mul_cancel₀ μ.toSphere_real_univ_pos.ne', one_smul]

/-- **The super-mean-value inequality on spheres.** A superharmonic function dominates its mean
over every sphere `sphere x R`, `0 < R`, whose closed ball lies in the domain. -/
theorem IsSuperharmonicOn.sphereMean_le [Nontrivial E] (hs : IsSuperharmonicOn s Ω) (hR : 0 < R)
    (hsub : closedBall x R ⊆ Ω) : sphereMean s x R μ ≤ s x :=
  TauCeti.sphereMean_le fun _ hφ ↦ by
    obtain ⟨h, -, hle, havg⟩ := hs.exists_harmonicOnNhd_le (μ := μ) hR hsub hφ
    exact havg ▸ hle x (mem_ball_self hR)

/-- **Monotonicity of the sphere means.** If a superharmonic function `s` has `closedBall x R` in
its domain, its means over the spheres `sphere x r` are nonincreasing in `r ∈ (0, R]`. -/
theorem IsSuperharmonicOn.antitoneOn_sphereMean (hs : IsSuperharmonicOn s Ω)
    (hsub : closedBall x R ⊆ Ω) : AntitoneOn (fun r ↦ sphereMean s x r μ) (Ioc 0 R) := by
  intro r hr R' hR' hrR'
  rcases hrR'.eq_or_lt with rfl | hrR'
  · exact le_rfl
  refine TauCeti.sphereMean_le fun φ hφ ↦ ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- Both spheres are empty, and every average over the empty unit sphere vanishes.
    have : IsEmpty (sphere (0 : E) 1) :=
      isEmpty_coe_sort.2 (sphere_eq_empty_of_subsingleton one_ne_zero)
    have h0 (ρ : ℝ) : ⨍ θ, φ (x + ρ • (θ : E)) ∂μ.toSphere = 0 := by
      simp [average_eq, integral_of_isEmpty]
    simpa [h0] using φ.average_toSphere_le_sphereMean (μ := μ) (s := s) (x := x) (r := r)
      (by simp [sphere_eq_empty_of_subsingleton hr.1.ne'])
  obtain ⟨h, hh, hle, havg⟩ :=
    hs.exists_harmonicOnNhd_le (μ := μ) hR'.1 ((closedBall_subset_closedBall hR'.2).trans hsub) hφ
  have hball : closedBall x r ⊆ ball x R' := closedBall_subset_ball hrR'
  have hhr := hh.mono hball
  rw [havg, ← hhr.average_toSphere_eq (μ := μ) hr.1.le,
    ← (hhr.continuousOn.mono sphere_subset_closedBall).sphereMean_coe_eq_average hr.1.le]
  exact sphereMean_mono fun y hy ↦ hle y (hball (sphere_subset_closedBall hy))

/-- **Limit of the sphere means.** At a point `x` of the interior of its domain, a superharmonic
function is the limit of its means over the spheres `sphere x r` as `r → 0⁺`, also where it takes
the value `⊤`. -/
theorem IsSuperharmonicOn.tendsto_sphereMean [Nontrivial E] (hs : IsSuperharmonicOn s Ω)
    (hx : Ω ∈ 𝓝 x) : Tendsto (fun r ↦ sphereMean s x r μ) (𝓝[>] 0) (𝓝 (s x)) := by
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  obtain ⟨R, hR, hRsub⟩ := nhds_basis_closedBall.mem_iff.1 hx
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨c, hac, hc⟩ := EReal.exists_between_coe_real ha
    have hev : ∀ᶠ y in 𝓝 x, (c : EReal) < s y := by
      simpa only [nhdsWithin_eq_nhds.2 hx] using
        hs.lowerSemicontinuousOn x (mem_of_mem_nhds hx) c hc
    obtain ⟨ε, hε, hεsub⟩ := nhds_basis_closedBall.mem_iff.1 hev
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    exact hac.trans_le (le_sphereMean_of_forall_le fun y hy ↦
      (hεsub (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall hy))).le)
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact (hs.sphereMean_le hr.1 ((closedBall_subset_closedBall hr.2.le).trans hRsub)).trans_lt ha

/-- **Monotonicity of the ball means.** If a superharmonic function `s` on an open set `Ω` has
`closedBall x R` in its domain, its means over the balls `ball x r` are nonincreasing in
`r ∈ (0, R]`. -/
theorem IsSuperharmonicOn.antitoneOn_ballMean (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω)
    (hsub : closedBall x R ⊆ Ω) : AntitoneOn (fun r ↦ ballMean s x r) (Ioc 0 R) := by
  intro r hr R' hR' hrR'
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space every ball of positive radius is the whole space.
    have hb {ρ : ℝ} (hρ : 0 < ρ) : ballMean s x ρ = ballMean s x 1 := by
      have h₁ : ball x ρ = ball x 1 := by ext y; simp [Subsingleton.elim y x, hρ]
      have h₂ : closedBall x ρ = closedBall x 1 := by ext y; simp [Subsingleton.elim y x, hρ.le]
      simp only [ballMean_def, h₁, h₂]
    exact (hb hR'.1).trans_le (hb hr.1).ge
  have hsubr := (closedBall_subset_closedBall hr.2).trans hsub
  have hsubR' := (closedBall_subset_closedBall hR'.2).trans hsub
  dsimp only
  rw [hs.ballMean_eq_setAverage_toReal hΩ hsubr]
  refine TauCeti.ballMean_le fun φ hφ ↦ EReal.coe_le_coe_iff.2 ?_
  -- Compare the sphere integrals of `φ` at radius `(R' / r) t` with those of `s` at radius `t`.
  have hfin : ∀ᵐ e : E, x + e ∈ Ω → s (x + e) ≠ ⊤ :=
    (quasiMeasurePreserving_add_left volume x).ae
      ((ae_restrict_iff' hΩ.measurableSet).1 (hs.ae_ne_top hΩ))
  refine setAverage_ball_le_setAverage_ball_of_ae_integral_toSphere_le hr.1 hR'.1
    (((hs.locallyIntegrableOn hΩ).integrableOn_compact_subset hsubr
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
    φ.continuous.continuousOn.integrableOn_ball ?_
  filter_upwards [volume.ae_Ioi_ae_toSphere_of_ae hfin] with t ht htI hint
  have hct : t ≤ R' / r * t := le_mul_of_one_le_left htI.1.le ((one_le_div hr.1).2 hrR')
  have hctR : R' / r * t ≤ R' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr.1]
    exact mul_le_mul_of_nonneg_left htI.2.le hR'.1.le
  have hsph {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : sphere (0 : E) 1) : x + ρ • (θ : E) ∈ closedBall x ρ := by
    simp [norm_smul, abs_of_nonneg hρ]
  -- The chain `⨍ φ ≤ sphereMean s (R' / r * t) ≤ sphereMean s t ≤ ⨍ s` on the two spheres.
  have h₁ := φ.average_toSphere_le_sphereMean (μ := volume) fun y hy ↦
    hφ y (closedBall_subset_closedBall hctR (sphere_subset_closedBall hy))
  have h₂ := hs.antitoneOn_sphereMean (μ := volume) hsubR' ⟨htI.1, hct.trans hctR⟩
    ⟨htI.1.trans_le hct, hctR⟩ hct
  have h₃ := sphereMean_le_average_toReal (s := s) (μ := volume) htI.1.le hint <|
    (ht htI.1).mono fun θ hθ ↦ hθ (hsubr (closedBall_subset_closedBall htI.2.le (hsph htI.1.le θ)))
  have h := EReal.coe_le_coe_iff.1 (h₁.trans (h₂.trans h₃))
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (inv_pos.2 (volume : Measure E).toSphere_real_univ_pos)

end TauCeti
