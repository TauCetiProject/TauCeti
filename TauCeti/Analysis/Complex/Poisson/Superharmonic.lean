/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Lebesgue.CompactlySupported

/-!
# The Poisson inequality for superharmonic functions on a disk

Let `s : ℂ → EReal` be superharmonic (`TauCeti.IsSuperharmonicOn`) on a set containing the closed
disk `closedBall c R`. This file shows that `s` dominates in the open disk the planar Poisson
integral (`TauCeti.planarPoissonIntegral`) of every continuous minorant on the circle
`sphere c R`, and that the restriction of `s` to the circle, parametrized by
`θ ↦ circleMap c R θ`, is circle integrable and finite almost everywhere as soon as `s` is finite
at one point of the open disk. In particular `s` dominates in the open disk the Poisson integral
of its own values on the circle.

The argument is the classical one. For continuous boundary data `g ≤ s` on the circle, the Poisson
integral `P[g]` extended by `g` on the circle is harmonic in the disk and continuous on its
closure (`TauCeti.continuousOn_piecewise_planarPoissonIntegral`), so the comparison principle on
a ball (`TauCeti.IsSuperharmonicOn.coe_le_of_harmonicOnNhd`) gives `P[g] ≤ s` in the disk. A real
lower bound `a` of `s` on the compact circle exists by lower semicontinuity, and the positive part
of `s - a` on the circle is the increasing limit of continuous functions; monotone convergence
bounds the lower integral of `K(x, ·) (s - a)⁺` by `2π (s(x) - a)⁺`, where `K = poissonKernel c x`.
Since `K(x, ·)` is bounded below on the circle by a positive constant
(`le_re_herglotzRieszKernel`), this gives integrability of `s` on the circle whenever `s(x)` is
finite, and then the Poisson inequality `P[s] ≤ s` in the disk.

In the subharmonic sign, for an upper semicontinuous subharmonic `u` (`TauCeti.ESubharmonicOn`),
finite somewhere on each connected component, the Poisson integrals of functions `w i` squeezed
between `u` and a constant on the circle and tending to `u` there converge to the Poisson integral
of `u` (`TauCeti.ESubharmonicOn.tendsto_planarPoissonIntegral_of_le`). Mollifications of `u` by
radial kernels are such approximations, and this passes the Poisson integrals of the
mollifications to the limit in the Riesz representation of `u` on a disk, whose Green kernel is
`TauCeti.planarGreenKernelDisk`. The same results for the balls of `ℝⁿ` are in
`TauCeti.Analysis.PDE.PoissonIntegral.Superharmonic` and
`TauCeti.Analysis.PDE.PoissonIntegral.Subharmonic`.

## Main statements

* `TauCeti.IsSuperharmonicOn.planarPoissonIntegral_le_of_continuousOn`: `s` dominates the Poisson
  integral of each continuous minorant on the circle.
* `TauCeti.IsSuperharmonicOn.lintegral_poissonKernel_mul_toENNReal_sub_le`: the Poisson
  inequality in lower-integral form, for a real lower bound of `s` on the circle.
* `TauCeti.IsSuperharmonicOn.ae_ne_top_circleMap` and
  `TauCeti.IsSuperharmonicOn.circleIntegrable_toReal`: if `s` is finite at a point of the open
  disk, it is finite almost everywhere on the circle and circle integrable.
* `TauCeti.IsSuperharmonicOn.planarPoissonIntegral_le`: the Poisson inequality `P[s] ≤ s` in the
  open disk.
* `TauCeti.ESubharmonicOn.tendsto_planarPoissonIntegral_of_le`: Poisson integrals of
  approximations of a subharmonic `u` from above converge to the Poisson integral of `u`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4: the Poisson-integral
  form of the mean-value inequality in Theorem-Definition 4.12, integrability in Theorem 4.17, and
  the Riesz representation in Proposition 4.22.
-/

public section

namespace TauCeti

open Complex InnerProductSpace MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal NNReal

variable {s : ℂ → EReal} {Ω : Set ℂ} {c x : ℂ} {R : ℝ}

/-- **Superharmonic functions dominate Poisson integrals of continuous minorants.** If `s` is
superharmonic on a set containing the closed disk `closedBall c R`, and `g` is continuous on the
circle `sphere c R` with `g ≤ s` there, then the Poisson integral of `g` is at most `s` in the
open disk. -/
theorem IsSuperharmonicOn.planarPoissonIntegral_le_of_continuousOn (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall c R ⊆ Ω) {g : ℂ → ℝ} (hg : ContinuousOn g (sphere c R))
    (hgs : ∀ z ∈ sphere c R, (g z : EReal) ≤ s z) (hx : x ∈ ball c R) :
    (planarPoissonIntegral g c R x : EReal) ≤ s x := by
  classical
  have hR : 0 < R := pos_of_mem_ball hx
  have hRa : |R| = R := abs_of_pos hR
  have hgc : ContinuousOn g (sphere c |R|) := by rwa [hRa]
  -- The Poisson integral extended by `g` on the circle solves the Dirichlet problem.
  have hcont := continuousOn_piecewise_planarPoissonIntegral hgc
  rw [hRa] at hcont
  set h := (ball c R).piecewise (planarPoissonIntegral g c R) g
  have hh : HarmonicOnNhd h (ball c R) := fun y hy ↦ by
    have heq : h =ᶠ[𝓝 y] planarPoissonIntegral g c R := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact piecewise_eq_of_mem _ _ _ hz
    refine (harmonicAt_congr_nhds heq).2 (harmonicOnNhd_planarPoissonIntegral hgc.circleIntegrable'
      y ?_)
    rw [hRa]
    exact disjoint_right.mp sphere_disjoint_ball hy
  rw [← piecewise_eq_of_mem (ball c R) (planarPoissonIntegral g c R) g hx]
  refine hs.coe_le_of_harmonicOnNhd hΩ hh hcont (fun y hy ↦ ?_) x hx
  have hhy : h y = g y := piecewise_eq_of_notMem _ _ _ (disjoint_left.mp sphere_disjoint_ball hy)
  exact hhy ▸ hgs y hy

/-- **The Poisson inequality against a continuous minorant of the excess.** Let `s` be
superharmonic on a set containing the closed disk `closedBall c R`, with a real lower bound `a` on
the circle, and let `g ≥ 0` be continuous on the circle with `g ≤ (s - a)⁺` there. Then the
integral of `K(x, ·) g` over one period is at most `2π (s x - a)⁺`. -/
private theorem IsSuperharmonicOn.lintegral_poissonKernel_mul_le_of_le_toENNReal_sub
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall c R ⊆ Ω) {a : ℝ}
    (ha : ∀ z ∈ sphere c R, (a : EReal) ≤ s z) (hx : x ∈ ball c R) {g : sphere c R → ℝ≥0}
    (hg : Continuous g) (hgs : ∀ z, (g z : ℝ≥0∞) ≤ (s z - a).toENNReal) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (poissonKernel c x (circleMap c R θ)) *
        g ⟨circleMap c R θ, circleMap_mem_sphere c (pos_of_mem_ball hx).le θ⟩ ≤
      ENNReal.ofReal (2 * π) * (s x - a).toENNReal := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hmem := circleMap_mem_sphere c hR.le
  have hKnn (θ : ℝ) : 0 ≤ poissonKernel c x (circleMap c R θ) :=
    poissonKernel_nonneg ((mem_ball_iff_norm.1 hx).le.trans (mem_sphere_iff_norm.1 (hmem θ)).ge)
  -- Extend `g` continuously to the plane, by Tietze's theorem: `a + G` is then a continuous
  -- minorant of `s` on the circle.
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
    ⟨fun z : sphere c R ↦ (g z : ℝ), NNReal.continuous_coe.comp hg⟩
  have hGg (z : ℂ) (hz : z ∈ sphere c R) : G z = g ⟨z, hz⟩ := DFunLike.congr_fun hG ⟨z, hz⟩
  have hGc : Continuous fun θ ↦ poissonKernel c x (circleMap c R θ) * G (circleMap c R θ) :=
    ((continuousOn_poissonKernel (disjoint_right.mp sphere_disjoint_ball hx)).comp_continuous
      (continuous_circleMap c R) hmem).mul (G.continuous.comp (continuous_circleMap c R))
  -- The Poisson integral of the continuous minorant `a + G` lies below `s`.
  have hP := hs.planarPoissonIntegral_le_of_continuousOn hΩ (g := fun z ↦ a + G z)
    (continuous_const.add G.continuous).continuousOn
    (fun z hz ↦ by
      rw [hGg z hz]
      exact EReal.coe_add_le_of_le_toENNReal_sub (ha z hz) (hgs ⟨z, hz⟩)) hx
  have hPa : 2 * π * (planarPoissonIntegral (fun z ↦ a + G z) c R x - a) =
      ∫ θ in Ioc 0 (2 * π), poissonKernel c x (circleMap c R θ) * G (circleMap c R θ) := by
    rw [planarPoissonIntegral_sub_const (g := fun z ↦ a + G z)
      (continuous_const.add G.continuous).continuousOn.circleIntegrable'
      (by rwa [abs_of_pos hR]) a, circleAverage_def,
      intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ two_pi_pos.ne', one_mul]
    simp only [add_sub_cancel_left]
  have hlint : ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (poissonKernel c x (circleMap c R θ)) *
        g ⟨circleMap c R θ, hmem θ⟩ =
      ENNReal.ofReal (2 * π * (planarPoissonIntegral (fun z ↦ a + G z) c R x - a)) := by
    rw [hPa, ofReal_integral_eq_lintegral_ofReal hGc.integrableOn_Ioc
      (.of_forall fun θ ↦ mul_nonneg (hKnn θ) (by rw [hGg _ (hmem θ)]; exact NNReal.coe_nonneg _))]
    refine lintegral_congr fun θ ↦ ?_
    rw [ENNReal.ofReal_mul (hKnn θ), hGg _ (hmem θ), ENNReal.ofReal_coe_nnreal]
  rw [hlint, ENNReal.ofReal_mul two_pi_pos.le]
  gcongr
  rw [← EReal.real_coe_toENNReal, EReal.coe_sub]
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hP le_rfl)

/-- **The Poisson inequality in lower-integral form.** Let `s` be superharmonic on a set
containing the closed disk `closedBall c R`, with a real lower bound `a` on the circle
`sphere c R`. At every point `x` of the open disk, the lower integral over one period of
`θ ↦ K(x, circleMap c R θ) (s (circleMap c R θ) - a)⁺` is at most `2π (s x - a)⁺`, where `K` is
the Poisson kernel `poissonKernel c x`. No integrability of `s` on the circle is assumed, and
`s x` may be `⊤`. -/
theorem IsSuperharmonicOn.lintegral_poissonKernel_mul_toENNReal_sub_le
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall c R ⊆ Ω) {a : ℝ}
    (ha : ∀ z ∈ sphere c R, (a : EReal) ≤ s z) (hx : x ∈ ball c R) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (poissonKernel c x (circleMap c R θ)) *
        (s (circleMap c R θ) - a).toENNReal ≤
      ENNReal.ofReal (2 * π) * (s x - a).toENNReal := by
  have hR : 0 < R := pos_of_mem_ball hx
  -- Transport the integral over one period to the circle `sphere c R`, a compact space, with the
  -- image `μ` of the Lebesgue measure on `(0, 2π]` and the density `K(x, ·)`.
  let φ : ℝ → sphere c R := fun θ ↦ ⟨circleMap c R θ, circleMap_mem_sphere c hR.le θ⟩
  have hφ : Continuous φ := (continuous_circleMap c R).subtype_mk _
  let μ : Measure (sphere c R) := (volume.restrict (Ioc 0 (2 * π))).map φ
  have hK : Measurable fun z : sphere c R ↦ ENNReal.ofReal (poissonKernel c x z) :=
    ENNReal.measurable_ofReal.comp ((continuousOn_poissonKernel
      (disjoint_right.mp sphere_disjoint_ball hx)).comp_continuous continuous_subtypeVal
        Subtype.prop).measurable
  have hlsc := hs.lowerSemicontinuous_toENNReal_sub (sphere_subset_closedBall.trans hΩ) a
  have hwd (f : sphere c R → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, f z ∂(μ.withDensity fun z ↦ ENNReal.ofReal (poissonKernel c x z)) =
        ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (poissonKernel c x (circleMap c R θ)) *
          f (φ θ) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hK hf, lintegral_map (hK.mul hf) hφ.measurable]
    -- `φ θ` coerces to `circleMap c R θ` by definition.
    rfl
  -- Against the density `K(x, ·)`, the lower integral of the lower semicontinuous `(s - a)⁺` is
  -- the supremum over the compactly supported continuous `g ≤ (s - a)⁺`. The left side is the
  -- first of these integrals, since `φ θ` coerces to `circleMap c R θ` by definition.
  refine ((hwd _ hlsc.measurable).symm.trans
    (hlsc.lintegral_eq_iSup_lintegral_compactlySupported _)).trans_le (iSup₂_le fun g hgs ↦ ?_)
  rw [hwd (fun z ↦ (g z : ℝ≥0∞)) (map_continuous g).measurable.coe_nnreal_ennreal]
  exact hs.lintegral_poissonKernel_mul_le_of_le_toENNReal_sub hΩ ha hx (map_continuous g) hgs

/-- If a superharmonic function is finite at a point of the open disk, the positive part of its
excess over a real lower bound on the circle has finite lower integral over one period. -/
private theorem IsSuperharmonicOn.lintegral_toENNReal_sub_ne_top (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall c R ⊆ Ω) {a : ℝ} (ha : ∀ z ∈ sphere c R, (a : EReal) ≤ s z)
    {x₀ : ℂ} (hx₀ : x₀ ∈ ball c R) (hfin : s x₀ ≠ ⊤) :
    ∫⁻ θ in Ioc 0 (2 * π), (s (circleMap c R θ) - a).toENNReal ≠ ⊤ := by
  have hR : 0 < R := pos_of_mem_ball hx₀
  have hx₀R : ‖x₀ - c‖ < R := mem_ball_iff_norm.1 hx₀
  -- The Poisson kernel `K(x₀, ·)` is at least `κ = (R - ‖x₀ - c‖) / (R + ‖x₀ - c‖) > 0` on the
  -- circle.
  set κ := (R - ‖x₀ - c‖) / (R + ‖x₀ - c‖)
  have hκ : 0 < κ := div_pos (by linarith) (by linarith [norm_nonneg (x₀ - c)])
  have hbound : ENNReal.ofReal κ * ∫⁻ θ in Ioc 0 (2 * π), (s (circleMap c R θ) - a).toENNReal ≤
      ENNReal.ofReal (2 * π) * (s x₀ - a).toENNReal := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun θ ↦ ?_).trans
      (hs.lintegral_poissonKernel_mul_toENNReal_sub_le hΩ ha hx₀)
    gcongr
    simpa [poissonKernel_eq_re_herglotzRieszKernel, herglotzRieszKernel_def] using
      le_re_herglotzRieszKernel (circleMap_mem_sphere c hR.le θ) hx₀
  refine fun h ↦ (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (EReal.toENNReal_sub_coe_lt_top hfin a))).ne ?_
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']

/-- On the circle, the excess of a superharmonic function over a real level is measurable along
the parametrization `θ ↦ circleMap c R θ`. -/
private theorem IsSuperharmonicOn.measurable_toENNReal_sub_circleMap (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall c R ⊆ Ω) (hR : 0 ≤ R) (a : ℝ) :
    Measurable fun θ ↦ (s (circleMap c R θ) - a).toENNReal :=
  (hs.lowerSemicontinuous_toENNReal_sub (sphere_subset_closedBall.trans hΩ) a).measurable.comp
    (((continuous_circleMap c R).subtype_mk (circleMap_mem_sphere c hR)).measurable)

/-- **A superharmonic function is finite almost everywhere on the circle.** If `s` is
superharmonic on a set containing the closed disk `closedBall c R` and finite at some point of the
open disk, then `s (circleMap c R θ)` is finite for almost every `θ ∈ (0, 2π]`. -/
theorem IsSuperharmonicOn.ae_ne_top_circleMap (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall c R ⊆ Ω) {x₀ : ℂ} (hx₀ : x₀ ∈ ball c R) (hfin : s x₀ ≠ ⊤) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)), s (circleMap c R θ) ≠ ⊤ := by
  obtain ⟨a, ha⟩ :=
    hs.exists_forall_coe_le (isCompact_sphere c R) (sphere_subset_closedBall.trans hΩ)
  filter_upwards [ae_lt_top (hs.measurable_toENNReal_sub_circleMap hΩ (pos_of_mem_ball hx₀).le a)
    (hs.lintegral_toENNReal_sub_ne_top hΩ ha hx₀ hfin)] with θ hθ htop
  simp [htop] at hθ

/-- **A superharmonic function is circle integrable.** If `s` is superharmonic on a set containing
the closed disk `closedBall c R` and finite at some point of the open disk, then its real part is
circle integrable on `sphere c R`. -/
theorem IsSuperharmonicOn.circleIntegrable_toReal (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall c R ⊆ Ω) {x₀ : ℂ} (hx₀ : x₀ ∈ ball c R) (hfin : s x₀ ≠ ⊤) :
    CircleIntegrable (fun z ↦ (s z).toReal) c R := by
  have hR : 0 ≤ R := (pos_of_mem_ball hx₀).le
  obtain ⟨a, ha⟩ :=
    hs.exists_forall_coe_le (isCompact_sphere c R) (sphere_subset_closedBall.trans hΩ)
  have hmeas := hs.measurable_toENNReal_sub_circleMap hΩ hR a
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  refine ((integrable_const a).add (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable
    (hs.lintegral_toENNReal_sub_ne_top hΩ ha hx₀ hfin))).congr ?_
  filter_upwards [hs.ae_ne_top_circleMap hΩ hx₀ hfin] with θ hθ
  exact (EReal.toReal_eq_add_toReal_toENNReal_sub (ha _ (circleMap_mem_sphere c hR θ)) hθ).symm

/-- **The Poisson inequality.** A function `s` superharmonic on a set containing the closed disk
`closedBall c R` dominates in the open disk the Poisson integral of its values on the circle
`sphere c R`. Where `s` is finite these values are circle integrable
(`TauCeti.IsSuperharmonicOn.circleIntegrable_toReal`); where `s` is `⊤` the inequality is
trivial. -/
theorem IsSuperharmonicOn.planarPoissonIntegral_le (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall c R ⊆ Ω) (hx : x ∈ ball c R) :
    (planarPoissonIntegral (fun z ↦ (s z).toReal) c R x : EReal) ≤ s x := by
  by_cases htop : s x = ⊤
  · simp [htop]
  have hR : 0 < R := pos_of_mem_ball hx
  have hxR : x ∈ ball c |R| := by rwa [abs_of_pos hR]
  have hmem := circleMap_mem_sphere c hR.le
  obtain ⟨a, ha⟩ :=
    hs.exists_forall_coe_le (isCompact_sphere c R) (sphere_subset_closedBall.trans hΩ)
  -- The constant `a` is a continuous minorant on the circle, so `a ≤ s x`.
  have hax : (a : EReal) ≤ s x := by
    simpa [planarPoissonIntegral_const hxR] using
      hs.planarPoissonIntegral_le_of_continuousOn hΩ continuousOn_const ha hx
  have hK : Continuous fun θ ↦ poissonKernel c x (circleMap c R θ) :=
    (continuousOn_poissonKernel (disjoint_right.mp sphere_disjoint_ball hx)).comp_continuous
      (continuous_circleMap c R) hmem
  have hKnn (θ : ℝ) : 0 ≤ poissonKernel c x (circleMap c R θ) :=
    poissonKernel_nonneg ((mem_ball_iff_norm.1 hx).le.trans (mem_sphere_iff_norm.1 (hmem θ)).ge)
  have hmeas : Measurable fun θ ↦ ENNReal.ofReal (poissonKernel c x (circleMap c R θ)) *
      (s (circleMap c R θ) - a).toENNReal :=
    (ENNReal.measurable_ofReal.comp hK.measurable).mul
      (hs.measurable_toENNReal_sub_circleMap hΩ hR.le a)
  have hae := hs.ae_ne_top_circleMap hΩ hx htop
  -- `2π (P[s] - a)` is the integral of `K(x, ·) (s - a)⁺` over one period, which the Poisson
  -- inequality in lower-integral form bounds by `2π (s x - a)⁺`.
  have hP : 2 * π * (planarPoissonIntegral (fun z ↦ (s z).toReal) c R x - a) =
      (∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (poissonKernel c x (circleMap c R θ)) *
        (s (circleMap c R θ) - a).toENNReal).toReal := by
    rw [planarPoissonIntegral_sub_const (hs.circleIntegrable_toReal hΩ hx htop) hxR a,
      circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ two_pi_pos.ne', one_mul, ← integral_toReal hmeas.aemeasurable
        (hae.mono fun θ hθ ↦
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (EReal.toENNReal_sub_coe_lt_top hθ a))]
    refine integral_congr_ae (hae.mono fun θ hθ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hKnn θ),
      EReal.toReal_eq_add_toReal_toENNReal_sub (ha _ (hmem θ)) hθ, add_sub_cancel_left]
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (EReal.toENNReal_sub_coe_lt_top htop a).ne)
    (hs.lintegral_poissonKernel_mul_toENNReal_sub_le hΩ ha hx)
  rw [← hP, ENNReal.toReal_mul, ENNReal.toReal_ofReal two_pi_pos.le] at hle
  have hsx := EReal.toReal_eq_add_toReal_toENNReal_sub hax htop
  rw [← EReal.coe_toReal htop (hs.ne_bot x (hΩ (ball_subset_closedBall hx)))]
  exact EReal.coe_le_coe_iff.2 (by linarith [le_of_mul_le_mul_left hle two_pi_pos])

/-- **Poisson integrals of approximations from above.** Let `u` be subharmonic on an open `U`
containing the closed disk `closedBall c R`, in the sense of functions with values in `[-∞, ∞)`,
and finite somewhere on each connected component of `U`. If functions `w i`, measurable along the
circle, satisfy `u ≤ w i ≤ M` on `sphere c R` and tend to `u` at each point of the circle where `u`
is finite, then `P[w i](x) → P[u](x)` at every point `x` of the open disk. -/
theorem ESubharmonicOn.tendsto_planarPoissonIntegral_of_le {U : Set ℂ} {u : ℂ → EReal}
    (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hUb : closedBall c R ⊆ U)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℂ → ℝ}
    (hwm : ∀ᶠ i in l, AEStronglyMeasurable (fun θ ↦ w i (circleMap c R θ))
      (volume.restrict (Ioc 0 (2 * π))))
    (hle : ∀ᶠ i in l, ∀ z ∈ sphere c R, u z ≤ w i z) {M : ℝ}
    (hM : ∀ᶠ i in l, ∀ z ∈ sphere c R, w i z ≤ M)
    (hlim : ∀ z ∈ sphere c R, u z ≠ ⊥ → Tendsto (fun i ↦ w i z) l (𝓝 (u z).toReal))
    (hx : x ∈ ball c R) :
    Tendsto (fun i ↦ planarPoissonIntegral (w i) c R x) l
      (𝓝 (planarPoissonIntegral (fun z ↦ (u z).toReal) c R x)) := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hs := hu.isSuperharmonicOn_neg hfin
  -- A point of the open disk where `u` is finite: `u ≠ ⊥` almost everywhere on `U`.
  obtain ⟨x₀, hx₀, hx₀u⟩ : ∃ x₀ ∈ ball c R, (-u) x₀ ≠ ⊤ := by
    have : (ae (volume.restrict (ball c R))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume c hR).ne'
    exact (((ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans hUb) (hs.ae_ne_top hU)))).exists
  -- On the circle `u` is circle integrable and finite almost everywhere, which gives the
  -- domination `|w i| ≤ |u| + |M|`.
  have hint : CircleIntegrable (fun z ↦ (u z).toReal) c R := by
    convert (hs.circleIntegrable_toReal hUb hx₀ hx₀u).neg using 1
    ext z
    simp
  have hbot : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)), u (circleMap c R θ) ≠ ⊥ := by
    filter_upwards [hs.ae_ne_top_circleMap hUb hx₀ hx₀u] with θ hθ
    simpa [EReal.neg_eq_top_iff] using hθ
  refine tendsto_planarPoissonIntegral_of_dominated (bound := fun z ↦ |(u z).toReal| + |M|) hwm
    ?_ ((circleIntegrable_def _ _ _).2 (((circleIntegrable_def _ _ _).1 hint).abs.add
      intervalIntegrable_const)) ?_ (by rwa [abs_of_pos hR])
  · filter_upwards [hle, hM] with i hi hiM
    filter_upwards [hbot] with θ hθ
    have hz := circleMap_mem_sphere c hR.le θ
    have hlo := hi _ hz
    rw [← EReal.coe_toReal (hu.ne_top _ (hUb (sphere_subset_closedBall hz))) hθ,
      EReal.coe_le_coe_iff] at hlo
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (u (circleMap c R θ)).toReal,
      abs_nonneg (u (circleMap c R θ)).toReal, le_abs_self M, abs_nonneg M, hiM _ hz]
  · filter_upwards [hbot] with θ hθ
    exact hlim _ (circleMap_mem_sphere c hR.le θ) hθ

end TauCeti
