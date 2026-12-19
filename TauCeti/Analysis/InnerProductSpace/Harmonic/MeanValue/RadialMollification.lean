/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.Calculus.BumpFunction.Radial
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial mollifications of subharmonic functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and
let `ρ` be a **radial mollifier**: a nonnegative kernel of integral `1`, supported in `ball 0 R`,
whose value `ρ y` depends only on `‖y‖`. In polar coordinates the mollification
`(ρ ⋆ f) x = ∫ ρ y f (x - y) dy` is an average over `r` of the means of `f` over the spheres
`sphere x r`, `0 < r < R`, weighted by the radial profile of `ρ`. So if every such sphere mean is
at least `a`, then `a ≤ (ρ ⋆ f) x` (`TauCeti.le_convolution_lsmul_of_mul_le_integral_toSphere`).

On an inner product space, for an upper semicontinuous subharmonic function `u : E → EReal`
(`TauCeti.ESubharmonicOn`, with values in `[-∞, ∞)` and the sub-mean-value inequality on
spheres), the mollifications of its real part `v = fun y ↦ (u y).toReal` by radial mollifiers lie
above it,

`u x ≤ (ρ ⋆ v) x` whenever `ball x R ⊆ U`

(`TauCeti.ESubharmonicOn.le_convolution_lsmul_toReal`). The real part replaces `-∞` by `0`,
which only increases it. When moreover `u ≠ -∞` almost everywhere on `U`, upper semicontinuity
bounds the mollifications from above near `x`, and as the supports of the mollifiers shrink to
`0`, the mollifications converge to `u x` in `EReal`, also at points where `u x = -∞`
(`TauCeti.ESubharmonicOn.tendsto_convolution_lsmul_toReal`). With the smooth radial kernels of
`TauCeti.exists_contDiff_radial_mollifier` this gives the regularisation of `u`: mollifications
`ρ n ⋆ v` by smooth kernels, lying above `u` and converging to it at every point of `U`
(`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`).

The hypotheses on `u` beyond subharmonicity, local integrability of `v` (which makes the
convolutions exist) and `u ≠ -∞` almost everywhere, hold for every subharmonic function on a
connected open set that is not identically `-∞` (Demailly, Theorem 4.17). The second cannot be
dropped from the convergence: the constant `-∞` is subharmonic, its real part is `0`, and so are
all its mollifications.

These facts let identities proved for the mollifications `ρ n ⋆ v`, which are smooth where they
only see `v` inside `U`, pass to the limit; for instance Green's representation formula on a ball,
whose limit is the Riesz representation of `u`.

## Main declarations

* `TauCeti.le_convolution_lsmul_of_mul_le_integral_toSphere`: a lower bound for the means of `f`
  over the spheres about `x` of radius less than `R` bounds the mollification `(ρ ⋆ f) x` by a
  radial mollifier supported in `ball 0 R`.
* `TauCeti.ESubharmonicOn.le_convolution_lsmul_toReal`: radial mollifications of the real part
  of a subharmonic function lie above it.
* `TauCeti.ESubharmonicOn.tendsto_convolution_lsmul_toReal`: they converge to it pointwise as
  the supports of the mollifiers shrink to `0`.
* `TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`: the
  regularisation by a sequence of smooth radial mollifiers.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorems 4.17
  and 4.18.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ f : E → ℝ} {x : E}
  {R a : ℝ}

/-- **Sphere means bound radial mollifications.** Let `ρ` be a nonnegative radial kernel of
integral `1` supported in `ball 0 R`. If `|S| a ≤ ∫_S f (x + r θ) dσ(θ)` for every radius
`0 < r < R` at which `θ ↦ f (x + r θ)` is integrable over the unit sphere `S` (with its surface
measure `μ.toSphere`), and `(ρ ⋆ f) x` exists, then `a ≤ (ρ ⋆ f) x`. -/
theorem le_convolution_lsmul_of_mul_le_integral_toSphere [Nontrivial E]
    (hρr : ∀ y z, ‖y‖ = ‖z‖ → ρ y = ρ z) (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hf : ConvolutionExistsAt ρ f x (lsmul ℝ ℝ) μ)
    (ha : ∀ r ∈ Ioo 0 R, Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))) μ.toSphere →
      μ.toSphere.real univ * a ≤ ∫ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂μ.toSphere) :
    a ≤ (ρ ⋆[lsmul ℝ ℝ, μ] f) x := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  have hρneg (y : E) : ρ (-y) = ρ y := hρr _ _ (norm_neg y)
  -- Reflecting the variable of integration, `(ρ ⋆ f) x = ∫ ρ y f (x + y) dy`.
  have hint : Integrable (fun y ↦ ρ y * f (x + y)) μ := by
    simpa [hρneg, sub_eq_add_neg] using hf.integrable.comp_neg
  have hconv : (ρ ⋆[lsmul ℝ ℝ, μ] f) x = ∫ y, ρ y * f (x + y) ∂μ := by
    rw [convolution_def, ← integral_neg_eq_self]
    simp [hρneg, sub_eq_add_neg]
  obtain ⟨hP, hE⟩ := integrable_and_integral_eq_integral_prod_toSphere _ hint
  obtain ⟨hPa, hEa⟩ := integrable_and_integral_eq_integral_prod_toSphere _
    ((integrable_of_integral_eq_one hρ1).mul_const a)
  -- In polar coordinates, compare the integrals over each sphere `sphere 0 r`.
  calc a = ∫ y, ρ y * a ∂μ := by rw [integral_mul_const, hρ1, one_mul]
    _ ≤ ∫ y, ρ y * f (x + y) ∂μ := by
      rw [hEa, hE, integral_prod_symm _ hPa, integral_prod_symm _ hP]
      refine integral_mono_ae hPa.integral_prod_right hP.integral_prod_right ?_
      filter_upwards [hP.prod_left_ae] with r hr
      -- On the sphere of radius `r` the kernel is the constant `ρ (r • e)`.
      have hρr' (θ : sphere (0 : E) 1) : ρ ((r : ℝ) • (θ : E)) = ρ ((r : ℝ) • e) :=
        hρr _ _ (by simp [norm_smul, he, abs_of_pos r.property])
      simp only [hρr'] at hr ⊢
      rw [integral_const, integral_const_mul, smul_eq_mul]
      by_cases hc : ρ ((r : ℝ) • e) = 0
      · simp [hc]
      have hrR : (r : ℝ) < R := by
        simpa [norm_smul, he, abs_of_pos r.property] using hρs (Function.mem_support.2 hc)
      have hfr := ha r ⟨r.property, hrR⟩ ((integrable_const_mul_iff (IsUnit.mk0 _ hc) _).1 hr)
      calc μ.toSphere.real univ * (ρ ((r : ℝ) • e) * a)
          = ρ ((r : ℝ) • e) * (μ.toSphere.real univ * a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfr (hρ0 _)
    _ = (ρ ⋆[lsmul ℝ ℝ, μ] f) x := hconv.symm

end Radial

section Subharmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E} {ρ : E → ℝ} {x : E} {R : ℝ}

/-- **Radial mollifications lie above a subharmonic function.** Let `u` be subharmonic on `U` in
the sense of functions with values in `[-∞, ∞)`, and let `ρ` be a nonnegative radial kernel of
integral `1` supported in `ball 0 R`, with `ball x R ⊆ U`. If the mollification at `x` of the real
part `v = fun y ↦ (u y).toReal` of `u` exists, then `u x ≤ (ρ ⋆ v) x`. -/
theorem ESubharmonicOn.le_convolution_lsmul_toReal (hu : ESubharmonicOn u U)
    (hρr : ∀ y z, ‖y‖ = ‖z‖ → ρ y = ρ z) (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hxR : ball x R ⊆ U)
    (hρu : ConvolutionExistsAt ρ (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ)) :
    u x ≤ ((ρ ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal) := by
  -- The kernel is not zero, so `R > 0` and `x ∈ U`.
  have hR : 0 < R := by
    obtain ⟨y, hy⟩ : (Function.support ρ).Nonempty :=
      Function.support_nonempty_iff.2 fun h ↦ by simp [h] at hρ1
    exact pos_of_mem_ball (hρs hy)
  have hxU : x ∈ U := hxR (mem_ball_self hR)
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space `(ρ ⋆ v) x = v x`.
    have hconv : (ρ ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x = (u x).toReal := by
      rw [convolution_def]
      simp only [lsmul_apply, smul_eq_mul, Subsingleton.elim (x - _) x]
      rw [integral_mul_const, hρ1, one_mul]
    rw [hconv]
    exact EReal.le_coe_toReal (hu.ne_top x hxU)
  by_cases hbot : u x = ⊥
  · simp [hbot]
  rw [← EReal.coe_toReal (hu.ne_top x hxU) hbot, EReal.coe_le_coe_iff]
  refine le_convolution_lsmul_of_mul_le_integral_toSphere hρr hρs hρ0 hρ1 hρu
    fun r hr hint ↦ ?_
  have hrU : closedBall x r ⊆ U := (closedBall_subset_ball hr.2).trans hxR
  have hmem (θ : sphere (0 : E) 1) : x + r • (θ : E) ∈ U :=
    hrU (by simp [norm_smul, abs_of_pos hr.1])
  -- The sub-mean-value inequality for `u`, and `u ≤ v` on the sphere.
  have h := (hu.mul_le_erealIntegral_toSphere x r hr.1 hrU).trans
    (erealIntegral_mono fun θ ↦ EReal.le_coe_toReal (hu.ne_top _ (hmem θ)))
  rw [erealIntegral_coe hint] at h
  rw [← EReal.coe_le_coe_iff, EReal.coe_mul, EReal.coe_toReal (hu.ne_top x hxU) hbot]
  exact h

variable {ι : Type*} {l : Filter ι} {ρ : ι → E → ℝ}

/-- **Radial mollifications converge to a subharmonic function.** Let `u` be subharmonic on an
open set `U` in the sense of functions with values in `[-∞, ∞)`, with `u ≠ -∞` almost everywhere
on `U`, and let `x ∈ U`. Let `ρ i` be nonnegative radial kernels of integral `1` whose supports
shrink to `0`, such that the mollifications `(ρ i ⋆ v) x` of the real part
`v = fun y ↦ (u y).toReal` exist. Then `(ρ i ⋆ v) x` tends to `u x` in `EReal`, from above. -/
theorem ESubharmonicOn.tendsto_convolution_lsmul_toReal (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hx : x ∈ U) (hbot : ∀ᵐ y, y ∈ U → u y ≠ ⊥)
    (hρr : ∀ᶠ i in l, ∀ y z, ‖y‖ = ‖z‖ → ρ i y = ρ i z) (hρ0 : ∀ᶠ i in l, ∀ y, 0 ≤ ρ i y)
    (hρ1 : ∀ᶠ i in l, ∫ y, ρ i y = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets)
    (hρu : ∀ᶠ i in l, ConvolutionExistsAt (ρ i) (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ)) :
    Tendsto (fun i ↦ ((ρ i ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) l (𝓝 (u x)) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hle : ∀ᶠ i in l, u x ≤ ((ρ i ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal) := by
    filter_upwards [hρr, hρ0, hρ1, hρu, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)]
      with i hr h0 h1 hi hs
    exact hu.le_convolution_lsmul_toReal hr hs h0 h1 hδU hi
  refine tendsto_order.2 ⟨fun c hc ↦ hle.mono fun i hi ↦ hc.trans_le hi, fun c hc ↦ ?_⟩
  -- Upper semicontinuity bounds `v` almost everywhere near `x` by a real number below `c`.
  obtain ⟨c', hxc', hc'c⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have husc : ∀ᶠ y in 𝓝 x, u y < c' := by
    simpa only [hU.nhdsWithin_eq hx] using hu.upperSemicontinuousOn x hx c' hxc'
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem husc (hU.mem_nhds hx))
  have hae : ∀ᵐ y, y ∈ ball x r → (u y).toReal ≤ c' := by
    filter_upwards [hbot] with y hy hyr
    obtain ⟨hlt, hyU⟩ := hrs hyr
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hu.ne_top y hyU) (hy hyU)]
    exact hlt.le
  filter_upwards [hρ0, hρ1, hρu, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hr)]
    with i h0 h1 hi hs
  exact (EReal.coe_le_coe_iff.2 (convolution_lsmul_le_of_ae_le hs h0 h1 hi hae)).trans_lt hc'c

/-- **Regularisation of a subharmonic function by smooth radial mollifiers.** Let `u` be
subharmonic on an open set `U` in the sense of functions with values in `[-∞, ∞)`, with
`u ≠ -∞` almost everywhere on `U` and real part `v = fun y ↦ (u y).toReal` locally integrable on
`U`. There are smooth nonnegative radial kernels `ρ n` of integral `1` supported in
`ball 0 (1 / (n + 1))` such that `u x ≤ (ρ n ⋆ v) x` whenever `closedBall x (1 / (n + 1)) ⊆ U`,
and `(ρ n ⋆ v) x` tends to `u x` in `EReal` at every `x ∈ U`. -/
theorem ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal
    (hu : ESubharmonicOn u U) (hU : IsOpen U) (hbot : ∀ᵐ y, y ∈ U → u y ≠ ⊥)
    (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) U) :
    ∃ ρ : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n) ∧ (∀ y z, ‖y‖ = ‖z‖ → ρ n y = ρ n z) ∧
        (∀ y, 0 ≤ ρ n y) ∧ ∫ y, ρ n y = 1 ∧ Function.support (ρ n) = ball 0 (1 / (n + 1))) ∧
      (∀ (n : ℕ) x, closedBall x (1 / (n + 1)) ⊆ U →
        u x ≤ ((ρ n ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) ∧
      ∀ x ∈ U, Tendsto (fun n ↦ ((ρ n ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) atTop
        (𝓝 (u x)) := by
  choose ρ hρ using fun n : ℕ ↦
    exists_contDiff_radial_mollifier (volume : Measure E) (R := 1 / (n + 1)) Nat.one_div_pos_of_nat
  -- The kernel `ρ n` is continuous with compact support, and `v` is integrable on every closed
  -- ball in `U`, so the mollification exists at the centre of such a ball of radius `1 / (n + 1)`.
  have hex (n : ℕ) (x : E) (hx : closedBall x (1 / (n + 1)) ⊆ U) :
      ConvolutionExistsAt (ρ n) (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ) := by
    rw [← convolutionExistsAt_flip]
    refine BddAbove.convolutionExistsAt _ (s := closedBall x (1 / (n + 1))) ?_
      measurableSet_closedBall ?_
      (hloc.integrableOn_compact_subset hx (isCompact_closedBall _ _))
      (hρ n).1.continuous.aestronglyMeasurable
    · have hc : HasCompactSupport (ρ n) := by
        rw [HasCompactSupport, tsupport, (hρ n).2.2.2.2, closure_ball _ Nat.one_div_pos_of_nat.ne']
        exact isCompact_closedBall _ _
      exact ((hρ n).1.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm).mono
        (image_subset_range _ _)
    · intro t ht
      have ht' : ρ n (x - t) ≠ 0 := fun h ↦ ht (by simp [h])
      have := (hρ n).2.2.2.2 ▸ Function.mem_support.2 ht'
      rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at this
      exact ball_subset_closedBall this
  refine ⟨ρ, hρ, fun n x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨-, h2, h3, h4, h5⟩ := hρ n
    exact hu.le_convolution_lsmul_toReal h2 h5.subset h3 h4
      (ball_subset_closedBall.trans hx) (hex n x hx)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  refine hu.tendsto_convolution_lsmul_toReal hU hx hbot (.of_forall fun n ↦ (hρ n).2.1)
    (.of_forall fun n ↦ (hρ n).2.2.1) (.of_forall fun n ↦ (hρ n).2.2.2.1) ?_ ?_
  · refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    rw [(hρ n).2.2.2.2]
    exact (ball_subset_ball hn.le).trans hεt
  · filter_upwards [hsmall] with n hn
    exact hex n x ((closedBall_subset_ball hn).trans hδU)

end Subharmonic

end TauCeti
