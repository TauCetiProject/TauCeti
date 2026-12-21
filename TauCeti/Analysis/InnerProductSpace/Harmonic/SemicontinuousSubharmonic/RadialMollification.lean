/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Radial
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Radial
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Radial mollifications of subharmonic functions

A **radial mollifier** is a nonnegative kernel `ρ` of integral `1`, supported in `ball 0 R`,
whose value `ρ y` depends only on `‖y‖`. A lower bound for the means of `f` over the spheres
about `x` of radius less than `R` bounds the mollification `(ρ ⋆ f) x`
(`Function.IsRadial.le_convolution_lsmul_of_mul_le_integral_toSphere`).

On an inner product space, for an upper semicontinuous subharmonic function `u : E → EReal`
(`TauCeti.ESubharmonicOn`, with values in `[-∞, ∞)` and the sub-mean-value inequality on
spheres), the mollifications of its real part `v = fun y ↦ (u y).toReal` by radial mollifiers lie
above it,

`u x ≤ (ρ ⋆ v) x` whenever `ball x R ⊆ U`

(`TauCeti.ESubharmonicOn.le_convolution_lsmul_toReal`). The real part replaces `-∞` by `0`,
which only increases it. When moreover `u ≠ -∞` almost everywhere on `U`, upper semicontinuity
bounds the mollifications from above near `x`, and as the supports of the mollifiers shrink to
`0`, the mollifications converge to `u x` from above in `EReal`, also at points where `u x = -∞`
(`TauCeti.ESubharmonicOn.tendsto_convolution_lsmul_toReal`). With the smooth radial kernels of
`MeasureTheory.Measure.exists_contDiff_radial_mollifier` this gives the regularisation of `u`:
mollifications `ρ n ⋆ v` by smooth kernels, lying above `u` and converging to it at every point
of `U` (`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`).

The real part `v` is locally integrable on `U`
(`TauCeti.ESubharmonicOn.locallyIntegrableOn`), which makes the convolutions exist. The
remaining hypothesis, `u ≠ -∞` almost everywhere, holds for every subharmonic function on a
connected open set that is not identically `-∞` (Demailly, Theorem 4.17;
`TauCeti.ESubharmonicOn.ae_ne_bot`). It cannot be dropped from the convergence: the constant `-∞`
is subharmonic, its real part is `0`, and so are all its mollifications.

These facts let identities proved for the mollifications `ρ n ⋆ v`, which are smooth where they
only see `v` inside `U`, pass to the limit; for instance Green's representation formula on a ball,
whose limit is the Riesz representation of `u`.

Near a closed ball `closedBall c R ⊆ U`, the mollifications are eventually `C²`, and upper
semicontinuity bounds them above uniformly in `n`
(`TauCeti.ESubharmonicOn.exists_eventually_contDiffAt_convolution_and_le`). When `u` is finite
somewhere on each connected component of `U`, `-u` is superharmonic, so `v` is locally integrable
and `u ≠ -∞` almost everywhere, and everything Green's representation needs on the ball is
available (`TauCeti.ESubharmonicOn.exists_mollification`).

For a single radial kernel `ρ`, consider the mollifications `(ρ_ε ⋆ v) x` by its dilations
`ρ_ε = fun y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)`. In polar coordinates `(ρ_ε ⋆ v) x` averages the means of `u` over
the spheres `sphere x (ε r)` against the radial profile of `ρ`
(`Function.IsRadial.integral_mul_le_integral_mul_of_integral_toSphere_le`), and these sphere
means do not decrease with the radius
(`TauCeti.ESubharmonicOn.erealIntegral_toSphere_le_erealIntegral_toSphere`). So `(ρ_ε ⋆ v) x` is
monotone in `ε` (`TauCeti.ESubharmonicOn.monotoneOn_convolution_dilation`). This needs no
finiteness assumption: if `u` is finite somewhere on the connected component of `x`, the sphere
means are finite, and otherwise `u = -∞` near `x` and both mollifications vanish. If `ρ` has
integral `1` and `u ≠ -∞` almost everywhere on `U`, then `(ρ_ε ⋆ v) x` tends to
`u x` as `ε → 0⁺` (`TauCeti.ESubharmonicOn.tendsto_convolution_dilation`), so the mollifications
decrease to `u` as `ε` decreases to `0`.

## Main declarations

* `TauCeti.ESubharmonicOn.le_convolution_lsmul_toReal`: radial mollifications of the real part
  of a subharmonic function lie above it.
* `TauCeti.ESubharmonicOn.tendsto_convolution_lsmul_toReal`: they converge to it pointwise as
  the supports of the mollifiers shrink to `0`.
* `TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal`: the
  regularisation by a sequence of smooth radial mollifiers.
* `TauCeti.ESubharmonicOn.exists_eventually_contDiffAt_convolution_and_le`: near a closed ball in
  `U`, these mollifications are eventually `C²`, lie above `u` and are uniformly bounded above.
* `TauCeti.ESubharmonicOn.exists_mollification`: the regularisation near a closed ball, for `u`
  finite somewhere on each connected component of `U`.
* `TauCeti.ESubharmonicOn.convolution_dilation_le_convolution_dilation` and
  `TauCeti.ESubharmonicOn.monotoneOn_convolution_dilation`: the mollifications by the dilations
  `ρ_ε` of a radial kernel are monotone in `ε`.
* `TauCeti.ESubharmonicOn.tendsto_convolution_dilation`: for a kernel of integral `1` and
  `u ≠ -∞` almost everywhere on `U`, they converge to `u` as `ε → 0⁺`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorems 4.17
  and 4.18; the decreasing regularisation `u ∗ ρ_ε ↓ u` is part of Theorem 4.18.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff

section Subharmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E} {ρ : E → ℝ} {x : E} {R : ℝ}

/-- **Radial mollifications lie above a subharmonic function.** Let `u` be subharmonic on `U` in
the sense of functions with values in `[-∞, ∞)`, and let `ρ` be a nonnegative radial kernel of
integral `1` supported in `ball 0 R`, with `ball x R ⊆ U`. If the mollification at `x` of the real
part `v = fun y ↦ (u y).toReal` of `u` exists, then `u x ≤ (ρ ⋆ v) x`. -/
theorem ESubharmonicOn.le_convolution_lsmul_toReal (hu : ESubharmonicOn u U)
    (hρr : ρ.IsRadial) (hρs : Function.support ρ ⊆ ball 0 R)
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
  refine hρr.le_convolution_lsmul_of_mul_le_integral_toSphere hρs hρ0 hρ1 hρu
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
    (hρr : ∀ᶠ i in l, (ρ i).IsRadial) (hρ0 : ∀ᶠ i in l, ∀ y, 0 ≤ ρ i y)
    (hρ1 : ∀ᶠ i in l, ∫ y, ρ i y = 1)
    (hρs : Tendsto (fun i ↦ Function.support (ρ i)) l (𝓝 0).smallSets)
    (hρu : ∀ᶠ i in l, ConvolutionExistsAt (ρ i) (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ)) :
    Tendsto (fun i ↦ ((ρ i ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) l (𝓝[≥] (u x)) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hle : ∀ᶠ i in l, u x ≤ ((ρ i ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal) := by
    filter_upwards [hρr, hρ0, hρ1, hρu, tendsto_smallSets_iff.1 hρs _ (ball_mem_nhds 0 hδ)]
      with i hr h0 h1 hi hs
    exact hu.le_convolution_lsmul_toReal hr hs h0 h1 hδU hi
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun c hc ↦ hle.mono fun i hi ↦ hc.trans_le hi,
    fun c hc ↦ ?_⟩, hle⟩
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
`u ≠ -∞` almost everywhere on `U`, and let `v = fun y ↦ (u y).toReal` be its real part, which is
locally integrable on `U` (`TauCeti.ESubharmonicOn.locallyIntegrableOn`). There are smooth
nonnegative radial kernels `ρ n` of integral `1` supported in `ball 0 (1 / (n + 1))` such that
`u x ≤ (ρ n ⋆ v) x` whenever `closedBall x (1 / (n + 1)) ⊆ U`, and `(ρ n ⋆ v) x` tends to `u x`
from above in `EReal` at every `x ∈ U`. -/
theorem ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal
    (hu : ESubharmonicOn u U) (hU : IsOpen U) (hbot : ∀ᵐ y, y ∈ U → u y ≠ ⊥) :
    ∃ ρ : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n) ∧ (ρ n).IsRadial ∧
        (∀ y, 0 ≤ ρ n y) ∧ ∫ y, ρ n y = 1 ∧ Function.support (ρ n) = ball 0 (1 / (n + 1))) ∧
      (∀ (n : ℕ) x, closedBall x (1 / (n + 1)) ⊆ U →
        u x ≤ ((ρ n ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) ∧
      ∀ x ∈ U, Tendsto (fun n ↦ ((ρ n ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) atTop
        (𝓝[≥] (u x)) := by
  have hloc := hu.locallyIntegrableOn hU
  choose ρ hρc hρr hρ0 hρ1 hρs hρk using fun n : ℕ ↦
    (volume : Measure E).exists_contDiff_radial_mollifier (R := 1 / (n + 1)) Nat.one_div_pos_of_nat
  -- The kernel `ρ n` is continuous with compact support, and `v` is integrable on every closed
  -- ball in `U`, so the mollification exists at the centre of such a ball of radius `1 / (n + 1)`.
  have hex (n : ℕ) (x : E) (hx : closedBall x (1 / (n + 1)) ⊆ U) :
      ConvolutionExistsAt (ρ n) (fun y ↦ (u y).toReal) x (lsmul ℝ ℝ) := by
    rw [← convolutionExistsAt_flip]
    refine BddAbove.convolutionExistsAt _ (s := closedBall x (1 / (n + 1))) ?_
      measurableSet_closedBall ?_
      (hloc.integrableOn_compact_subset hx (isCompact_closedBall _ _))
      (hρc n).continuous.aestronglyMeasurable
    · exact ((hρc n).continuous.norm.bddAbove_range_of_hasCompactSupport (hρk n).norm).mono
        (image_subset_range _ _)
    · intro t ht
      have ht' : ρ n (x - t) ≠ 0 := fun h ↦ ht (by simp [h])
      have := hρs n ▸ Function.mem_support.2 ht'
      rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at this
      exact ball_subset_closedBall this
  refine ⟨ρ, fun n ↦ ⟨hρc n, hρr n, hρ0 n, hρ1 n, hρs n⟩, fun n x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact hu.le_convolution_lsmul_toReal (hρr n) (hρs n).subset (hρ0 n) (hρ1 n)
      (ball_subset_closedBall.trans hx) (hex n x hx)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  refine hu.tendsto_convolution_lsmul_toReal hU hx hbot (.of_forall hρr) (.of_forall hρ0)
    (.of_forall hρ1) ?_ ?_
  · refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    rw [hρs n]
    exact (ball_subset_ball hn.le).trans hεt
  · filter_upwards [hsmall] with n hn
    exact hex n x ((closedBall_subset_ball hn).trans hδU)

end Subharmonic

section Regularisation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : TopologicalSpace.Opens E} {u : E → EReal}

/-- **Mollifications near a closed ball.** The mollifications `ρ k ⋆ u` of a subharmonic function
`u` by the radial kernels of
`TauCeti.ESubharmonicOn.exists_contDiff_radial_tendsto_convolution_lsmul_toReal` are eventually
`C²` near a closed ball `closedBall c R ⊆ Ω`, lie above `u` there and are bounded above uniformly
in `k`. -/
theorem ESubharmonicOn.exists_eventually_contDiffAt_convolution_and_le
    (hu : ESubharmonicOn u Ω) (hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω) {c : E}
    {R : ℝ} (hR : 0 ≤ R) (hΩ : closedBall c R ⊆ Ω) {ρ : ℕ → E → ℝ}
    (hρd : ∀ k, ContDiff ℝ ∞ (ρ k)) (hρ0 : ∀ k y, 0 ≤ ρ k y) (hρ1 : ∀ k, ∫ y, ρ k y = 1)
    (hρs : ∀ k : ℕ, Function.support (ρ k) ⊆ ball 0 (1 / (k + 1)))
    (hρle : ∀ (k : ℕ) x, closedBall x (1 / (k + 1)) ⊆ Ω →
      u x ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) x : EReal)) :
    ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y ∈ closedBall c R,
      ContDiffAt ℝ 2 (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ∧
        u y ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal) ∧
          (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ≤ M := by
  obtain ⟨δ, hδ, hδΩ⟩ := exists_pos_closedBall_add_subset Ω.isOpen hR hΩ
  -- `u` is bounded above on the compact neighbourhood `closedBall c (δ + R)` of the closed ball.
  obtain ⟨b, hb⟩ := (hu.upperSemicontinuousOn.mono hδΩ).exists_forall_le_coe
    (isCompact_closedBall c (δ + R)) fun y hy ↦ hu.ne_top y (hδΩ hy)
  refine ⟨max b 0, ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with k hk
  intro y hy
  have hyδ : closedBall y (1 / ((k : ℝ) + 1)) ⊆ closedBall c (δ + R) :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy])
  refine ⟨((hρd k).of_le (by simp)).contDiffAt_convolution_left_of_locallyIntegrableOn (n := 2)
    ((hρs k).trans ball_subset_closedBall) Ω.isOpen hloc (hyδ.trans hδΩ),
    hρle k y (hyδ.trans hδΩ), ?_⟩
  -- Where the mollification exists it averages values of `(u ·).toReal ≤ max b 0`; elsewhere it
  -- is `0`.
  by_cases hex : ConvolutionExistsAt (ρ k) (fun y ↦ (u y).toReal) y (lsmul ℝ ℝ)
  · refine convolution_lsmul_le_of_forall_le (hρs k) (hρ0 k) (hρ1 k) hex fun z hz ↦ ?_
    have hzK := hyδ (ball_subset_closedBall hz)
    by_cases hz' : u z = ⊥
    · simp [hz']
    have := hb z hzK
    rw [← EReal.coe_toReal (hu.ne_top z (hδΩ hzK)) hz', EReal.coe_le_coe_iff] at this
    exact this.trans (le_max_left _ _)
  · rw [convolution_def, integral_undef hex]
    exact le_max_right _ _

/-- **Regularisation of a subharmonic function near a closed ball.** Let `u` be subharmonic on an
open `Ω` containing `closedBall c R`, finite somewhere on each connected component of `Ω`. Then the
real part of `u` is locally integrable on `Ω` and `u ≠ ⊥` almost everywhere there, and there are
smooth nonnegative kernels `ρ k` of integral `1` with supports shrinking to `0` whose
mollifications of the real part of `u` converge to `u` at every point of `Ω`, in `EReal`, and are
eventually `C²` near the closed ball, above `u` and bounded above there. -/
theorem ESubharmonicOn.exists_mollification (hu : ESubharmonicOn u Ω)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥) {c : E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : closedBall c R ⊆ Ω) :
    LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω ∧ (∀ᵐ y, y ∈ (Ω : Set E) → u y ≠ ⊥) ∧
      ∃ ρ : ℕ → E → ℝ, (∀ k, ContDiff ℝ ∞ (ρ k)) ∧ (∀ k y, 0 ≤ ρ k y) ∧
        (∀ k, ∫ y, ρ k y = 1) ∧ Tendsto (fun k ↦ Function.support (ρ k)) atTop (𝓝 0).smallSets ∧
        (∀ y ∈ Ω, Tendsto (fun k ↦ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal)) atTop
          (𝓝 (u y))) ∧
        ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y ∈ closedBall c R,
          ContDiffAt ℝ 2 (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ∧
            u y ≤ ((ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y : EReal) ∧
              (ρ k ⋆[lsmul ℝ ℝ] fun y ↦ (u y).toReal) y ≤ M := by
  -- `-u` is superharmonic, so the real part of `u` is locally integrable and `u ≠ ⊥` a.e.
  have hs := hu.isSuperharmonicOn_neg hfin
  have hloc : LocallyIntegrableOn (fun y ↦ (u y).toReal) Ω := by
    convert (hs.locallyIntegrableOn Ω.isOpen).neg using 1
    ext y
    simp
  have hbot : ∀ᵐ y, y ∈ (Ω : Set E) → u y ≠ ⊥ := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (hs.ae_ne_top Ω.isOpen)]
      with y hy hyΩ
    simpa [EReal.neg_eq_top_iff] using hy hyΩ
  -- Smooth radial kernels `ρ k` supported in `ball 0 (1 / (k + 1))` mollify `u` from above, and
  -- the mollifications converge to `u` at every point of `Ω`.
  obtain ⟨ρ, hρ, hρle, hρlim⟩ :=
    hu.exists_contDiff_radial_tendsto_convolution_lsmul_toReal Ω.isOpen hbot
  simp only [forall_and] at hρ
  obtain ⟨hρd, -, hρ0, hρ1, hρsupp⟩ := hρ
  have hρb (k : ℕ) := (hρsupp k).subset
  refine ⟨hloc, hbot, ρ, hρd, hρ0, hρ1, ?_, fun y hy ↦ (hρlim y hy).mono_right nhdsWithin_le_nhds,
    hu.exists_eventually_contDiffAt_convolution_and_le hloc hR hΩ hρd hρ0 hρ1 hρb hρle⟩
  exact ((tendsto_closedBall_smallSets 0).comp
    tendsto_one_div_add_atTop_nhds_zero_nat).smallSets_mono
      (.of_forall fun k ↦ (hρb k).trans ball_subset_closedBall)

end Regularisation

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E} {ρ : E → ℝ} {x : E} {R : ℝ}

/-- **Mollifications by dilations of a radial kernel decrease as the scale decreases.** Let `u` be
subharmonic on an open set `U` in the sense of functions with values in `[-∞, ∞)`, and let `ρ` be
a continuous nonnegative radial kernel supported in `ball 0 R`. For `0 < ε ≤ ε'` with
`closedBall x (ε' * R) ⊆ U`, the mollification at `x` of the real part `v = fun y ↦ (u y).toReal`
by the dilation `ρ_ε = fun y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` is at most that by `ρ_ε'`. -/
theorem ESubharmonicOn.convolution_dilation_le_convolution_dilation (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hρr : ρ.IsRadial) (hρc : Continuous ρ)
    (hρs : Function.support ρ ⊆ ball 0 R) (hρ0 : ∀ y, 0 ≤ ρ y) {ε ε' : ℝ} (hε : 0 < ε)
    (hεε' : ε ≤ ε') (hxU : closedBall x (ε' * R) ⊆ U) :
    ((fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) ⋆[lsmul ℝ ℝ]
        fun y ↦ (u y).toReal) x ≤
      ((fun y ↦ (ε' ^ Module.finrank ℝ E)⁻¹ • ρ (ε'⁻¹ • y)) ⋆[lsmul ℝ ℝ]
        fun y ↦ (u y).toReal) x := by
  have hε' : 0 < ε' := hε.trans_le hεε'
  -- Both mollifications are averages `∫ ρ z * v (x + ε • z) dz` against `ρ`.
  rw [hρr.even.convolution_dilation_eq_integral hε,
    hρr.even.convolution_dilation_eq_integral hε']
  simp only [smul_eq_mul]
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact le_of_eq (integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [Subsingleton.elim (ε • z) (ε' • z)]))
  rcases le_or_gt R 0 with hR | hR
  · -- The kernel vanishes.
    have hρ (z : E) : ρ z = 0 :=
      Function.notMem_support.1 fun h ↦ by simpa [ball_eq_empty.2 hR] using hρs h
    simp [hρ]
  by_cases hfin : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥
  swap
  · -- `u = -∞` on the component of `x`, which contains `ball x (ε' * R)`, so both averages vanish.
    push Not at hfin
    have hball : ball x (ε' * R) ⊆ connectedComponentIn U x :=
      (convex_ball x _).isPreconnected.subset_connectedComponentIn
        (mem_ball_self (mul_pos hε' hR)) (ball_subset_closedBall.trans hxU)
    have h0 {c : ℝ} (hc : 0 < c) (hcε' : c ≤ ε') (z : E) : ρ z * (u (x + c • z)).toReal = 0 := by
      by_cases hz : ρ z = 0
      · simp [hz]
      have hzb : x + c • z ∈ ball x (ε' * R) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 (hρs hz)) hc).trans_le
          (mul_le_mul_of_nonneg_right hcε' hR.le)
      simp [hfin _ (hball hzb)]
    simp only [h0 hε hεε', h0 hε' le_rfl, integral_zero, le_refl]
  have hloc := hu.locallyIntegrableOn hU
  refine hρr.integral_mul_le_integral_mul_of_integral_toSphere_le hρs hρ0
    (hloc.integrable_smul_comp_add_smul hρc hρs hε.le
      ((closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hεε' hR.le)).trans hxU))
    (hloc.integrable_smul_comp_add_smul hρc hρs hε'.le hxU) fun r hr _ ↦ ?_
  simp only [smul_smul]
  -- The integrals of `u` over the spheres about `x` increase with the radius, and they are the
  -- integrals of its real part.
  have hr' : closedBall x (ε' * r) ⊆ U :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hr.2.le hε'.le)).trans hxU
  have hrr' : ε * r ≤ ε' * r := mul_le_mul_of_nonneg_right hεε' hr.1.le
  have h := hu.erealIntegral_toSphere_le_erealIntegral_toSphere (mul_pos hε hr.1).le hrr' hr'
  rwa [hu.erealIntegral_toSphere_eq_integral_toReal hU hfin (mul_pos hε hr.1)
      ((closedBall_subset_closedBall hrr').trans hr'),
    hu.erealIntegral_toSphere_eq_integral_toReal hU hfin (mul_pos hε' hr.1) hr',
    EReal.coe_le_coe_iff] at h

/-- **Mollifications by dilations of a radial kernel are monotone in the scale.** Let `u` be
subharmonic on an open set `U` in the sense of functions with values in `[-∞, ∞)`, and let `ρ` be
a continuous nonnegative radial kernel supported in `ball 0 R`. If `closedBall x (δ * R) ⊆ U`, the
mollification at `x` of the real part of `u` by the dilation `ρ_ε = fun y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` is a
monotone function of `ε ∈ (0, δ]`. -/
theorem ESubharmonicOn.monotoneOn_convolution_dilation (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hρr : ρ.IsRadial) (hρc : Continuous ρ) (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) {δ : ℝ}
    (hxU : closedBall x (δ * R) ⊆ U) :
    MonotoneOn (fun ε : ℝ ↦ ((fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) ⋆[lsmul ℝ ℝ]
      fun y ↦ (u y).toReal) x) (Ioc 0 δ) := by
  intro ε hε ε' hε' hεε'
  refine hu.convolution_dilation_le_convolution_dilation hU hρr hρc hρs hρ0 hε.1 hεε' ?_
  rcases le_or_gt 0 R with hR | hR
  · exact (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hε'.2 hR)).trans hxU
  · rw [closedBall_eq_empty.2 (mul_neg_of_pos_of_neg hε'.1 hR)]
    exact empty_subset _

/-- **Mollifications by dilations of a radial kernel converge to a subharmonic function.** Let
`u` be subharmonic on an open set `U` in the sense of functions with values in `[-∞, ∞)`, with
`u ≠ -∞` almost everywhere on `U`, and let `ρ` be a continuous nonnegative radial kernel of
integral `1` supported in `ball 0 R`. At every `x ∈ U`, the mollification at `x` of the real part
of `u` by the dilation `ρ_ε = fun y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` tends to `u x` from above in `EReal` as
`ε → 0⁺`. Together with `TauCeti.ESubharmonicOn.monotoneOn_convolution_dilation`, the
mollifications decrease to `u x` as `ε` decreases to `0`. -/
theorem ESubharmonicOn.tendsto_convolution_dilation (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hx : x ∈ U) (hbot : ∀ᵐ y, y ∈ U → u y ≠ ⊥) (hρr : ρ.IsRadial) (hρc : Continuous ρ)
    (hρs : Function.support ρ ⊆ ball 0 R) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) :
    Tendsto (fun ε : ℝ ↦ (((fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) ⋆[lsmul ℝ ℝ]
      fun y ↦ (u y).toReal) x : EReal)) (𝓝[>] 0) (𝓝[≥] (u x)) := by
  -- The supports of the dilations lie in the balls `ball 0 (ε * R)`, which shrink to `0`.
  have hsupp {ε : ℝ} (hε : 0 < ε) :
      Function.support (fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) ⊆ ball 0 (ε * R) := by
    intro y hy
    have h := mem_ball_zero_iff.1 (hρs (Function.mem_support.2 (right_ne_zero_of_smul hy)))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_lt_iff₀ hε] at h
    exact mem_ball_zero_iff.2 h
  have hsmall {η : ℝ} (hη : 0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * R < η :=
    ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul R)).mono_left
      nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hη)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  refine hu.tendsto_convolution_lsmul_toReal hU hx hbot ?_ ?_ ?_ ?_ ?_
  · refine .of_forall fun ε y z hyz ↦ ?_
    dsimp only
    rw [hρr (by simp [norm_smul, hyz] : ‖ε⁻¹ • y‖ = ‖ε⁻¹ • z‖)]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) y
    exact smul_nonneg (inv_nonneg.2 (pow_nonneg hε.le _)) (hρ0 _)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integral_inv_pow_finrank_smul_comp_inv_smul hε ρ).trans hρ1
  · refine tendsto_smallSets_iff.2 fun t ht ↦ ?_
    obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.1 ht
    filter_upwards [self_mem_nhdsWithin, hsmall hη] with ε (hε : 0 < ε) hεη
    exact (hsupp hε).trans ((ball_subset_ball hεη.le).trans hηt)
  · filter_upwards [self_mem_nhdsWithin, hsmall hδ] with ε (hε : 0 < ε) hεδ
    exact (hρr.even.convolutionExistsAt_dilation_iff hε _ x).2
      ((hu.locallyIntegrableOn hU).integrable_smul_comp_add_smul hρc hρs hε.le
        ((closedBall_subset_ball hεδ).trans hδU))

end Dilation

end TauCeti
