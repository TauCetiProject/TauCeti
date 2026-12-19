/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Topology.Semicontinuity.CompactlySupported

/-!
# The Poisson inequality for superharmonic functions on the unit ball

Let `s : ℝⁿ → EReal` be superharmonic (`TauCeti.IsSuperharmonicOn`) on a set containing the
closed unit ball, `n ≠ 0`. This file shows that `s` dominates in the open ball the Poisson
integral of its values on the unit sphere `S`:

`P[s|_S](x) = ∫_S K(x, y) s(y) dσ(y) ≤ s(x)`,

where `K = TauCeti.ballPoissonKernel` and `σ = volume.toSphere`. Along the way the restriction
of `s` to the sphere is shown to be integrable as soon as `s` is finite at one point of the open
ball. At the centre the Poisson kernel is constant, so the inequality contains the
super-mean-value inequality over the unit sphere.

The argument is the classical one. For continuous boundary data `g ≤ s` on `S`, the Poisson
integral `P[g]` is harmonic in the ball and attains the values `g` on the sphere, so the
comparison principle `TauCeti.SubharmonicOn.le_of_liminf_sub_nonneg` and lower semicontinuity
of `s` give `P[g] ≤ s` in the ball. A real lower bound `c` of `s` on the compact sphere exists
by lower semicontinuity, and the positive part of `s - c` on `S` is the increasing limit of
continuous functions; monotone convergence then bounds the lower integral of `K(x, ·)(s - c)⁺`
by `(s(x) - c)⁺`. This lower-integral form needs no integrability and holds even where `s`
has a pole. Since `K(x, ·)` is bounded below by a positive constant on `S`, it gives
integrability of `s` on `S` whenever `s(x)` is finite.

## Main statements

* `TauCeti.IsSuperharmonicOn.ballPoissonIntegral_le_of_continuous`: `s` dominates the Poisson
  integral of each continuous minorant on the sphere.
* `TauCeti.IsSuperharmonicOn.lintegral_ballPoissonKernel_mul_toENNReal_sub_le`: the Poisson
  inequality in lower-integral form, for a real lower bound of `s` on the sphere.
* `TauCeti.IsSuperharmonicOn.integrable_toReal_sphere` and
  `TauCeti.IsSuperharmonicOn.ae_ne_top_sphere`: if `s` is finite at a point of the open ball, it
  is finite almost everywhere on the sphere and integrable there.
* `TauCeti.IsSuperharmonicOn.ballPoissonIntegral_le`: the Poisson inequality
  `P[s|_S] ≤ s` in the open ball.
* `TauCeti.IsSuperharmonicOn.average_sphere_toReal_le`: its case at the centre, the
  super-mean-value inequality over the unit sphere.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4: the Poisson-integral
  form of the mean-value inequality in Theorem-Definition 4.12, and integrability in Theorem 4.17.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

variable {n : ℕ} {s : EuclideanSpace ℝ (Fin n) → EReal} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- **Superharmonic functions dominate Poisson integrals of continuous minorants.** If `s` is
superharmonic on a set containing the closed unit ball of `ℝⁿ`, `n ≠ 0`, and `g` is continuous on
the unit sphere with `g ≤ s` there, then the Poisson integral of `g` is at most `s` in the open
ball. -/
theorem IsSuperharmonicOn.ballPoissonIntegral_le_of_continuous (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall 0 1 ⊆ Ω)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g)
    (hgs : ∀ y, (g y : EReal) ≤ s y) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    (ballPoissonIntegral g x : EReal) ≤ s x := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨u, hu, huc, hug, huP⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hg
  rw [← huP hx]
  refine hu.subharmonicOn.le_of_liminf_sub_nonneg hs isOpen_ball
    (ball_subset_closedBall.trans hΩ) (fun y hy ↦ ?_) (fun h ↦ absurd isBounded_ball h) x hx
  rw [frontier_ball 0 one_ne_zero] at hy
  have hyc : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := sphere_subset_closedBall hy
  -- `s - u` is lower semicontinuous within the closed ball at the boundary point `y`.
  have hlsc : LowerSemicontinuousWithinAt (fun z ↦ s z - u z) (closedBall 0 1) y := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact LowerSemicontinuousWithinAt.add'
      (LowerSemicontinuousWithinAt.mono (hs.lowerSemicontinuousOn y (hΩ hyc)) hΩ)
      (continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
        (huc y hyc).neg).lowerSemicontinuousWithinAt
      (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  have hy0 : 0 ≤ s y - u y := by
    rw [hug ⟨y, hy⟩]
    exact (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).2
      (hgs ⟨y, hy⟩)
  exact hy0.trans (hlsc.mono ball_subset_closedBall).le_liminf

/-- On the unit sphere, a superharmonic function has a real lower bound. -/
private theorem IsSuperharmonicOn.exists_coe_le_sphere (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall 0 1 ⊆ Ω) :
    ∃ c : ℝ, ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (c : EReal) ≤ s y := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨y₀, hy₀, hmin⟩ := ((hs.lowerSemicontinuousOn).mono
    (sphere_subset_closedBall.trans hΩ)).exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one)
    (isCompact_sphere 0 1)
  refine ⟨(s y₀).toReal, fun y ↦ ?_⟩
  have hle : s y₀ ≤ s y := hmin y.property
  by_cases htop : s y₀ = ⊤
  · rw [htop, top_le_iff] at hle
    simp [hle]
  rwa [EReal.coe_toReal htop (hs.ne_bot y₀ (hΩ (sphere_subset_closedBall hy₀)))]

/-- On the unit sphere, the excess `(s - c)⁺` of a superharmonic function over a real level is
lower semicontinuous. -/
private theorem IsSuperharmonicOn.lowerSemicontinuous_toENNReal_sub_sphere
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall 0 1 ⊆ Ω) (c : ℝ) :
    LowerSemicontinuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (s y - c).toENNReal := by
  have hsub : LowerSemicontinuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ s y - c := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact (lowerSemicontinuous_restrict_iff.2
      (hs.lowerSemicontinuousOn.mono (sphere_subset_closedBall.trans hΩ))).add'
      lowerSemicontinuous_const
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  exact EReal.continuous_toENNReal.comp_lowerSemicontinuous hsub
    fun _ _ h ↦ EReal.toENNReal_le_toENNReal h

/-- The excess `(e - c)⁺` of a value `e ≠ ⊤` over a real level is finite. -/
private theorem toENNReal_sub_coe_lt_top {e : EReal} (he : e ≠ ⊤) (c : ℝ) :
    (e - c).toENNReal < ⊤ := by
  induction e using EReal.rec with
  | bot => simp
  | top => exact absurd rfl he
  | coe r =>
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_lt_top

/-- Above a real level `c`, a value `c + g` with `g ≤ (e - c)⁺` lies below `e`. -/
private theorem coe_add_le_of_le_toENNReal_sub {e : EReal} {c : ℝ} {g : ℝ≥0}
    (hce : (c : EReal) ≤ e) (hg : (g : ℝ≥0∞) ≤ (e - c).toENNReal) :
    ((c + g : ℝ) : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => exact absurd hce (EReal.coe_ne_bot c ∘ le_bot_iff.1)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hce
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hce)] at hg
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **The Poisson inequality in lower-integral form.** Let `s` be superharmonic on a set
containing the closed unit ball of `ℝⁿ`, `n ≠ 0`, with a real lower bound `c` on the unit sphere.
At every point `x` of the open ball, the lower integral of `K(x, ·) (s - c)⁺` over the sphere is
at most `(s x - c)⁺`. No integrability of `s` on the sphere is assumed, and `s x` may be `⊤`. -/
theorem IsSuperharmonicOn.lintegral_ballPoissonKernel_mul_toENNReal_sub_le (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall 0 1 ⊆ Ω) {c : ℝ}
    (hc : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (c : EReal) ≤ s y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (ballPoissonKernel n x y) * (s y - c).toENNReal ∂volume.toSphere ≤
      (s x - c).toENNReal := by
  have hxn : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  obtain ⟨g, hg_mono, hg_sup⟩ :=
    (hs.lowerSemicontinuous_toENNReal_sub_sphere hΩ c).exists_compactlySupported_monotone_iSup_eq
  have hK := continuous_ballPoissonKernel_on_sphere (n := n) x
  -- Monotone convergence reduces the claim to the continuous approximants `g k`.
  simp_rw [← hg_sup, ENNReal.mul_iSup]
  rw [lintegral_iSup (f := fun k (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
      ENNReal.ofReal (ballPoissonKernel n x y) * (g k y : ℝ≥0∞))
    (fun k ↦ (ENNReal.measurable_ofReal.comp hK.measurable).mul
      (g k).continuous.measurable.coe_nnreal_ennreal)
    fun i j hij y ↦ by dsimp only; gcongr; exact hg_mono hij y]
  refine iSup_le fun k ↦ ?_
  have hgk : ∀ y, ((g k y : ℝ≥0) : ℝ≥0∞) ≤ (s y - c).toENNReal :=
    fun y ↦ hg_sup y ▸ le_iSup (fun j ↦ (g j y : ℝ≥0∞)) k
  have hgc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (g k y : ℝ) :=
    NNReal.continuous_coe.comp (g k).continuous
  have hgi : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (g k y : ℝ))
      volume.toSphere :=
    hgc.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- The Poisson integral of the continuous minorant `c + g k` lies below `s`.
  have hP := hs.ballPoissonIntegral_le_of_continuous hn hΩ (continuous_const.add hgc)
    (fun y ↦ coe_add_le_of_le_toENNReal_sub (hc y) (hgk y)) hx
  have hPc : ballPoissonIntegral (fun y ↦ c + (g k y : ℝ)) x - c =
      ∫ y, ballPoissonKernel n x y * (g k y : ℝ) ∂volume.toSphere := by
    rw [ballPoissonIntegral_sub_const hn (g := fun y ↦ c + (g k y : ℝ))
      ((integrable_const c).add hgi) hxn c]
    simp only [add_sub_cancel_left]
  have hlint : ∫⁻ y, ENNReal.ofReal (ballPoissonKernel n x y) * (g k y : ℝ≥0∞) ∂volume.toSphere =
      ENNReal.ofReal (ballPoissonIntegral (fun y ↦ c + (g k y : ℝ)) x - c) := by
    rw [hPc, ofReal_integral_eq_lintegral_ofReal (integrable_ballPoissonKernel_mul hgi)
      (.of_forall fun y ↦ mul_nonneg (ballPoissonKernel_pos_on_sphere x hxn y).le
        (g k y).coe_nonneg)]
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (ballPoissonKernel_pos_on_sphere x hxn y).le,
      ENNReal.ofReal_coe_nnreal]
  rw [hlint, ← EReal.real_coe_toENNReal, EReal.coe_sub]
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hP le_rfl)

/-- An extended real `e ≠ ⊤` above a real level `c` is `c` plus the real part of its excess
`(e - c)⁺`. -/
private theorem toReal_eq_add_toReal_toENNReal_sub {e : EReal} {c : ℝ} (hce : (c : EReal) ≤ e)
    (he : e ≠ ⊤) : e.toReal = c + (e - c).toENNReal.toReal := by
  rw [EReal.toReal_toENNReal ((EReal.sub_nonneg (.inr (EReal.coe_ne_top c))
      (.inr (EReal.coe_ne_bot c))).2 hce),
    EReal.toReal_sub he (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hce) (EReal.coe_ne_top c)
      (EReal.coe_ne_bot c), EReal.toReal_coe, add_sub_cancel]

/-- If a superharmonic function is finite at a point of the open ball, the positive part of its
excess over a real lower bound has finite lower integral over the unit sphere. -/
private theorem IsSuperharmonicOn.lintegral_toENNReal_sub_ne_top (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall 0 1 ⊆ Ω) {c : ℝ}
    (hc : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (c : EReal) ≤ s y)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ball 0 1) (hfin : s x₀ ≠ ⊤) :
    ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (s y - c).toENNReal ∂volume.toSphere ≠ ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hx₀n : ‖x₀‖ < 1 := mem_ball_zero_iff.1 hx₀
  -- The Poisson kernel `K(x₀, ·)` has a positive minimum `κ` on the compact sphere.
  obtain ⟨y₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_ballPoissonKernel_on_sphere (n := n) x₀).continuousOn
  have hκ := ballPoissonKernel_pos_on_sphere x₀ hx₀n y₀
  have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (s y - c).toENNReal :=
    (hs.lowerSemicontinuous_toENNReal_sub_sphere hΩ c).measurable
  have hbound : ENNReal.ofReal (ballPoissonKernel n x₀ y₀) *
      ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (s y - c).toENNReal ∂volume.toSphere ≤
      (s x₀ - c).toENNReal := by
    rw [← lintegral_const_mul _ hmeas]
    refine (lintegral_mono fun y ↦ ?_).trans
      (hs.lintegral_ballPoissonKernel_mul_toENNReal_sub_le hn hΩ hc hx₀)
    gcongr
    exact hmin (mem_univ y)
  refine fun h ↦ (hbound.trans_lt (toENNReal_sub_coe_lt_top hfin c)).ne ?_
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']

/-- **A superharmonic function is finite almost everywhere on the sphere.** If `s` is
superharmonic on a set containing the closed unit ball of `ℝⁿ`, `n ≠ 0`, and finite at some point
of the open ball, then `s` is finite almost everywhere on the unit sphere. -/
theorem IsSuperharmonicOn.ae_ne_top_sphere (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall 0 1 ⊆ Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ball 0 1)
    (hfin : s x₀ ≠ ⊤) :
    ∀ᵐ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere, s y ≠ ⊤ := by
  obtain ⟨c, hc⟩ := hs.exists_coe_le_sphere hn hΩ
  have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (s y - c).toENNReal :=
    (hs.lowerSemicontinuous_toENNReal_sub_sphere hΩ c).measurable
  filter_upwards [ae_lt_top hmeas (hs.lintegral_toENNReal_sub_ne_top hn hΩ hc hx₀ hfin)]
    with y hy htop
  simp [htop] at hy

/-- **A superharmonic function is integrable on the sphere.** If `s` is superharmonic on a set
containing the closed unit ball of `ℝⁿ`, `n ≠ 0`, and finite at some point of the open ball, then
its restriction to the unit sphere is integrable for the surface measure. -/
theorem IsSuperharmonicOn.integrable_toReal_sphere (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall 0 1 ⊆ Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ball 0 1)
    (hfin : s x₀ ≠ ⊤) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (s y).toReal)
      volume.toSphere := by
  obtain ⟨c, hc⟩ := hs.exists_coe_le_sphere hn hΩ
  have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (s y - c).toENNReal :=
    (hs.lowerSemicontinuous_toENNReal_sub_sphere hΩ c).measurable
  refine ((integrable_const c).add (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable
    (hs.lintegral_toENNReal_sub_ne_top hn hΩ hc hx₀ hfin))).congr ?_
  filter_upwards [hs.ae_ne_top_sphere hn hΩ hx₀ hfin] with y hy
  exact (toReal_eq_add_toReal_toENNReal_sub (hc y) hy).symm

/-- **The Poisson inequality.** A function `s` superharmonic on a set containing the closed unit
ball of `ℝⁿ`, `n ≠ 0`, dominates in the open ball the Poisson integral of its values on the unit
sphere. Where `s` is finite these values are integrable on the sphere
(`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere`); where `s` is `⊤` the inequality is
trivial. -/
theorem IsSuperharmonicOn.ballPoissonIntegral_le (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall 0 1 ⊆ Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    (ballPoissonIntegral (fun y ↦ (s y).toReal) x : EReal) ≤ s x := by
  by_cases htop : s x = ⊤
  · simp [htop]
  have hxn : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  obtain ⟨c, hc⟩ := hs.exists_coe_le_sphere hn hΩ
  -- The constant `c` is a continuous minorant on the sphere, so `c ≤ s x`.
  have hcx : (c : EReal) ≤ s x := by
    simpa [ballPoissonIntegral_const hn hxn] using
      hs.ballPoissonIntegral_le_of_continuous hn hΩ continuous_const hc hx
  have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ENNReal.ofReal (ballPoissonKernel n x y) * (s y - c).toENNReal :=
    (ENNReal.measurable_ofReal.comp (continuous_ballPoissonKernel_on_sphere x).measurable).mul
      (hs.lowerSemicontinuous_toENNReal_sub_sphere hΩ c).measurable
  have hae := hs.ae_ne_top_sphere hn hΩ hx htop
  have hL := hs.lintegral_ballPoissonKernel_mul_toENNReal_sub_le hn hΩ hc hx
  -- In the ball, `P[s] - c` is the integral of `K(x, ·) (s - c)⁺`, bounded by `(s x - c)⁺`.
  have hP : ballPoissonIntegral (fun y ↦ (s y).toReal) x - c =
      (∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (ballPoissonKernel n x y) *
        (s y - c).toENNReal ∂volume.toSphere).toReal := by
    rw [ballPoissonIntegral_sub_const hn (hs.integrable_toReal_sphere hn hΩ hx htop) hxn,
      ← integral_toReal hmeas.aemeasurable (hae.mono fun y hy ↦
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (toENNReal_sub_coe_lt_top hy c))]
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ballPoissonKernel_pos_on_sphere x hxn y).le,
      toReal_eq_add_toReal_toENNReal_sub (hc y) hy, add_sub_cancel_left]
  have hle := ENNReal.toReal_mono (toENNReal_sub_coe_lt_top htop c).ne hL
  rw [← hP] at hle
  have hsx := toReal_eq_add_toReal_toENNReal_sub hcx htop
  rw [← EReal.coe_toReal htop (hs.ne_bot x (hΩ (ball_subset_closedBall hx)))]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **The super-mean-value inequality on the unit sphere.** A function `s` superharmonic on a set
containing the closed unit ball of `ℝⁿ`, `n ≠ 0`, is at the centre at least its average over the
unit sphere. This is the Poisson inequality at the centre. -/
theorem IsSuperharmonicOn.average_sphere_toReal_le (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall 0 1 ⊆ Ω) :
    ((⨍ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (s y).toReal ∂volume.toSphere : ℝ) : EReal) ≤
      s 0 := by
  rw [← ballPoissonIntegral_apply_zero hn]
  exact hs.ballPoissonIntegral_le hn hΩ (mem_ball_self one_pos)

end TauCeti
