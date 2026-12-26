/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.SuperMeanValue
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Connected.Basic

/-!
# Minimum and comparison principles for superharmonic functions

A superharmonic function attaining its minimum on a connected open set is constant there.
On an arbitrary open set, a lower bound on its lower limits at the frontier and at infinity
holds throughout the set. Both statements allow poles. Preconnectedness cannot be dropped
from the first: an open set satisfies the strong minimum principle exactly when it is
preconnected (`IsOpen.isPreconnected_iff_forall_isSuperharmonicOn_isMinOn_eqOn_const`).

For comparison with a continuous subharmonic function `u`, the difference `s - u` satisfies
the super-mean-value inequality along the radii supplied by `SubharmonicOn`. In particular,
a harmonic function on a ball can be compared with `s` using only boundary limits. We allow
the comparison set to be smaller than the domain of `s`, so the application to a ball needs
no separate verification of finiteness somewhere on the ball.

The strong comparison principle also yields local constancy at a local maximum for a
subharmonic function: a subharmonic function defined on a neighbourhood of a point where it
attains a local maximum is constant on a ball around that point
(`TauCeti.SubharmonicOn.exists_ball_eqOn_const_of_isLocalMax`).

The same comparison shows that superharmonicity is a local property
(`TauCeti.isSuperharmonicOn_of_frequently_ballMean_le`): the super-mean-value inequality along
arbitrarily small radii at every interior point implies it on every closed ball in the domain.
On each sphere about the centre, `s` lies above the harmonic extension of a continuous minorant,
by the minimum principle on the ball; for superharmonic `s` this comparison on a ball is
`TauCeti.IsSuperharmonicOn.coe_le_of_harmonicOnNhd`. So `s` dominates the sphere means of the
minorant (`TauCeti.IsSuperharmonicOn.average_toSphere_le`), and integrating them in polar
coordinates gives the ball means. For a continuous real `w` on an open set, superharmonicity of
`w` is therefore the same as `TauCeti.SubharmonicOn` for `-w`
(`TauCeti.isSuperharmonicOn_coe_iff_subharmonicOn_neg`), and a continuous subharmonic function
satisfies the sub-mean-value inequality on every ball whose closure lies in its domain
(`TauCeti.SubharmonicOn.le_setAverage_ball`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Theorem-Definition 4.12.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

section Metric

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {μ : Measure E}
  {Ω : Set E} {s : E → EReal} {a : E}

variable [OpensMeasurableSpace E] [μ.IsOpenPosMeasure]

/-- **Strong minimum principle.** A superharmonic function attaining its minimum on a
preconnected open set is constant there. -/
theorem IsSuperharmonicOn.eqOn_const_of_isMinOn [IsLocallyFiniteMeasure μ]
    (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (ha : a ∈ Ω) (hmin : IsMinOn s Ω a) :
    EqOn s (Function.const E (s a)) Ω :=
  eqOn_const_of_ballMean_le_of_isMinOn hΩ hconn hs.lowerSemicontinuousOn
    (fun _ hx ↦ (hs.eventually_ballMean_le (hΩ.mem_nhds hx)).frequently) ha (hs.ne_bot a ha) hmin

variable [ProperSpace E] [IsFiniteMeasureOnCompacts μ]

/-- **Minimum principle.** A superharmonic function on an open set is bounded below by
any common lower bound for its lower limits along the domain at the frontier and, for an
unbounded domain, at infinity. In particular, nonnegative lower limits imply nonnegativity. -/
theorem IsSuperharmonicOn.le_of_le_liminf [PreconnectedSpace E] [NoncompactSpace E]
    (hs : IsSuperharmonicOn s Ω μ) (hΩ : IsOpen Ω) {c : EReal}
    (hbd : ∀ y ∈ frontier Ω, c ≤ liminf s (𝓝[Ω] y))
    (hinf : ¬ Bornology.IsBounded Ω → c ≤ liminf s (cocompact E ⊓ 𝓟 Ω)) :
    ∀ x ∈ Ω, c ≤ s x :=
  le_of_ballMean_le_of_le_liminf hΩ hs.lowerSemicontinuousOn hs.ne_bot
    (fun _ hx ↦ (hs.eventually_ballMean_le (hΩ.mem_nhds hx)).frequently) hbd hinf

end Metric

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {u : E → ℝ} {s : E → EReal} {Ω U : Set E}

/-- The core of the comparison principles: if `s - u` dominates its ball means along arbitrarily
small radii on an open set, nonnegative lower limits of `s - u` at the frontier and at infinity
give `u ≤ s` there. -/
private theorem coe_le_of_frequently_ballMean_sub_le [Nontrivial E] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] (hU : IsOpen U) (hs : LowerSemicontinuousOn s U) (hu : ContinuousOn u U)
    (hbot : ∀ x ∈ U, s x ≠ ⊥)
    (hmean : ∀ x ∈ U, ∃ᶠ r in 𝓝[>] 0, ballMean (fun y ↦ s y - u y) x r μ ≤ s x - u x)
    (hbd : ∀ y ∈ frontier U, 0 ≤ liminf (fun z ↦ s z - u z) (𝓝[U] y))
    (hinf : ¬ Bornology.IsBounded U → 0 ≤ liminf (fun z ↦ s z - u z) (cocompact E ⊓ 𝓟 U)) :
    ∀ x ∈ U, (u x : EReal) ≤ s x := by
  have hbot' : ∀ x ∈ U, s x - u x ≠ ⊥ := by
    intro x hx
    simp [sub_eq_add_neg, EReal.add_eq_bot_iff, hbot x hx]
  intro x hx
  exact (EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).1
    (le_of_ballMean_le_of_le_liminf hU (hs.ereal_sub_coe hu.upperSemicontinuousOn) hbot' hmean
      hbd hinf x hx)

private theorem SubharmonicOn.lowerSemicontinuousOn_and_frequently_ballMean_sub_le
    (hu : SubharmonicOn u U) (hs : IsSuperharmonicOn s Ω) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    LowerSemicontinuousOn (fun y ↦ s y - u y) U ∧
    ∀ x ∈ U, ∃ᶠ r in 𝓝[>] 0, ballMean (fun y ↦ s y - u y) x r ≤ s x - u x := by
  refine ⟨(hs.lowerSemicontinuousOn.mono hsub).ereal_sub_coe hu.continuousOn.upperSemicontinuousOn,
    fun x hx ↦ ?_⟩
  refine ((hu.frequently_le_setAverage x hx).and_eventually
    ((hs.eventually_ballMean_le (mem_of_superset (hU.mem_nhds hx) hsub)).and
      (nhdsWithin_le_nhds (eventually_closedBall_subset (hU.mem_nhds hx))))).mono ?_
  rintro r ⟨hu', hs', hr⟩
  rw [(hu.continuousOn.mono hr).ballMean_sub_coe]
  exact EReal.sub_le_sub hs' (EReal.coe_le_coe_iff.2 hu')

/-- **Comparison principle.** A continuous subharmonic function lies below a superharmonic
function if the lower limits of their difference are nonnegative at every boundary point
and, in the unbounded case, at infinity. -/
theorem SubharmonicOn.le_of_liminf_sub_nonneg [Nontrivial E] (hu : SubharmonicOn u U)
    (hs : IsSuperharmonicOn s Ω) (hU : IsOpen U) (hsub : U ⊆ Ω)
    (hbd : ∀ y ∈ frontier U, 0 ≤ liminf (fun z ↦ s z - u z) (𝓝[U] y))
    (hinf : ¬ Bornology.IsBounded U → 0 ≤ liminf (fun z ↦ s z - u z) (cocompact E ⊓ 𝓟 U)) :
    ∀ x ∈ U, (u x : EReal) ≤ s x :=
  coe_le_of_frequently_ballMean_sub_le hU (hs.lowerSemicontinuousOn.mono hsub) hu.continuousOn
    (fun x hx ↦ hs.ne_bot x (hsub hx))
    (hu.lowerSemicontinuousOn_and_frequently_ballMean_sub_le hs hU hsub).2 hbd hinf

/-- **Strong comparison principle.** If a continuous subharmonic minorant touches a
superharmonic function anywhere on a preconnected open set, they agree throughout it. -/
theorem SubharmonicOn.eqOn_of_le_of_eq (hu : SubharmonicOn u U)
    (hs : IsSuperharmonicOn s Ω) (hU : IsOpen U) (hsub : U ⊆ Ω) (hconn : IsPreconnected U)
    (hle : ∀ x ∈ U, (u x : EReal) ≤ s x) {a : E} (ha : a ∈ U) (heq : (u a : EReal) = s a) :
    EqOn (fun y ↦ (u y : EReal)) s U := by
  obtain ⟨hlsc, hmean⟩ :=
    hu.lowerSemicontinuousOn_and_frequently_ballMean_sub_le hs hU hsub
  have hzero : s a - u a = 0 := by rw [← heq, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hmin : IsMinOn (fun y ↦ s y - u y) U a := by
    intro x hx
    exact hzero.le.trans ((EReal.sub_nonneg (.inr (EReal.coe_ne_top _))
      (.inr (EReal.coe_ne_bot _))).2 (hle x hx))
  have hconst := eqOn_const_of_ballMean_le_of_isMinOn hU hconn hlsc hmean ha
    (hzero ▸ EReal.zero_ne_bot) hmin
  exact fun x hx ↦ le_antisymm (hle x hx) (EReal.sub_nonpos.1 ((hconst hx).trans hzero).le)

/-- **Local constancy at a local maximum.** A subharmonic function on a set that is a neighbourhood
of a point `x` of a finite-dimensional real inner product space and attains a local maximum at `x`
is constant on some ball around `x` contained in the domain. -/
theorem SubharmonicOn.exists_ball_eqOn_const_of_isLocalMax {V : Set E} {x : E} (hV : V ∈ 𝓝 x)
    (hu : SubharmonicOn u V) (hmax : IsLocalMax u x) :
    ∃ r > 0, Metric.ball x r ⊆ V ∧ ∀ y ∈ Metric.ball x r, u y = u x := by
  -- Choose a ball around `x` inside `V` on which `u ≤ u x`.
  have hev : ∀ᶠ y in 𝓝 x, y ∈ V ∧ u y ≤ u x := Filter.inter_mem hV hmax
  obtain ⟨r, hr, hprop⟩ := Metric.eventually_nhds_iff.mp hev
  have hballV : Metric.ball x r ⊆ V := fun y hy => (hprop (Metric.mem_ball.mp hy)).1
  have hle : ∀ y ∈ Metric.ball x r, u y ≤ u x := fun y hy => (hprop (Metric.mem_ball.mp hy)).2
  -- The constant `u x` is harmonic, hence superharmonic; apply the strong comparison principle.
  have hconst : InnerProductSpace.HarmonicOnNhd (fun _ : E => u x) (Metric.ball x r) :=
    InnerProductSpace.harmonicOnNhd_const (u x)
  have heq : EqOn (fun y => (u y : EReal)) (fun _ : E => (u x : EReal))
      (Metric.ball x r) :=
    (hu.mono hballV).eqOn_of_le_of_eq (hconst.isSuperharmonicOn (μ := volume)) isOpen_ball
      subset_rfl (convex_ball x r).isPreconnected
      (fun y hy => EReal.coe_le_coe_iff.2 (hle y hy)) (mem_ball_self hr) rfl
  refine ⟨r, hr, hballV, fun y hy => ?_⟩
  exact EReal.coe_injective (heq hy)

end Comparison

/-! ### Superharmonicity is a local property -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {s : E → EReal} {Ω : Set E} {x : E} {r : ℝ}

/-- A function harmonic on a ball and continuous up to its sphere lies below a lower
semicontinuous function with the super-mean-value inequality along arbitrarily small radii in
the ball, as soon as it lies below it on the sphere. -/
private theorem coe_le_of_frequently_ballMean_le [Nontrivial E]
    (hs : LowerSemicontinuousOn s (closedBall x r)) (hbot : ∀ y ∈ ball x r, s y ≠ ⊥)
    (hmean : ∀ y ∈ ball x r, ∃ᶠ t in 𝓝[>] 0, ballMean s y t μ ≤ s y)
    {h : E → ℝ} (hh : HarmonicOnNhd h (ball x r)) (hhc : ContinuousOn h (closedBall x r))
    (hle : ∀ y ∈ sphere x r, (h y : EReal) ≤ s y) :
    ∀ y ∈ ball x r, (h y : EReal) ≤ s y := by
  -- Small balls about a point of the ball lie in the ball, where `h` has the mean-value property.
  have hmean' : ∀ y ∈ ball x r, ∃ᶠ t in 𝓝[>] 0,
      ballMean (fun z ↦ s z - h z) y t μ ≤ s y - h y := by
    intro y hy
    refine ((hmean y hy).and_eventually (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      (eventually_closedBall_subset (isOpen_ball.mem_nhds hy))))).mono ?_
    rintro t ⟨ht, htpos, hsub⟩
    rw [(hhc.mono (hsub.trans ball_subset_closedBall)).ballMean_sub_coe,
      (hh.mono hsub).setAverage_ball_eq htpos]
    exact EReal.sub_le_sub ht le_rfl
  -- At the sphere, lower semicontinuity of `s - h` up to the sphere gives the boundary bound.
  have hbd : ∀ z ∈ frontier (ball x r),
      (0 : EReal) ≤ liminf (fun y ↦ s y - h y) (𝓝[ball x r] z) := by
    intro z hz
    have hz' : z ∈ sphere x r := frontier_ball_subset_sphere hz
    refine ((EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).2
      (hle z hz')).trans ((lowerSemicontinuousWithinAt_iff_le_liminf.1
        (hs.ereal_sub_coe hhc.upperSemicontinuousOn z (sphere_subset_closedBall hz'))).trans ?_)
    exact liminf_le_liminf_of_le (nhdsWithin_mono _ ball_subset_closedBall)
  exact coe_le_of_frequently_ballMean_sub_le isOpen_ball (hs.mono ball_subset_closedBall)
    (hhc.mono ball_subset_closedBall) hbot hmean' hbd (fun hb ↦ absurd isBounded_ball hb)

/-- **Comparison on a ball.** Let `s` be superharmonic on a set containing `closedBall x r`. A
function harmonic on `ball x r` and continuous on `closedBall x r` that lies below `s` on the
sphere `sphere x r` lies below `s` in the ball. -/
theorem IsSuperharmonicOn.coe_le_of_harmonicOnNhd [Nontrivial E] (hs : IsSuperharmonicOn s Ω μ)
    (hΩ : closedBall x r ⊆ Ω) {h : E → ℝ} (hh : HarmonicOnNhd h (ball x r))
    (hhc : ContinuousOn h (closedBall x r)) (hle : ∀ y ∈ sphere x r, (h y : EReal) ≤ s y) :
    ∀ y ∈ ball x r, (h y : EReal) ≤ s y :=
  coe_le_of_frequently_ballMean_le (hs.lowerSemicontinuousOn.mono hΩ)
    (fun y hy ↦ hs.ne_bot y (hΩ (ball_subset_closedBall hy)))
    (fun _ hy ↦ (hs.eventually_ballMean_le (mem_of_superset (isOpen_ball.mem_nhds hy)
      (ball_subset_closedBall.trans hΩ))).frequently) hh hhc hle

/-- The sphere form of the super-mean-value inequality for a continuous minorant on the sphere,
from the super-mean-value inequality along arbitrarily small radii inside the ball. The
harmonic extension of the minorant lies below `s`, and its value at the centre is the mean. -/
private theorem average_toSphere_le_of_frequently_ballMean_le [Nontrivial E] (hr : 0 < r)
    (hs : LowerSemicontinuousOn s (closedBall x r)) (hbot : ∀ y ∈ ball x r, s y ≠ ⊥)
    (hmean : ∀ y ∈ ball x r, ∃ᶠ t in 𝓝[>] 0, ballMean s y t μ ≤ s y)
    {φ : E → ℝ} (hφ : ContinuousOn φ (sphere x r))
    (hφs : ∀ y ∈ sphere x r, (φ y : EReal) ≤ s y) :
    ((⨍ θ : sphere (0 : E) 1, φ (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal) ≤ s x := by
  obtain ⟨h, hh, hhc, hhφ⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hφ
  have hle := coe_le_of_frequently_ballMean_le hs hbot hmean hh hhc
    (fun y hy ↦ (hhφ hy).symm ▸ hφs y hy) x (mem_ball_self hr)
  have hmem (θ : sphere (0 : E) 1) : x + r • (θ : E) ∈ sphere x r := by
    simp [norm_smul, abs_of_pos hr]
  rwa [average_congr (ae_of_all _ fun θ ↦ (hhφ (hmem θ)).symm), average_eq,
    hh.integral_toSphere_eq_of_continuousOn hhc hr, smul_smul,
    inv_mul_cancel₀ μ.toSphere_real_univ_pos.ne', one_smul]

/-- The super-mean-value inequality on a single ball, for a lower semicontinuous function with
the super-mean-value inequality along arbitrarily small radii inside it: on each smaller sphere
the function dominates the means of a continuous minorant, and these integrate in polar
coordinates to its ball average. -/
private theorem ballMean_le_of_frequently_ballMean_le (hr : 0 < r)
    (hs : LowerSemicontinuousOn s (closedBall x r)) (hbot : ∀ y ∈ ball x r, s y ≠ ⊥)
    (hmean : ∀ y ∈ ball x r, ∃ᶠ t in 𝓝[>] 0, ballMean s y t μ ≤ s y) :
    ballMean s x r μ ≤ s x := by
  refine ballMean_le fun φ hφ ↦ ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the ball is the single point `x`.
    rw [setAverage_congr_fun measurableSet_ball (g := fun _ ↦ φ x)
      (ae_of_all _ fun y _ ↦ congrArg φ (Subsingleton.elim y x)),
      setAverage_const (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne]
    exact hφ x (mem_closedBall_self hr.le)
  obtain htop | hne := eq_or_ne (s x) ⊤
  · exact htop ▸ le_top
  have hc : s x = ((s x).toReal : EReal) :=
    (EReal.coe_toReal hne (hbot x (mem_ball_self hr))).symm
  rw [hc, EReal.coe_le_coe_iff]
  -- The sphere form of the inequality at every smaller radius.
  have hsphere : ∀ ρ ∈ Ioo 0 r, ∫ θ : sphere (0 : E) 1, φ (ρ • (θ : E) + x) ∂μ.toSphere ≤
      μ.toSphere.real univ * (s x).toReal := by
    intro ρ hρ
    have hρr : ball x ρ ⊆ ball x r := ball_subset_ball hρ.2.le
    have h := average_toSphere_le_of_frequently_ballMean_le (μ := μ) hρ.1
      (hs.mono (closedBall_subset_closedBall hρ.2.le)) (fun y hy ↦ hbot y (hρr hy))
      (fun y hy ↦ hmean y (hρr hy)) φ.continuous.continuousOn
      fun y hy ↦ hφ y (closedBall_subset_closedBall hρ.2.le (sphere_subset_closedBall hy))
    rw [hc, EReal.coe_le_coe_iff, average_eq, smul_eq_mul,
      inv_mul_le_iff₀ μ.toSphere_real_univ_pos] at h
    simpa only [add_comm] using h
  -- Integrate in polar coordinates.
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (measureReal_ball_pos μ x hr),
    Measure.addHaar_real_ball_center, setIntegral_ball_eq_setIntegral_ball_zero_add]
  exact setIntegral_ball_zero_le_mul_of_forall_integral_toSphere_le
    (Continuous.continuousOn (by fun_prop)) hsphere

/-- **Superharmonicity is a local property.** A lower semicontinuous function, never `⊥`
and finite somewhere on each connected component, that dominates its ball means along
arbitrarily small radii at every interior point is superharmonic: it dominates its means over
every closed ball in the domain. This is Demailly's Theorem-Definition 4.12, d) ⇒ b), for `-s`. -/
theorem isSuperharmonicOn_of_frequently_ballMean_le (hs : LowerSemicontinuousOn s Ω)
    (hbot : ∀ x ∈ Ω, s x ≠ ⊥)
    (hmean : ∀ x ∈ interior Ω, ∃ᶠ r in 𝓝[>] 0, ballMean s x r μ ≤ s x)
    (hfin : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, s y ≠ ⊤) :
    IsSuperharmonicOn s Ω μ where
  lowerSemicontinuousOn := hs
  ne_bot := hbot
  exists_ne_top := hfin
  ballMean_le _ _ hr hsub := ballMean_le_of_frequently_ballMean_le hr (hs.mono hsub)
    (fun y hy ↦ hbot y (hsub (ball_subset_closedBall hy)))
    (fun y hy ↦ hmean y (interior_maximal (ball_subset_closedBall.trans hsub) isOpen_ball hy))

/-- On an open set, superharmonicity is the super-mean-value inequality along arbitrarily small
radii at every point, together with lower semicontinuity, the exclusion of `⊥` and finiteness
somewhere on each connected component. -/
theorem isSuperharmonicOn_iff_frequently_ballMean_le (hΩ : IsOpen Ω) :
    IsSuperharmonicOn s Ω μ ↔ LowerSemicontinuousOn s Ω ∧ (∀ x ∈ Ω, s x ≠ ⊥) ∧
      (∀ x ∈ Ω, ∃ᶠ r in 𝓝[>] 0, ballMean s x r μ ≤ s x) ∧
      ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, s y ≠ ⊤ :=
  ⟨fun hs ↦ ⟨hs.lowerSemicontinuousOn, hs.ne_bot,
    fun _ hx ↦ (hs.eventually_ballMean_le (hΩ.mem_nhds hx)).frequently, hs.exists_ne_top⟩,
    fun ⟨hs, hbot, hmean, hfin⟩ ↦ isSuperharmonicOn_of_frequently_ballMean_le hs hbot
      (fun x hx ↦ hmean x (interior_subset hx)) hfin⟩

/-- **The super-mean-value inequality on spheres.** A superharmonic function dominates the mean
over the sphere `sphere x r`, parametrized by the unit sphere, of every function continuous on
that sphere and below it there, whenever `closedBall x r` lies in the domain. -/
theorem IsSuperharmonicOn.average_toSphere_le [Nontrivial E] (hs : IsSuperharmonicOn s Ω μ)
    (hr : 0 < r) (hsub : closedBall x r ⊆ Ω) {φ : E → ℝ} (hφ : ContinuousOn φ (sphere x r))
    (hφs : ∀ y ∈ sphere x r, (φ y : EReal) ≤ s y) :
    ((⨍ θ : sphere (0 : E) 1, φ (x + r • (θ : E)) ∂μ.toSphere : ℝ) : EReal) ≤ s x :=
  average_toSphere_le_of_frequently_ballMean_le hr (hs.lowerSemicontinuousOn.mono hsub)
    (fun y hy ↦ hs.ne_bot y (hsub (ball_subset_closedBall hy)))
    (fun _ hy ↦ (hs.eventually_ballMean_le (mem_of_superset (isOpen_ball.mem_nhds hy)
      (ball_subset_closedBall.trans hsub))).frequently) hφ hφs

end Local

section Agreement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u w : E → ℝ} {U : Set E} {x y : E} {r t : ℝ}

/-- For a function continuous on the closed ball, the extended super-mean-value inequality is the
sub-mean-value inequality for its negative. -/
private theorem ballMean_coe_le_iff_neg_le_setAverage (hw : ContinuousOn w (closedBall y t)) :
    ballMean (fun z ↦ (w z : EReal)) y t ≤ w y ↔ (-w) y ≤ ⨍ z in ball y t, (-w) z := by
  rw [hw.ballMean_coe_eq_setAverage, EReal.coe_le_coe_iff]
  simp only [Pi.neg_apply, average_fun_neg, neg_le_neg_iff]

/-- A continuous function whose negative is subharmonic on an open set dominates its extended
ball means along arbitrarily small radii there. -/
private theorem frequently_ballMean_coe_le_of_subharmonicOn_neg (hU : IsOpen U)
    (hw : ContinuousOn w U) (hu : SubharmonicOn (-w) U) :
    ∀ y ∈ U, ∃ᶠ t in 𝓝[>] 0, ballMean (fun z ↦ (w z : EReal)) y t ≤ w y := by
  intro y hy
  refine ((hu.frequently_le_setAverage y hy).and_eventually (nhdsWithin_le_nhds
    (eventually_closedBall_subset (hU.mem_nhds hy)))).mono ?_
  rintro t ⟨ht, hsub⟩
  exact (ballMean_coe_le_iff_neg_le_setAverage (hw.mono hsub)).2 ht

/-- **Agreement with continuous subharmonic functions.** On an open set, a continuous real
function is superharmonic, as an extended-real function, exactly when its negative is
`TauCeti.SubharmonicOn`. -/
theorem isSuperharmonicOn_coe_iff_subharmonicOn_neg (hU : IsOpen U) (hw : ContinuousOn w U) :
    IsSuperharmonicOn (fun x ↦ (w x : EReal)) U ↔ SubharmonicOn (-w) U := by
  refine ⟨fun hs ↦ ⟨hw.neg, fun y hy ↦ ?_⟩, fun hu ↦ isSuperharmonicOn_of_frequently_ballMean_le
    (continuous_coe_real_ereal.comp_continuousOn hw).lowerSemicontinuousOn
    (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun y hy ↦ frequently_ballMean_coe_le_of_subharmonicOn_neg hU hw hu y (interior_subset hy))
    fun y hy ↦ ⟨y, mem_connectedComponentIn hy, EReal.coe_ne_top _⟩⟩
  refine (((hs.eventually_ballMean_le (hU.mem_nhds hy)).and (nhdsWithin_le_nhds
    (eventually_closedBall_subset (hU.mem_nhds hy)))).mono ?_).frequently
  rintro t ⟨ht, hsub⟩
  exact (ballMean_coe_le_iff_neg_le_setAverage (hw.mono hsub)).1 ht

/-- **The sub-mean-value inequality on every ball.** A continuous subharmonic function lies
below its average over every ball whose closure lies in its domain, although the definition of
`TauCeti.SubharmonicOn` only asks for arbitrarily small radii. -/
theorem SubharmonicOn.le_setAverage_ball (hu : SubharmonicOn u U) (hr : 0 < r)
    (hsub : closedBall x r ⊆ U) : u x ≤ ⨍ y in ball x r, u y := by
  have hc : ContinuousOn (-u) (closedBall x r) := hu.continuousOn.neg.mono hsub
  have hball : SubharmonicOn (-(-u)) (ball x r) := by
    rw [neg_neg]
    exact hu.mono (ball_subset_closedBall.trans hsub)
  have h := ballMean_le_of_frequently_ballMean_le (μ := volume) (s := fun y ↦ ((-u) y : EReal)) hr
    (continuous_coe_real_ereal.comp_continuousOn hc).lowerSemicontinuousOn
    (fun _ _ ↦ EReal.coe_ne_bot _) (frequently_ballMean_coe_le_of_subharmonicOn_neg isOpen_ball
      (hc.mono ball_subset_closedBall) hball)
  simpa only [neg_neg] using (ballMean_coe_le_iff_neg_le_setAverage hc).1 h

end Agreement

section Connectedness

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}

/-- The strong minimum principle characterizes preconnected open sets: an open set is
preconnected exactly when every superharmonic function on it that attains its minimum is
constant there. -/
theorem _root_.IsOpen.isPreconnected_iff_forall_isSuperharmonicOn_isMinOn_eqOn_const
    (hΩ : IsOpen Ω) :
    IsPreconnected Ω ↔ ∀ s : E → EReal, IsSuperharmonicOn s Ω μ → ∀ a ∈ Ω,
      IsMinOn s Ω a → EqOn s (Function.const E (s a)) Ω := by
  refine ⟨fun hconn s hs a ha hmin ↦ hs.eqOn_const_of_isMinOn hΩ hconn ha hmin, fun h ↦ ?_⟩
  by_contra hnot
  -- The indicator of one of two separating open sets is locally constant, hence harmonic, and
  -- attains its minimum without being constant. On two disjoint balls it is `0` on one and `1`
  -- on the other.
  obtain ⟨u, v, hu, hv, ⟨a, hau⟩, ⟨b, hbv⟩, huv, rfl⟩ := hΩ.not_isPreconnected_iff.1 hnot
  let f : E → ℝ := v.indicator fun _ ↦ 1
  have hs : IsSuperharmonicOn (fun x ↦ (f x : EReal)) (u ∪ v) μ :=
    (harmonicOnNhd_indicator_const hu hv huv 1).isSuperharmonicOn
  have hfa : f a = 0 := by simp [f, disjoint_left.1 huv hau]
  have hmin : IsMinOn (fun x ↦ (f x : EReal)) (u ∪ v) a := fun x _ ↦
    EReal.coe_le_coe_iff.2 (hfa ▸ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hb := h _ hs a (.inl hau) hmin (.inr hbv)
  simp [f, hbv, hfa] at hb

end Connectedness

end TauCeti
