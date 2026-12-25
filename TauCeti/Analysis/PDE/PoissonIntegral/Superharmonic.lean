/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.PDE.PoissonIntegral.Rescaled
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Lebesgue.CompactlySupported

/-!
# The Poisson inequality and the Poisson remainder for superharmonic functions on balls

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
comparison principle `TauCeti.IsSuperharmonicOn.coe_le_of_harmonicOnNhd` gives `P[g] ≤ s` in
the ball. A real lower bound `c` of `s` on the compact sphere exists
by lower semicontinuity, and the positive part of `s - c` on `S` is the increasing limit of
continuous functions; monotone convergence then bounds the lower integral of `K(x, ·)(s - c)⁺`
by `(s(x) - c)⁺`. This lower-integral form needs no integrability and holds even where `s`
has a pole. Since `K(x, ·)` is bounded below by a positive constant on `S`, it gives
integrability of `s` on `S` whenever `s(x)` is finite.

The results carry over to a ball `B(c, R)` of any centre and radius, with the Poisson integral
`P_{c,R} = TauCeti.rescaledBallPoissonIntegral c R` and the boundary values `θ ↦ s(c + R • θ)`
parametrized by the unit sphere: superharmonicity is invariant under the homothety
`y ↦ c + R • y` (`TauCeti.IsSuperharmonicOn.comp_add_smul`), which maps the closed unit ball onto
`closedBall c R`, and `P_{c,R}[g](x)` is by definition the unit-ball Poisson integral of
`θ ↦ g(c + R • θ)` at `R⁻¹ • (x - c)`.

On any ball `ball c R`, the Poisson integral `P_{c,R}[g]` of any boundary data is harmonic, so the
Poisson remainder `s - P_{c,R}[s]` is again superharmonic there. In the subharmonic sign, for an
upper semicontinuous subharmonic `u` (`TauCeti.ESubharmonicOn`), this is the superharmonic function
`P_{c,R}[u] - u`. In the Riesz representation `u = P_{c,R}[u] - ∫ G_{c,R}(·, y) dμ_u(y)` it is the
Green potential of the Riesz measure, and its superharmonicity lets an identity between
superharmonic functions proved almost everywhere pass to every point
(`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`).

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
* `TauCeti.IsSuperharmonicOn.rescaledBallPoissonIntegral_le_of_continuousOn`,
  `TauCeti.IsSuperharmonicOn.ae_ne_top_sphere_comp_add_smul`,
  `TauCeti.IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul`,
  `TauCeti.IsSuperharmonicOn.rescaledBallPoissonIntegral_le` and
  `TauCeti.IsSuperharmonicOn.average_sphere_comp_add_smul_toReal_le`: the same statements on
  `ball c R`.
* `TauCeti.IsSuperharmonicOn.ae_ne_top_sphere_comp_add_smul_of_isOpen` and
  `TauCeti.IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul_of_isOpen`: on an open set
  containing `closedBall c R`, the boundary values are finite almost everywhere and integrable,
  with no point of finiteness assumed.
* `TauCeti.IsSuperharmonicOn.sub_rescaledBallPoissonIntegral`: `s - P_{c,R}[g]` is
  superharmonic on `ball c R` for any boundary data `g`, in particular the Poisson remainder
  `s - P_{c,R}[s]`.
* `TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub_of_ball_subset`: for
  `u` upper semicontinuous subharmonic on an open set containing `ball c R`, `P_{c,R}[g] - u` is
  superharmonic on `ball c R`, in particular the Poisson remainder `P_{c,R}[u] - u`. For `u`
  subharmonic on the ball itself and `g` its boundary values this is
  `TauCeti.ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4: the Poisson-integral
  form of the mean-value inequality in Theorem-Definition 4.12, integrability in Theorem 4.17, and
  the Riesz representation in Proposition 4.22.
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
  exact hs.coe_le_of_harmonicOnNhd hΩ hu huc (fun y hy ↦ hug ⟨y, hy⟩ ▸ hgs ⟨y, hy⟩) x hx

/-- On the unit sphere, a superharmonic function has a real lower bound. -/
private theorem IsSuperharmonicOn.exists_coe_le_sphere (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall 0 1 ⊆ Ω) :
    ∃ c : ℝ, ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (c : EReal) ≤ s y :=
  (hs.exists_forall_coe_le (isCompact_sphere 0 1) (sphere_subset_closedBall.trans hΩ)).imp
    fun _ hc y ↦ hc y y.property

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
  have hK := ENNReal.measurable_ofReal.comp
    (continuous_ballPoissonKernel_on_sphere (n := n) x).measurable
  have hlsc := hs.lowerSemicontinuous_toENNReal_sub (sphere_subset_closedBall.trans hΩ) c
  -- Against the density `K(x, ·)`, the lower integral of the lower semicontinuous `(s - c)⁺` is
  -- the supremum over the compactly supported continuous `g ≤ (s - c)⁺`.
  have hwd (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ y, f y ∂(volume.toSphere.withDensity fun y ↦ ENNReal.ofReal (ballPoissonKernel n x y)) =
        ∫⁻ y, ENNReal.ofReal (ballPoissonKernel n x y) * f y ∂volume.toSphere :=
    lintegral_withDensity_eq_lintegral_mul _ hK hf
  rw [← hwd _ hlsc.measurable, hlsc.lintegral_eq_iSup_lintegral_compactlySupported]
  refine iSup₂_le fun g hgk ↦ ?_
  rw [hwd (fun y ↦ (g y : ℝ≥0∞)) (map_continuous g).measurable.coe_nnreal_ennreal]
  have hgc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (g y : ℝ) :=
    NNReal.continuous_coe.comp (map_continuous g)
  have hgi : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (g y : ℝ))
      volume.toSphere :=
    hgc.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- The Poisson integral of the continuous minorant `c + g` lies below `s`.
  have hP := hs.ballPoissonIntegral_le_of_continuous hn hΩ (continuous_const.add hgc)
    (fun y ↦ EReal.coe_add_le_of_le_toENNReal_sub (hc y) (hgk y)) hx
  have hPc : ballPoissonIntegral (fun y ↦ c + (g y : ℝ)) x - c =
      ∫ y, ballPoissonKernel n x y * (g y : ℝ) ∂volume.toSphere := by
    rw [ballPoissonIntegral_sub_const hn (g := fun y ↦ c + (g y : ℝ))
      ((integrable_const c).add hgi) hxn c]
    simp only [add_sub_cancel_left]
  have hlint : ∫⁻ y, ENNReal.ofReal (ballPoissonKernel n x y) * (g y : ℝ≥0∞) ∂volume.toSphere =
      ENNReal.ofReal (ballPoissonIntegral (fun y ↦ c + (g y : ℝ)) x - c) := by
    rw [hPc, ofReal_integral_eq_lintegral_ofReal (integrable_ballPoissonKernel_mul hgi)
      (.of_forall fun y ↦ mul_nonneg (ballPoissonKernel_pos_on_sphere x hxn y).le
        (g y).coe_nonneg)]
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (ballPoissonKernel_pos_on_sphere x hxn y).le,
      ENNReal.ofReal_coe_nnreal]
  rw [hlint, ← EReal.real_coe_toENNReal, EReal.coe_sub]
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hP le_rfl)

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
    (hs.lowerSemicontinuous_toENNReal_sub (sphere_subset_closedBall.trans hΩ) c).measurable
  have hbound : ENNReal.ofReal (ballPoissonKernel n x₀ y₀) *
      ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (s y - c).toENNReal ∂volume.toSphere ≤
      (s x₀ - c).toENNReal := by
    rw [← lintegral_const_mul _ hmeas]
    refine (lintegral_mono fun y ↦ ?_).trans
      (hs.lintegral_ballPoissonKernel_mul_toENNReal_sub_le hn hΩ hc hx₀)
    gcongr
    exact hmin (mem_univ y)
  refine fun h ↦ (hbound.trans_lt (EReal.toENNReal_sub_coe_lt_top hfin c)).ne ?_
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']

/-- **A superharmonic function is finite almost everywhere on the sphere.** If `s` is
superharmonic on a set containing the closed unit ball of `ℝⁿ`, `n ≠ 0`, and finite at some point
of the open ball, then `s` is finite almost everywhere on the unit sphere. -/
theorem IsSuperharmonicOn.ae_ne_top_sphere (hn : n ≠ 0) (hs : IsSuperharmonicOn s Ω)
    (hΩ : closedBall 0 1 ⊆ Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ball 0 1)
    (hfin : s x₀ ≠ ⊤) :
    ∀ᵐ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere, s y ≠ ⊤ := by
  obtain ⟨c, hc⟩ := hs.exists_coe_le_sphere hΩ
  have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (s y - c).toENNReal :=
    (hs.lowerSemicontinuous_toENNReal_sub (sphere_subset_closedBall.trans hΩ) c).measurable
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
  obtain ⟨c, hc⟩ := hs.exists_coe_le_sphere hΩ
  have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (s y - c).toENNReal :=
    (hs.lowerSemicontinuous_toENNReal_sub (sphere_subset_closedBall.trans hΩ) c).measurable
  refine ((integrable_const c).add (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable
    (hs.lintegral_toENNReal_sub_ne_top hn hΩ hc hx₀ hfin))).congr ?_
  filter_upwards [hs.ae_ne_top_sphere hn hΩ hx₀ hfin] with y hy
  exact (EReal.toReal_eq_add_toReal_toENNReal_sub (hc y) hy).symm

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
  obtain ⟨c, hc⟩ := hs.exists_coe_le_sphere hΩ
  -- The constant `c` is a continuous minorant on the sphere, so `c ≤ s x`.
  have hcx : (c : EReal) ≤ s x := by
    simpa [ballPoissonIntegral_const hn hxn] using
      hs.ballPoissonIntegral_le_of_continuous hn hΩ continuous_const hc hx
  have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ENNReal.ofReal (ballPoissonKernel n x y) * (s y - c).toENNReal :=
    (ENNReal.measurable_ofReal.comp (continuous_ballPoissonKernel_on_sphere x).measurable).mul
      (hs.lowerSemicontinuous_toENNReal_sub (sphere_subset_closedBall.trans hΩ) c).measurable
  have hae := hs.ae_ne_top_sphere hn hΩ hx htop
  have hL := hs.lintegral_ballPoissonKernel_mul_toENNReal_sub_le hn hΩ hc hx
  -- In the ball, `P[s] - c` is the integral of `K(x, ·) (s - c)⁺`, bounded by `(s x - c)⁺`.
  have hP : ballPoissonIntegral (fun y ↦ (s y).toReal) x - c =
      (∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (ballPoissonKernel n x y) *
        (s y - c).toENNReal ∂volume.toSphere).toReal := by
    rw [ballPoissonIntegral_sub_const hn (hs.integrable_toReal_sphere hn hΩ hx htop) hxn,
      ← integral_toReal hmeas.aemeasurable (hae.mono fun y hy ↦
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (EReal.toENNReal_sub_coe_lt_top hy c))]
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ballPoissonKernel_pos_on_sphere x hxn y).le,
      EReal.toReal_eq_add_toReal_toENNReal_sub (hc y) hy, add_sub_cancel_left]
  have hle := ENNReal.toReal_mono (EReal.toENNReal_sub_coe_lt_top htop c).ne hL
  rw [← hP] at hle
  have hsx := EReal.toReal_eq_add_toReal_toENNReal_sub hcx htop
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

/-! ### Balls of any centre and radius -/

section Rescaled

variable {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}

/-- In the coordinates `y = c + R • θ` of `ball c R`, a superharmonic function is superharmonic on
a neighbourhood of the closed unit ball. -/
private theorem IsSuperharmonicOn.comp_add_smul_closedBall (hs : IsSuperharmonicOn s Ω)
    (hR : 0 < R) (hΩ : closedBall c R ⊆ Ω) :
    IsSuperharmonicOn (fun y ↦ s (c + R • y)) ((fun y ↦ c + R • y) ⁻¹' Ω) ∧
      closedBall 0 1 ⊆ (fun y ↦ c + R • y) ⁻¹' Ω :=
  ⟨hs.comp_add_smul c hR.ne', fun _ hy ↦
    hΩ (by simpa only [mul_one] using add_smul_mem_closedBall (c := c) hR.le hy)⟩

/-- **Superharmonic functions dominate Poisson integrals of continuous minorants on `ball c R`.**
If `s` is superharmonic on a set containing `closedBall c R` in `ℝⁿ`, `n ≠ 0`, and `g` is
continuous on `sphere c R` with `g ≤ s` there, then the Poisson integral of `g` over `ball c R` is
at most `s` in the open ball. -/
theorem IsSuperharmonicOn.rescaledBallPoissonIntegral_le_of_continuousOn (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall c R ⊆ Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (sphere c R))
    (hgs : ∀ y ∈ sphere c R, (g y : EReal) ≤ s y) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball c R) :
    (rescaledBallPoissonIntegral c R g x : EReal) ≤ s x := by
  have hR : 0 < R := pos_of_mem_ball hx
  obtain ⟨ht, hΩ'⟩ := hs.comp_add_smul_closedBall hR hΩ
  have hmem (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : c + R • (θ : _) ∈ sphere c R :=
    add_smul_mem_sphere_one hR.le θ.property
  have h := ht.ballPoissonIntegral_le_of_continuous hn hΩ'
    (hg.comp_continuous (by fun_prop) hmem) (fun θ ↦ hgs _ (hmem θ))
    (inv_smul_sub_mem_ball_zero_one hx)
  rw [smul_inv_smul₀ hR.ne', add_sub_cancel] at h
  rw [rescaledBallPoissonIntegral_def]
  exact h

/-- **A superharmonic function is finite almost everywhere on `sphere c R`.** If `s` is
superharmonic on a set containing `closedBall c R` in `ℝⁿ`, `n ≠ 0`, and finite at some point of
`ball c R`, then `s (c + R • θ)` is finite for almost every `θ` in the unit sphere. -/
theorem IsSuperharmonicOn.ae_ne_top_sphere_comp_add_smul (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall c R ⊆ Ω) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ ball c R) (hfin : s x₀ ≠ ⊤) :
    ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere, s (c + R • (θ : _)) ≠ ⊤ := by
  have hR : 0 < R := pos_of_mem_ball hx₀
  obtain ⟨ht, hΩ'⟩ := hs.comp_add_smul_closedBall hR hΩ
  exact ht.ae_ne_top_sphere hn hΩ' (inv_smul_sub_mem_ball_zero_one hx₀)
    (by rwa [smul_inv_smul₀ hR.ne', add_sub_cancel])

/-- **A superharmonic function is integrable on `sphere c R`.** If `s` is superharmonic on a set
containing `closedBall c R` in `ℝⁿ`, `n ≠ 0`, and finite at some point of `ball c R`, then
`θ ↦ s (c + R • θ)` is integrable on the unit sphere. These are the boundary data of the Poisson
integral `TauCeti.rescaledBallPoissonIntegral c R`. -/
theorem IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall c R ⊆ Ω) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ ball c R) (hfin : s x₀ ≠ ⊤) :
    Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (s (c + R • (θ : _))).toReal)
      volume.toSphere := by
  have hR : 0 < R := pos_of_mem_ball hx₀
  obtain ⟨ht, hΩ'⟩ := hs.comp_add_smul_closedBall hR hΩ
  exact ht.integrable_toReal_sphere hn hΩ' (inv_smul_sub_mem_ball_zero_one hx₀)
    (by rwa [smul_inv_smul₀ hR.ne', add_sub_cancel])

/-- A superharmonic function on an open set containing `closedBall c R`, `0 < R`, is finite at
some point of `ball c R`, since it is finite almost everywhere. -/
private theorem IsSuperharmonicOn.exists_mem_ball_ne_top (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) (hR : 0 < R) (hsub : closedBall c R ⊆ Ω) : ∃ x₀ ∈ ball c R, s x₀ ≠ ⊤ :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_ball.measure_ne_zero volume ⟨c, mem_ball_self hR⟩)
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub) (hs.ae_ne_top hΩ))

/-- **A superharmonic function is finite almost everywhere on `sphere c R`.** If `s` is
superharmonic on an open set `Ω` of `ℝⁿ` containing `closedBall c R`, `0 < R`, then
`s (c + R • θ)` is finite for almost every `θ` in the unit sphere. Unlike
`TauCeti.IsSuperharmonicOn.ae_ne_top_sphere_comp_add_smul`, no point of finiteness is needed. -/
theorem IsSuperharmonicOn.ae_ne_top_sphere_comp_add_smul_of_isOpen
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) (hR : 0 < R) (hsub : closedBall c R ⊆ Ω) :
    ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere, s (c + R • (θ : _)) ≠ ⊤ := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- The unit sphere of `ℝ⁰` is empty.
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      Set.isEmpty_coe_sort.2 (sphere_eq_empty_of_subsingleton one_ne_zero)
    exact .of_forall isEmptyElim
  obtain ⟨x₀, hx₀, hfin⟩ := hs.exists_mem_ball_ne_top hΩ hR hsub
  exact hs.ae_ne_top_sphere_comp_add_smul hn hsub hx₀ hfin

/-- **A superharmonic function is integrable on `sphere c R`.** If `s` is superharmonic on an
open set `Ω` of `ℝⁿ` containing `closedBall c R`, `0 < R`, then `θ ↦ s (c + R • θ)` is
integrable on the unit sphere. Unlike
`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul`, no point of finiteness is
needed. -/
theorem IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul_of_isOpen
    (hs : IsSuperharmonicOn s Ω) (hΩ : IsOpen Ω) (hR : 0 < R) (hsub : closedBall c R ⊆ Ω) :
    Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (s (c + R • (θ : _))).toReal)
      volume.toSphere := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- The unit sphere of `ℝ⁰` is empty.
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      Set.isEmpty_coe_sort.2 (sphere_eq_empty_of_subsingleton one_ne_zero)
    exact .of_isEmpty
  obtain ⟨x₀, hx₀, hfin⟩ := hs.exists_mem_ball_ne_top hΩ hR hsub
  exact hs.integrable_toReal_sphere_comp_add_smul hn hsub hx₀ hfin

/-- **The Poisson inequality on `ball c R`.** A function `s` superharmonic on a set containing
`closedBall c R` in `ℝⁿ`, `n ≠ 0`, dominates in `ball c R` the Poisson integral of its values on
`sphere c R`. Where `s` is finite these values are integrable on the sphere
(`TauCeti.IsSuperharmonicOn.integrable_toReal_sphere_comp_add_smul`); where `s` is `⊤` the
inequality is trivial. -/
theorem IsSuperharmonicOn.rescaledBallPoissonIntegral_le (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hΩ : closedBall c R ⊆ Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball c R) :
    (rescaledBallPoissonIntegral c R (fun y ↦ (s y).toReal) x : EReal) ≤ s x := by
  have hR : 0 < R := pos_of_mem_ball hx
  obtain ⟨ht, hΩ'⟩ := hs.comp_add_smul_closedBall hR hΩ
  have h := ht.ballPoissonIntegral_le hn hΩ' (inv_smul_sub_mem_ball_zero_one hx)
  rw [smul_inv_smul₀ hR.ne', add_sub_cancel] at h
  rw [rescaledBallPoissonIntegral_def]
  exact h

/-- **The super-mean-value inequality on `sphere c R`.** A function `s` superharmonic on a set
containing `closedBall c R` in `ℝⁿ`, `n ≠ 0`, `0 < R`, is at the centre at least its average over
`sphere c R`, parametrized by the unit sphere. This is the Poisson inequality at the centre. -/
theorem IsSuperharmonicOn.average_sphere_comp_add_smul_toReal_le (hn : n ≠ 0)
    (hs : IsSuperharmonicOn s Ω) (hR : 0 < R) (hΩ : closedBall c R ⊆ Ω) :
    ((⨍ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (s (c + R • (θ : _))).toReal
        ∂volume.toSphere : ℝ) : EReal) ≤ s c := by
  obtain ⟨ht, hΩ'⟩ := hs.comp_add_smul_closedBall hR hΩ
  simpa using ht.average_sphere_toReal_le hn hΩ'

end Rescaled

/-! ### The Poisson remainder on a ball -/

/-- **The Poisson remainder of a superharmonic function is superharmonic.** If `s` is
superharmonic on an open set containing the ball `ball c R` of `ℝⁿ`, then `s` minus the Poisson
integral of `ball c R` of any boundary data `g` is superharmonic on `ball c R`. The Poisson
remainder `s - P_{c,R}[s]` is the case `g = fun y ↦ (s y).toReal`. -/
theorem IsSuperharmonicOn.sub_rescaledBallPoissonIntegral (hs : IsSuperharmonicOn s Ω)
    (hΩ : IsOpen Ω) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hsub : ball c R ⊆ Ω)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSuperharmonicOn (fun x ↦ s x - rescaledBallPoissonIntegral c R g x) (ball c R) := by
  refine (hs.mono hΩ isOpen_ball hsub).sub_harmonicOnNhd ?_
  rcases lt_or_ge R 0 with hR | hR
  · rw [ball_eq_empty.2 hR.le]
    exact fun _ hx ↦ hx.elim
  · exact (harmonicOnNhd_rescaledBallPoissonIntegral c hR _).mono
      sphere_disjoint_ball.symm.subset_compl_right

/-- **The Poisson remainder of a subharmonic function is superharmonic.** Let `u` be upper
semicontinuous subharmonic on an open set `U` containing the ball `ball c R` of `ℝⁿ`, and finite
somewhere on each connected component of `U`. Then the Poisson integral of `ball c R` of any
boundary data `g`, minus `u`, is superharmonic on `ball c R`. The Poisson remainder
`P_{c,R}[u] - u` is the case `g = fun y ↦ (u y).toReal`. -/
theorem ESubharmonicOn.isSuperharmonicOn_rescaledBallPoissonIntegral_sub_of_ball_subset
    {u : EuclideanSpace ℝ (Fin n) → EReal} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hsub : ball c R ⊆ U) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSuperharmonicOn (fun x ↦ (rescaledBallPoissonIntegral c R g x : EReal) - u x)
      (ball c R) := by
  refine ((hu.isSuperharmonicOn_neg hfin).sub_rescaledBallPoissonIntegral hU hsub
    ((-1 : ℝ) • g)).congr fun x _ ↦ ?_
  simp only [rescaledBallPoissonIntegral_smul]
  simp [sub_eq_add_neg, add_comm]

end TauCeti
