/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Greenian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Green potentials of a ball are superharmonic

Let `B = B(c, R)` be a ball of `ℝⁿ` and `G = TauCeti.greenFunction B` its Green function, valued in
`[0, ⊤]`: off the diagonal it is the Green kernel `TauCeti.rescaledBallGreenKernel n c R` of the
ball (`TauCeti.greenFunction_ball`), and on the diagonal it is `⊤`
(`TauCeti.greenFunction_ball_self`). For a measure `ν` finite on `B`, the **Green potential**
of `ν` is

`x ↦ ∫_B G(x, y) dν(y)`.

For `n ≥ 3` this file shows that the Green potential is superharmonic on `B`
(`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball`), in the extended-real sense of
`TauCeti.IsSuperharmonicOn`; for `ν` a Dirac mass this says that the Green function with a fixed
pole is superharmonic (`TauCeti.isSuperharmonicOn_greenFunction_ball`). The potential is
integrable on `B` (`TauCeti.setLIntegral_setLIntegral_greenFunction_ball_lt_top`), and at almost
every point of `B` it is the real-valued potential `∫_B G(x, y) dν(y)` built from the Green kernel
(`TauCeti.ae_setLIntegral_greenFunction_ball_eq_ofReal_setIntegral`), which takes a finite value
on the diagonal instead of `⊤`.

This is what upgrades an almost-everywhere Riesz representation `s = P[s] + ∫_B G(·, y) dν(y)` of
a superharmonic function `s` with Riesz measure `ν` to an identity at every point of `B`: both
sides are superharmonic, and superharmonic functions equal almost everywhere are equal
(`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`).

## The argument

On `B` the Green function with pole `x` is `Φ(x - y) - φ(x, y)`, with `Φ` the fundamental solution
`TauCeti.fundamentalSolution n`, which is `⊤` at the origin, and `φ(x, ·)` the harmonic corrector of
the ball. For `n ≥ 2` the fundamental solution is continuous as an `EReal`-valued function, so
`G(x, ·)` is continuous on `B` with values in `[0, ⊤]`
(`TauCeti.continuousOn_greenFunction_ball`), and Fatou's lemma makes the potential lower
semicontinuous. The super-mean-value inequality of `G(x, ·)` on a ball `B(z, r)` with closure in
`B` (`TauCeti.setLIntegral_ball_greenFunction_ball_le`) is that of the Newtonian kernel across
its pole (`TauCeti.setAverage_ball_newtonianKernel_sub_le`) together with the mean-value property
of the corrector; Tonelli's theorem passes it to the potential
(`TauCeti.setLIntegral_ball_setLIntegral_greenFunction_ball_le`). Integrability comes from the
bound `|G(x, y)| ≤ |Φ(x - y)| + C` (`TauCeti.exists_abs_rescaledBallGreenKernel_le`).

In dimension one the fundamental solution `-|x| / 2` is bounded near its pole, so the value `⊤`
of `TauCeti.greenFunction` on the diagonal is not lower semicontinuous there. The super-mean-value
inequalities, the integrability and the almost-everywhere identification need only `n ≠ 0, 2`.

## Main statements

* `TauCeti.continuousOn_greenFunction_ball`: for `n ≥ 3`, `y ↦ G(x, y)` is continuous on `B`.
* `TauCeti.setLIntegral_ball_greenFunction_ball_le` and
  `TauCeti.setLIntegral_ball_setLIntegral_greenFunction_ball_le`: the super-mean-value
  inequalities of the Green function and of Green potentials on balls.
* `TauCeti.setLIntegral_setLIntegral_greenFunction_ball_lt_top`: Green potentials are integrable
  on the ball.
* `TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball`: for `n ≥ 3`, Green potentials are
  superharmonic on the ball.
* `TauCeti.isSuperharmonicOn_greenFunction_ball`: for `n ≥ 3`, the Green function with a fixed
  pole is superharmonic on the ball.
* `TauCeti.ae_setLIntegral_greenFunction_ball_eq_ofReal_setIntegral`: almost everywhere on the
  ball the Green potential is the integral of the Green kernel.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Chapter 4 (Green functions and Green potentials).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Proposition 4.22
  (the Riesz representation on balls).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Filter Topology Set
open scoped ENNReal

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}

/-- The Green function of `B(c, R)` on the product of the ball with itself: `⊤` on the diagonal
and the Green kernel elsewhere. Unlike `TauCeti.greenFunction`, it is visibly jointly
measurable. -/
private def ballGreenFunctionAux (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  if x = y then ⊤ else ENNReal.ofReal (rescaledBallGreenKernel n c R x y)

private theorem measurable_ballGreenFunctionAux (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Measurable (Function.uncurry (ballGreenFunctionAux n c R)) := by
  unfold Function.uncurry ballGreenFunctionAux
  exact Measurable.ite measurableSet_diagonal measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_rescaledBallGreenKernel n c R))

private theorem greenFunction_ball_eq_ballGreenFunctionAux (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greenFunction (ball c R) x y = ballGreenFunctionAux n c R x y := by
  rw [ballGreenFunctionAux]
  split_ifs with h
  · subst h
    exact greenFunction_ball_self hn hn0 hx
  · exact greenFunction_ball hn hx hy h

/-- **The Green function of a ball is continuous in the ball.** For `n ≥ 3` and a pole `x` in
`B(c, R)`, the function `y ↦ G_{B(c,R)}(x, y)` is continuous on `B(c, R)` with values in
`[0, ⊤]`; in particular it tends to `⊤ = G_{B(c,R)}(x, x)` at the pole. -/
theorem continuousOn_greenFunction_ball (hn : 3 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball c R) : ContinuousOn (greenFunction (ball c R) x) (ball c R) := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  have hΦ : ContinuousAt (fun y ↦ fundamentalSolution n (x - y)) y₀ :=
    ((continuous_fundamentalSolution (by omega)).comp
      (continuous_const.sub continuous_id)).continuousAt
  have hφ : ContinuousAt (fun y ↦ ((-rescaledBallGreenCorrector n c R x y : ℝ) : EReal)) y₀ :=
    continuous_coe_real_ereal.continuousAt.comp
      ((harmonicOnNhd_rescaledBallGreenCorrector (mem_ball_iff_norm.1 hx).le y₀
        hy₀).1.continuousAt.neg)
  refine ((EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
    (hΦ.prodMk hφ)).ereal_toENNReal.congr ?_
  -- On the ball, `G(x, y) = (Φ(x - y) - φ(x, y))⁺`.
  filter_upwards [isOpen_ball.mem_nhds hy₀] with y hy
  simp only [Function.comp_apply]
  rw [greenFunction_def, greatestHarmonicMinorant_ball (by omega) (by omega) hx hy,
    EReal.coe_neg, ← sub_eq_add_neg]

/-- The Green kernel of `B(c, R)` with a pole `x` in the closed ball is integrable on every ball
`B(z, r)` with closure in `B(c, R)`. -/
private theorem integrableOn_ball_rescaledBallGreenKernel {x z : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hx : ‖x - c‖ ≤ R) (hsub : closedBall z r ⊆ ball c R) :
    IntegrableOn (rescaledBallGreenKernel n c R x) (ball z r) := by
  have hφ : ContinuousOn (rescaledBallGreenCorrector n c R x) (closedBall z r) :=
    ((harmonicOnNhd_rescaledBallGreenCorrector hx).mono hsub).continuousOn
  exact (((integrableOn_ball_newtonianKernel_sub x z r).congr_fun
    (fun y _ ↦ newtonianKernel_sub_comm n x y) measurableSet_ball).sub
    ((hφ.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall)).congr_fun
    (fun y _ ↦ (rescaledBallGreenKernel_def c R x y).symm) measurableSet_ball

/-- **The super-mean-value inequality for the Green kernel of a ball.** For a pole `x` in the
closed ball `‖x - c‖ ≤ R` and a ball `B(z, r)` with closure in `B(c, R)` not centred at the pole,
`∫_{B(z, r)} G_{c,R}(x, y) dy ≤ |B(z, r)| G_{c,R}(x, z)`: the Newtonian kernel lies above its
averages across its pole, and the harmonic corrector is equal to them. -/
private theorem setIntegral_ball_rescaledBallGreenKernel_le {x z : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hx : ‖x - c‖ ≤ R) (hsub : closedBall z r ⊆ ball c R) (hxz : x ≠ z) (hr : 0 < r) :
    ∫ y in ball z r, rescaledBallGreenKernel n c R x y ≤
      volume.real (ball z r) * rescaledBallGreenKernel n c R x z := by
  have hφ : HarmonicOnNhd (rescaledBallGreenCorrector n c R x) (closedBall z r) :=
    (harmonicOnNhd_rescaledBallGreenCorrector hx).mono hsub
  have hΦi : IntegrableOn (fun y ↦ newtonianKernel n (y - x)) (ball z r) :=
    (integrableOn_ball_newtonianKernel_sub x z r).congr_fun
      (fun y _ ↦ newtonianKernel_sub_comm n x y) measurableSet_ball
  have hφi : IntegrableOn (rescaledBallGreenCorrector n c R x) (ball z r) :=
    (hφ.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hΦ := setAverage_ball_newtonianKernel_sub_le hxz hr
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (measureReal_ball_pos volume z hr),
    newtonianKernel_sub_comm n x z,
    setIntegral_congr_fun measurableSet_ball fun y _ ↦ newtonianKernel_sub_comm n x y] at hΦ
  rw [setIntegral_congr_fun measurableSet_ball fun y _ ↦ rescaledBallGreenKernel_def c R x y,
    integral_sub hΦi hφi, hφ.setIntegral_ball_eq, smul_eq_mul, rescaledBallGreenKernel_def,
    mul_sub]
  linarith

/-- **The super-mean-value inequality for the Green function of a ball.** Outside dimension two,
for a pole `x` in `B(c, R)` and a closed ball `closedBall z r ⊆ B(c, R)`,
`∫_{B(z, r)} G(x, y) dy ≤ |B(z, r)| G(x, z)`, with `G = TauCeti.greenFunction (ball c R)`. -/
theorem setLIntegral_ball_greenFunction_ball_le (hn : n ≠ 2) {x z : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hx : x ∈ ball c R) (hsub : closedBall z r ⊆ ball c R) :
    ∫⁻ y in ball z r, greenFunction (ball c R) x y ≤
      volume (ball z r) * greenFunction (ball c R) x z := by
  rcases eq_or_ne n 0 with rfl | hn0
  · -- In dimension zero every point is `z`.
    rw [setLIntegral_congr_fun (g := fun _ ↦ greenFunction (ball c R) x z) measurableSet_ball
      fun y _ ↦ by rw [Subsingleton.elim y z], setLIntegral_const, mul_comm]
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne x z with rfl | hxz
  · rw [greenFunction_ball_self hn hn0 hx, ENNReal.mul_top (measure_ball_pos volume x hr).ne']
    exact le_top
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have hxc : ‖x - c‖ ≤ R := (mem_ball_iff_norm.1 hx).le
  -- Off the pole the Green function is the Green kernel, which is positive in the ball.
  have hK : ∀ᵐ y ∂volume.restrict (ball z r),
      greenFunction (ball c R) x y = ENNReal.ofReal (rescaledBallGreenKernel n c R x y) ∧
        0 ≤ rescaledBallGreenKernel n c R x y := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)] with y hyx hy
    have hxy : x ≠ y := fun h ↦ hyx (h ▸ rfl)
    have hyB := hsub (ball_subset_closedBall hy)
    exact ⟨greenFunction_ball hn hx hyB hxy, (rescaledBallGreenKernel_pos hn
      (mem_ball_iff_norm.1 hx) (mem_ball_iff_norm.1 hyB) hxy.symm).le⟩
  calc ∫⁻ y in ball z r, greenFunction (ball c R) x y
      = ∫⁻ y in ball z r, ENNReal.ofReal (rescaledBallGreenKernel n c R x y) :=
        lintegral_congr_ae (hK.mono fun y hy ↦ hy.1)
    _ = ENNReal.ofReal (∫ y in ball z r, rescaledBallGreenKernel n c R x y) :=
        (ofReal_integral_eq_lintegral_ofReal (integrableOn_ball_rescaledBallGreenKernel hxc hsub)
          (hK.mono fun y hy ↦ hy.2)).symm
    _ ≤ ENNReal.ofReal (volume.real (ball z r) * rescaledBallGreenKernel n c R x z) :=
        ENNReal.ofReal_le_ofReal (setIntegral_ball_rescaledBallGreenKernel_le hxc hsub hxz hr)
    _ = volume (ball z r) * greenFunction (ball c R) x z := by
        rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal measure_ball_lt_top.ne,
          greenFunction_ball hn hx (hsub (mem_closedBall_self hr.le)) hxz]

/-- The integral of the Green function of `B(c, R)` over the ball is bounded uniformly in the
pole: `|G(x, y)| ≤ |Φ(x - y)| + C` and `‖x - y‖ < 2R`. -/
private theorem exists_setLIntegral_greenFunction_ball_le (hn : n ≠ 2) (hn0 : n ≠ 0)
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) x y ≤ C := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  obtain ⟨C₀, hC₀⟩ := exists_abs_rescaledBallGreenKernel_le n c R
  set f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (ball 0 (2 * R)).indicator fun w ↦ ENNReal.ofReal (|newtonianKernel n w| + C₀)
  refine ⟨∫⁻ w, f w, ?_, fun x hx ↦ ?_⟩
  · rw [lintegral_indicator measurableSet_ball]
    have hΦ : IntegrableOn (newtonianKernel n) (ball 0 (2 * R)) :=
      ((locallyIntegrable_newtonianKernel n).integrableOn_isCompact
        (isCompact_closedBall 0 (2 * R))).mono_set ball_subset_closedBall
    exact (Integrable.lintegral_lt_top
      (hΦ.abs.add (integrableOn_const measure_ball_lt_top.ne))).ne
  have hle : ∀ᵐ y ∂volume.restrict (ball c R), greenFunction (ball c R) x y ≤ f (y - x) := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)] with y hyx hy
    have hxy : x ≠ y := fun h ↦ hyx (h ▸ rfl)
    have hyx' : y - x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
      rw [mem_ball_zero_iff]
      calc ‖y - x‖ ≤ ‖y - c‖ + ‖x - c‖ := norm_sub_le_norm_sub_add_norm_sub y c x |>.trans
            (by rw [norm_sub_rev c x])
        _ < 2 * R := by linarith [mem_ball_iff_norm.1 hx, mem_ball_iff_norm.1 hy]
    simp only [f, indicator_of_mem hyx']
    rw [greenFunction_ball hn hx hy hxy, ← newtonianKernel_sub_comm]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC₀ x hx y hy hxy))
  calc ∫⁻ y in ball c R, greenFunction (ball c R) x y ≤ ∫⁻ y in ball c R, f (y - x) :=
        lintegral_mono_ae hle
    _ ≤ ∫⁻ y, f (y - x) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, f w := by
        simp_rw [sub_eq_add_neg]
        exact lintegral_add_right_eq_self f (-x)

/-- **Green potentials of a ball are integrable on it.** Outside dimensions zero and two, for a
measure `ν` finite on `B(c, R)`, `∫_{B(c,R)} ∫_{B(c,R)} G(x, y) dν(y) dx < ⊤`. -/
theorem setLIntegral_setLIntegral_greenFunction_ball_lt_top (hn : n ≠ 2) (hn0 : n ≠ 0)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    ∫⁻ x in ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν < ∞ := by
  obtain ⟨C, hC, hCle⟩ := exists_setLIntegral_greenFunction_ball_le hn hn0 c R
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  calc ∫⁻ x in ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν
      = ∫⁻ x in ball c R, ∫⁻ y in ball c R, ballGreenFunctionAux n c R x y ∂ν :=
        setLIntegral_congr_fun measurableSet_ball fun x hx ↦ setLIntegral_congr_fun
          measurableSet_ball fun y hy ↦ greenFunction_ball_eq_ballGreenFunctionAux hn hn0 hx hy
    _ = ∫⁻ y in ball c R, (∫⁻ x in ball c R, ballGreenFunctionAux n c R x y) ∂ν :=
        lintegral_lintegral_swap (μ := volume.restrict (ball c R)) (ν := ν.restrict (ball c R))
          (measurable_ballGreenFunctionAux n c R).aemeasurable
    _ ≤ ∫⁻ _ in ball c R, C ∂ν := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        rw [setLIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          rw [← greenFunction_ball_eq_ballGreenFunctionAux hn hn0 hx hy,
            greenFunction_ball_comm hn hx hy]]
        exact hCle y hy
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top hC.lt_top hν.lt_top

/-- In the ball, the jointly measurable kernel is the Green function with the roles of pole and
variable exchanged. -/
private theorem ballGreenFunctionAux_eq_greenFunction_ball (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    ballGreenFunctionAux n c R x y = greenFunction (ball c R) y x := by
  rw [← greenFunction_ball_eq_ballGreenFunctionAux hn hn0 hx hy, greenFunction_ball_comm hn hx hy]

/-- The Green potential of a measure finite on `B(c, R)` is a.e. measurable on the ball. -/
private theorem aemeasurable_setLIntegral_greenFunction_ball (hn : n ≠ 2) (hn0 : n ≠ 0)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    AEMeasurable (fun x ↦ ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν)
      (volume.restrict (ball c R)) := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  refine ((measurable_ballGreenFunctionAux n c R).lintegral_prod_right'
    (ν := ν.restrict (ball c R))).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact setLIntegral_congr_fun measurableSet_ball fun y hy ↦
    (greenFunction_ball_eq_ballGreenFunctionAux hn hn0 hx hy).symm

/-- **The super-mean-value inequality for Green potentials of a ball.** Outside dimensions zero
and two, for a measure `ν` finite on `B(c, R)` and a closed ball `closedBall x r ⊆ B(c, R)`, the
Green potential `p(z) = ∫_{B(c,R)} G(z, y) dν(y)` satisfies `∫_{B(x, r)} p ≤ |B(x, r)| p(x)`. -/
theorem setLIntegral_ball_setLIntegral_greenFunction_ball_le (hn : n ≠ 2) (hn0 : n ≠ 0)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hsub : closedBall x r ⊆ ball c R) :
    ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν ≤
      volume (ball x r) * ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  have hxB : x ∈ ball c R := hsub (mem_closedBall_self hr.le)
  -- Tonelli's theorem with the jointly measurable kernel, then the inequality for each pole `y`.
  calc ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν
      = ∫⁻ z in ball x r, ∫⁻ y in ball c R, ballGreenFunctionAux n c R z y ∂ν :=
        setLIntegral_congr_fun measurableSet_ball fun z hz ↦ setLIntegral_congr_fun
          measurableSet_ball fun y hy ↦ greenFunction_ball_eq_ballGreenFunctionAux hn hn0
            (hsub (ball_subset_closedBall hz)) hy
    _ = ∫⁻ y in ball c R, (∫⁻ z in ball x r, ballGreenFunctionAux n c R z y) ∂ν :=
        lintegral_lintegral_swap (μ := volume.restrict (ball x r))
          (ν := ν.restrict (ball c R)) (measurable_ballGreenFunctionAux n c R).aemeasurable
    _ ≤ ∫⁻ y in ball c R, volume (ball x r) * greenFunction (ball c R) x y ∂ν := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        rw [setLIntegral_congr_fun measurableSet_ball fun z hz ↦
          ballGreenFunctionAux_eq_greenFunction_ball hn hn0 (hsub (ball_subset_closedBall hz)) hy,
          greenFunction_ball_comm hn hxB hy]
        exact setLIntegral_ball_greenFunction_ball_le hn hy hsub
    _ = volume (ball x r) * ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν :=
        lintegral_const_mul' _ _ measure_ball_lt_top.ne

/-- For `n ≥ 3` the Green potential of a measure finite on `B(c, R)` is lower semicontinuous on
the ball, by Fatou's lemma with the continuous kernels `G(y, ·)`. -/
private theorem lowerSemicontinuousOn_setLIntegral_greenFunction_ball (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} :
    LowerSemicontinuousOn (fun x ↦ ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν)
      (ball c R) := by
  intro x₀ hx₀
  have hmeas := measurable_ballGreenFunctionAux n c R
  have hlsc : LowerSemicontinuousAt
      (fun x ↦ ∫⁻ y in ball c R, ballGreenFunctionAux n c R x y ∂ν) x₀ := by
    refine lowerSemicontinuousAt_lintegral (fun x ↦ (hmeas.comp
      (measurable_const.prodMk measurable_id)).aemeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    refine (((continuousOn_greenFunction_ball hn hy).continuousAt
      (isOpen_ball.mem_nhds hx₀)).congr ?_).lowerSemicontinuousAt
    filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
    exact (ballGreenFunctionAux_eq_greenFunction_ball (by omega) (by omega) hx hy).symm
  refine (hlsc.lowerSemicontinuousWithinAt _).congr_of_eventuallyEq hx₀ ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact setLIntegral_congr_fun measurableSet_ball fun y hy ↦
    (greenFunction_ball_eq_ballGreenFunctionAux (by omega) (by omega) hx hy).symm

/-- **Green potentials of a ball are superharmonic.** For `n ≥ 3` and a measure `ν` finite on
`B(c, R)`, the Green potential `x ↦ ∫_{B(c,R)} G(x, y) dν(y)` of `ν`, with
`G = TauCeti.greenFunction (ball c R)`, is superharmonic on `B(c, R)`. -/
theorem isSuperharmonicOn_setLIntegral_greenFunction_ball (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    IsSuperharmonicOn
      (fun x ↦ ((∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν : ℝ≥0∞) : EReal))
      (ball c R) where
  lowerSemicontinuousOn :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuousOn
      (lowerSemicontinuousOn_setLIntegral_greenFunction_ball hn)
      fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  ne_bot _ _ := EReal.coe_ennreal_ne_bot _
  ballMean_le x r _ hsub := by
    refine (ballMean_coe_ennreal_le_setLAverage _).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
    rw [setLAverage_eq]
    exact ENNReal.div_le_of_le_mul'
      (setLIntegral_ball_setLIntegral_greenFunction_ball_le (by omega) (by omega) hν hsub)
  exists_ne_top x hx := by
    -- The ball is connected, and the potential is integrable on it.
    rw [(convex_ball c R).isPreconnected.connectedComponentIn hx]
    have : (ae (volume.restrict (ball c R))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]
      exact (measure_ball_pos volume c (pos_of_mem_ball hx)).ne'
    obtain ⟨y, hy, hyt⟩ := ((ae_restrict_mem measurableSet_ball).and
      (ae_lt_top' (aemeasurable_setLIntegral_greenFunction_ball (by omega) (by omega) hν)
        (setLIntegral_setLIntegral_greenFunction_ball_lt_top (by omega) (by omega) hν).ne)).exists
    exact ⟨y, hy, fun h ↦ hyt.ne (EReal.coe_ennreal_eq_top_iff.1 h)⟩

/-- **The Green function of a ball is superharmonic.** For `n ≥ 3` and a pole `x` in `B(c, R)`,
`y ↦ G_{B(c,R)}(x, y)` is superharmonic on `B(c, R)`. -/
theorem isSuperharmonicOn_greenFunction_ball (hn : 3 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball c R) :
    IsSuperharmonicOn (fun y ↦ (greenFunction (ball c R) x y : EReal)) (ball c R) := by
  refine (isSuperharmonicOn_setLIntegral_greenFunction_ball hn (ν := Measure.dirac x)
    (measure_ne_top _ _)).congr fun y hy ↦ ?_
  classical
  dsimp only
  rw [setLIntegral_dirac]
  simp only [hx, ↓reduceIte]
  rw [greenFunction_ball_comm (by omega) hy hx]

/-- **Green potentials of a ball through the Green kernel.** Outside dimensions zero and two, for
a measure `ν` finite on `B(c, R)` and almost every `x` in the ball, the Green potential of `ν` at
`x` is the integral of the Green kernel `TauCeti.rescaledBallGreenKernel n c R x` against `ν`. -/
theorem ae_setLIntegral_greenFunction_ball_eq_ofReal_setIntegral (hn : n ≠ 2) (hn0 : n ≠ 0)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    ∀ᵐ x ∂volume.restrict (ball c R), ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
      ENNReal.ofReal (∫ y in ball c R, rescaledBallGreenKernel n c R x y ∂ν) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  -- The atoms of `ν` in the ball form a countable, hence Lebesgue-null, set.
  have hatom : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ν.restrict (ball c R) {x} = 0 := by
    have hc : {x | 0 < ν.restrict (ball c R) {x}}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (fun x ↦ measurableSet_singleton x)
        fun x y hxy ↦ disjoint_singleton.2 hxy
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)] with x hx
    simpa [pos_iff_ne_zero] using hx
  -- The potential is finite almost everywhere in the ball.
  have hfin : ∀ᵐ x ∂volume.restrict (ball c R),
      ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν < ∞ :=
    ae_lt_top' (aemeasurable_setLIntegral_greenFunction_ball hn hn0 hν)
      (setLIntegral_setLIntegral_greenFunction_ball_lt_top hn hn0 hν).ne
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hatom, hfin]
    with x hx hx0 hxfin
  -- Off the atom at `x`, the Green function is the Green kernel, positive in the ball.
  have hne : ∀ᵐ y ∂ν.restrict (ball c R), y ∈ ball c R ∧ y ≠ x :=
    (ae_restrict_mem measurableSet_ball).and
      ((measure_eq_zero_iff_ae_notMem.1 hx0).mono fun y hy h ↦ hy (h ▸ rfl))
  have heq : ∀ᵐ y ∂ν.restrict (ball c R), greenFunction (ball c R) x y =
      ENNReal.ofReal (rescaledBallGreenKernel n c R x y) :=
    hne.mono fun y hy ↦ greenFunction_ball hn hx hy.1 hy.2.symm
  have hnn : 0 ≤ᵐ[ν.restrict (ball c R)] rescaledBallGreenKernel n c R x :=
    hne.mono fun y hy ↦ (rescaledBallGreenKernel_pos hn (mem_ball_iff_norm.1 hx)
      (mem_ball_iff_norm.1 hy.1) hy.2).le
  rw [lintegral_congr_ae heq] at hxfin ⊢
  exact (ofReal_integral_eq_lintegral_ofReal
    ⟨(measurable_rescaledBallGreenKernel n c R).of_uncurry_left.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 hxfin⟩ hnn).symm

end TauCeti
