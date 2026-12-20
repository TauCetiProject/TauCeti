/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Greenian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.MeasureTheory.Integral.Average.Ball
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# Green potentials on a ball are superharmonic

Let `B = B(c, R)` be a ball in `ℝⁿ`, `n ≥ 3`, and let `G = TauCeti.greenFunction B` be its Green
function, with values in `[0, ∞]`. On the ball it is `G(x, y) = Φ(x - y) - φ(x, y)`, with
`Φ = TauCeti.fundamentalSolution n` the fundamental solution of `-Δ`, equal to `⊤` at the origin,
and `φ = TauCeti.rescaledBallGreenCorrector n c R` the harmonic corrector of the ball
(`TauCeti.greenFunction_ball_eq`); so `G(x, x) = ⊤` (`TauCeti.greenFunction_ball_self`), and off
the diagonal `G` is the real Green kernel `TauCeti.rescaledBallGreenKernel n c R`. This file
proves that for every measure `ν` finite on `B` the **Green potential**

`x ↦ ∫_B G(x, y) dν(y)`

is superharmonic on `B` in the sense of `TauCeti.IsSuperharmonicOn`
(`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball`). For `ν = δ_y` this says that the
Green function is superharmonic in its pole (`TauCeti.isSuperharmonicOn_greenFunction_ball`).
Outside dimensions zero and two, the potential is integrable on `B`
(`TauCeti.setLIntegral_setLIntegral_greenFunction_ball_lt_top`), satisfies the super-mean-value
inequality on balls (`TauCeti.setLIntegral_ball_setLIntegral_greenFunction_ball_le`), and at almost
every point of `B` it is the real-valued potential `∫_B G_{c,R}(x, y) dν(y)` built from the Green
kernel (`TauCeti.ae_setLIntegral_greenFunction_ball_eq_ofReal_setIntegral`), which takes a finite
value on the diagonal instead of `⊤`.

This is the regularity of the Green potential that the Riesz representation of a subharmonic
function `u` on a ball needs, `u = P[u] - ∫_B G(·, y) dμ_u(y)` with `μ_u = Δu` its Riesz measure.
Approximating `u` by smooth functions gives the formula almost everywhere, and both sides are
superharmonic functions (up to sign), so the formula holds at every point because superharmonic
functions equal almost everywhere are equal (`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`). Off the
atoms of `ν`, which form a Lebesgue null set, the potential is the integral of the real Green
kernel (`TauCeti.setLIntegral_greenFunction_ball_eq_ofReal`), the form in which Green potentials
of measures appear in `TauCeti.Analysis.PDE.GreenFunction.Representation.L1`.

## The argument

* **Lower semicontinuity.** For a pole `y ∈ B`, `G(·, y)` is continuous on `B` as a function into
  `[0, ∞]` (`TauCeti.continuousOn_greenFunction_ball`): off `y` it is the real kernel, and at `y`
  it tends to `⊤ = G(y, y)` because `Φ` does at the origin
  (`TauCeti.continuous_fundamentalSolution`). Fatou's lemma then makes the potential lower
  semicontinuous (`TauCeti.lowerSemicontinuousAt_lintegral`).
* **The super-mean-value inequality.** For `closedBall x r ⊆ B`, the average of `G(·, y)`
  over `B(x, r)` is at most `G(x, y)` (`TauCeti.setLIntegral_ball_greenFunction_ball_le`). Off
  the pole this is the super-mean-value property of the real kernel
  (`TauCeti.setAverage_ball_rescaledBallGreenKernel_le`): the Newtonian part satisfies it by
  Newton's computation of the potential of a uniform ball
  (`TauCeti.setAverage_ball_newtonianKernel_sub_le`), and the corrector, harmonic in
  `B`, has the mean-value property. By Tonelli's theorem and the symmetry of `G`
  (`TauCeti.greenFunction_ball_comm`) the potential inherits the inequality
  (`TauCeti.setLIntegral_ball_setLIntegral_greenFunction_ball_le`), which bounds its ball means
  (`TauCeti.ballMean_coe_ennreal_le_setLAverage`).
* **Finiteness somewhere.** Since `|G(x, y)| ≤ |Φ(x - y)| + C` on the ball
  (`TauCeti.exists_abs_rescaledBallGreenKernel_le`) with `Φ` locally integrable, the integral of
  `G(·, y)` over `B` is bounded uniformly in `y ∈ B`, so by Tonelli's theorem the potential is
  integrable on `B`, hence finite at some point of the connected set `B`.

In dimension one `Φ` is bounded near the origin, so the value `⊤` of `G` on the diagonal is not
lower semicontinuous there; the super-mean-value inequalities, the integrability and the
almost-everywhere identification need only `n ≠ 0, 2`. In the plane the Green kernel of a disc is the logarithmic
`TauCeti.planarGreenKernelDisk` on `ℂ`, and `TauCeti.greenFunction_ball_eq` does not apply. Hence
`n ≥ 3`.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Chapter 4 (Green functions and Green potentials).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Proposition 4.22
  (the Riesz representation on balls).
-/

public section

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {c x y : EuclideanSpace ℝ (Fin n)} {R r : ℝ}

/-! ### The Green function of a ball in its pole -/

/-- The right side of `TauCeti.greenFunction_ball_eq`, as a function on the whole space. It agrees
with the Green function of the ball on the ball, and unlike it, it is visibly jointly measurable. -/
private noncomputable def greenKernelAux (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (fundamentalSolution n (x - y) - rescaledBallGreenCorrector n c R x y).toENNReal

private theorem measurable_greenKernelAux (hn : 2 ≤ n) :
    Measurable (Function.uncurry (greenKernelAux n c R)) := by
  simp only [Function.uncurry_def, greenKernelAux, sub_eq_add_neg (fundamentalSolution n _),
    ← EReal.coe_neg]
  refine Measurable.ereal_toENNReal (Measurable.add ?_ ?_)
  · exact (continuous_fundamentalSolution hn).measurable.comp measurable_sub
  · exact (measurable_rescaledBallGreenCorrector n c R).neg.coe_real_ereal

private theorem greenFunction_ball_eq_greenKernelAux (hn : 3 ≤ n) (hx : x ∈ ball c R)
    (hy : y ∈ ball c R) : greenFunction (ball c R) x y = greenKernelAux n c R x y :=
  greenFunction_ball_eq (by omega) (by omega) hx hy

private theorem setLIntegral_greenFunction_ball_eq_greenKernelAux (hn : 3 ≤ n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (hx : x ∈ ball c R) :
    ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
      ∫⁻ y in ball c R, greenKernelAux n c R x y ∂ν :=
  setLIntegral_congr_fun measurableSet_ball fun _ hy ↦
    greenFunction_ball_eq_greenKernelAux hn hx hy

/-- For a pole `y` in the ball, `greenKernelAux n c R · y` is continuous at every point of the
ball, including `y`, where it tends to `⊤` with `Φ`. -/
private theorem continuousAt_greenKernelAux (hn : 3 ≤ n) (hx : x ∈ ball c R)
    (hy : y ∈ ball c R) : ContinuousAt (fun x ↦ greenKernelAux n c R x y) x := by
  simp only [greenKernelAux, sub_eq_add_neg (fundamentalSolution n _), ← EReal.coe_neg]
  -- The corrector is continuous at `(x, y)`, since `‖x - c‖ ‖y - c‖ < R²`.
  have hφ : ContinuousAt (fun x ↦ rescaledBallGreenCorrector n c R x y) x :=
    (continuousAt_rescaledBallGreenCorrector
      (norm_sub_mul_norm_sub_lt_sq (ball_subset_closedBall hx) hy).ne).comp
      (f := fun z ↦ (z, y)) (by fun_prop)
  have hΦ : ContinuousAt (fun x ↦ fundamentalSolution n (x - y)) x :=
    ((continuous_fundamentalSolution (by omega)).comp (continuous_sub_right y)).continuousAt
  refine EReal.continuous_toENNReal.continuousAt.comp ?_
  exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
    (hΦ.prodMk (continuous_coe_real_ereal.continuousAt.comp hφ.neg))

/-- **The Green function of a ball is continuous in its pole.** For `n ≥ 3` and `y` in the ball
`B(c, R)`, the map `x ↦ G(x, y)` into `[0, ∞]` is continuous on the ball, with value `⊤` at
`x = y`. -/
theorem continuousOn_greenFunction_ball (hn : 3 ≤ n) (hy : y ∈ ball c R) :
    ContinuousOn (fun x ↦ greenFunction (ball c R) x y) (ball c R) :=
  ContinuousOn.congr (f := fun x ↦ greenKernelAux n c R x y)
    (fun _ hx ↦ (continuousAt_greenKernelAux hn hx hy).continuousWithinAt)
    fun _ hx ↦ greenFunction_ball_eq_greenKernelAux hn hx hy

private theorem integrableOn_ball_rescaledBallGreenCorrector (hxr : closedBall x r ⊆ ball c R)
    (hy : ‖y - c‖ ≤ R) :
    IntegrableOn (fun z ↦ rescaledBallGreenCorrector n c R z y) (ball x r) :=
  (((harmonicOnNhd_rescaledBallGreenCorrector_left hy).mono
    hxr).continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
    ball_subset_closedBall

/-- **The Green kernel of a ball has the super-mean-value property in its pole.** For a pole `y`
of the closed ball `‖y - c‖ ≤ R` and a closed ball `closedBall x r ⊆ B(c, R)` of positive radius
not centred at `y`, the average of `G_{c,R}(·, y)` over `B(x, r)` is at most `G_{c,R}(x, y)`. In
dimension two the Newtonian part `TauCeti.newtonianKernel 2` vanishes and this is the mean-value
property of the corrector. -/
theorem setAverage_ball_rescaledBallGreenKernel_le (hr : 0 < r)
    (hxr : closedBall x r ⊆ ball c R) (hy : ‖y - c‖ ≤ R) (hxy : x ≠ y) :
    ⨍ z in ball x r, rescaledBallGreenKernel n c R z y ≤ rescaledBallGreenKernel n c R x y := by
  -- Newton's computation for the Newtonian part, the mean-value property for the corrector.
  simp_rw [rescaledBallGreenKernel_def]
  rw [setAverage_fun_sub (integrableOn_ball_newtonianKernel_sub y x r)
      (integrableOn_ball_rescaledBallGreenCorrector hxr hy),
    ((harmonicOnNhd_rescaledBallGreenCorrector_left hy).mono hxr).setAverage_ball_eq hr]
  exact sub_le_sub_right (setAverage_ball_newtonianKernel_sub_le hxy.symm hr) _

/-- **The super-mean-value inequality of the Green function in its pole.** For `n ≠ 2`, a pole
`y` of the ball `B(c, R)` and a closed ball `closedBall x r ⊆ B(c, R)`,
`∫_{B(x, r)} G(z, y) dz ≤ |B(x, r)| G(x, y)`. In dimension zero the space is a point and this is
an equality. -/
theorem setLIntegral_ball_greenFunction_ball_le (hn2 : n ≠ 2)
    (hxr : closedBall x r ⊆ ball c R) (hy : y ∈ ball c R) :
    ∫⁻ z in ball x r, greenFunction (ball c R) z y ≤
      volume (ball x r) * greenFunction (ball c R) x y := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [setLIntegral_congr_fun (g := fun _ ↦ greenFunction (ball c R) x y) measurableSet_ball
      fun z _ ↦ by rw [Subsingleton.elim z x], setLIntegral_const, mul_comm]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  have hx : x ∈ ball c R := hxr (mem_closedBall_self hr.le)
  rcases eq_or_ne x y with rfl | hxy
  · rw [greenFunction_ball_self hn2 hn0 hx,
      ENNReal.mul_top (measure_ball_pos volume x hr).ne']
    exact le_top
  -- Off the pole the integrand is the real kernel, which is nonnegative there.
  have hae : ∀ᵐ z ∂volume.restrict (ball x r),
      greenFunction (ball c R) z y = ENNReal.ofReal (rescaledBallGreenKernel n c R z y) ∧
        0 ≤ rescaledBallGreenKernel n c R z y := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y)),
      ae_restrict_mem measurableSet_ball] with z hzy hz
    have hz' := hxr (ball_subset_closedBall hz)
    refine ⟨greenFunction_ball hn2 hz' hy hzy, ?_⟩
    exact (rescaledBallGreenKernel_pos hn2 (mem_ball_iff_norm.1 hz') (mem_ball_iff_norm.1 hy)
      (Ne.symm hzy)).le
  have hint : IntegrableOn (fun z ↦ rescaledBallGreenKernel n c R z y) (ball x r) := by
    simp_rw [rescaledBallGreenKernel_def]
    exact (integrableOn_ball_newtonianKernel_sub y x r).sub
      (integrableOn_ball_rescaledBallGreenCorrector hxr (mem_ball_iff_norm.1 hy).le)
  rw [lintegral_congr_ae (hae.mono fun _ h ↦ h.1),
    ← ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun _ h ↦ h.2),
    greenFunction_ball hn2 hx hy hxy, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← measureReal_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← measure_smul_setAverage _ measure_ball_lt_top.ne, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (setAverage_ball_rescaledBallGreenKernel_le hr hxr (mem_ball_iff_norm.1 hy).le hxy)
    measureReal_nonneg

/-! ### Green potentials -/

/-- Off the atoms of `ν`, the Green potential on a ball is the integral of the real Green kernel
`rescaledBallGreenKernel n c R`: outside dimension two, for `x` in the ball `B(c, R)` with
`ν {x} = 0`, `∫_B G(x, y) dν(y) = ∫_B G_{c,R}(x, y)⁺ dν(y)`. -/
theorem setLIntegral_greenFunction_ball_eq_ofReal (hn : n ≠ 2)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hx : x ∈ ball c R) (hνx : ν {x} = 0) :
    ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
      ∫⁻ y in ball c R, ENNReal.ofReal (rescaledBallGreenKernel n c R x y) ∂ν := by
  refine setLIntegral_congr_fun_ae measurableSet_ball ?_
  filter_upwards [compl_mem_ae_iff.2 hνx] with y hxy hy
  exact greenFunction_ball hn hx hy (Ne.symm hxy)

/-- The Green function of `B(c, R)` on the product of the ball with itself: `⊤` on the diagonal
and the Green kernel elsewhere. Unlike `TauCeti.greenFunction`, it is visibly jointly measurable in
every dimension. -/
private noncomputable def ballGreenFunctionAux (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  if x = y then ⊤ else ENNReal.ofReal (rescaledBallGreenKernel n c R x y)

private theorem measurable_ballGreenFunctionAux (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Measurable (Function.uncurry (ballGreenFunctionAux n c R)) := by
  unfold Function.uncurry ballGreenFunctionAux
  exact Measurable.ite measurableSet_diagonal measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_rescaledBallGreenKernel n c R))

private theorem greenFunction_ball_eq_ballGreenFunctionAux (hn : n ≠ 2) (hn0 : n ≠ 0)
    (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greenFunction (ball c R) x y = ballGreenFunctionAux n c R x y := by
  rw [ballGreenFunctionAux]
  split_ifs with h
  · subst h
    exact greenFunction_ball_self hn hn0 hx
  · exact greenFunction_ball hn hx hy h

/-- In the ball, the jointly measurable kernel is the Green function with the roles of pole and
variable exchanged. -/
private theorem ballGreenFunctionAux_eq_greenFunction_ball (hn : n ≠ 2) (hn0 : n ≠ 0)
    (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    ballGreenFunctionAux n c R x y = greenFunction (ball c R) y x := by
  rw [← greenFunction_ball_eq_ballGreenFunctionAux hn hn0 hx hy, greenFunction_ball_comm hn hx hy]

/-- **Tonelli's theorem for Green potentials.** For a measurable `S ⊆ B(c, R)`, the integral over
`S` of the Green potential of `ν` is the integral against `ν` of the integrals of the Green function
over `S`, with pole and variable exchanged. -/
private theorem setLIntegral_setLIntegral_greenFunction_ball_swap (hn : n ≠ 2) (hn0 : n ≠ 0)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite (ν.restrict (ball c R))]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hSB : S ⊆ ball c R) :
    ∫⁻ x in S, ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν =
      ∫⁻ y in ball c R, (∫⁻ x in S, greenFunction (ball c R) y x) ∂ν :=
  calc ∫⁻ x in S, ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν
      = ∫⁻ x in S, ∫⁻ y in ball c R, ballGreenFunctionAux n c R x y ∂ν :=
        setLIntegral_congr_fun hS fun _ hx ↦ setLIntegral_congr_fun measurableSet_ball
          fun _ hy ↦ greenFunction_ball_eq_ballGreenFunctionAux hn hn0 (hSB hx) hy
    _ = ∫⁻ y in ball c R, (∫⁻ x in S, ballGreenFunctionAux n c R x y) ∂ν :=
        lintegral_lintegral_swap (μ := volume.restrict S) (ν := ν.restrict (ball c R))
          (measurable_ballGreenFunctionAux n c R).aemeasurable
    _ = ∫⁻ y in ball c R, (∫⁻ x in S, greenFunction (ball c R) y x) ∂ν :=
        setLIntegral_congr_fun measurableSet_ball fun _ hy ↦ setLIntegral_congr_fun hS
          fun _ hx ↦ ballGreenFunctionAux_eq_greenFunction_ball hn hn0 (hSB hx) hy

/-- The integral of the Green function of `B(c, R)` over the ball is bounded uniformly in the
pole, since `|G(x, y)| ≤ |Φ(x - y)| + C` with `Φ` locally integrable. -/
private theorem exists_setLIntegral_greenFunction_ball_le (hn : n ≠ 2) (hn0 : n ≠ 0)
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) x y ≤ C := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  obtain ⟨C₀, hC₀⟩ := exists_abs_rescaledBallGreenKernel_le n c R
  obtain ⟨R', hR'⟩ := isBounded_ball.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hG : ∀ y ∈ ball c R, ∀ x ∈ ball c R, y ≠ x →
      |rescaledBallGreenKernel n c R x y| ≤ |newtonianKernel n (y - x)| + C₀ :=
    fun y hy x hx hyx ↦ by simpa only [rescaledBallGreenKernel_comm c R x y] using hC₀ y hy x hx hyx
  refine ⟨_, (ENNReal.add_lt_top.2 ⟨((locallyIntegrable_newtonianKernel n).integrableOn_isCompact
      (isCompact_closedBall 0 (2 * R'))).2,
      ENNReal.mul_lt_top eNorm_lt_top measure_ball_lt_top⟩).ne, fun x hx ↦ le_trans ?_
    (setLIntegral_enorm_le_of_abs_le measurableSet_ball hR' hG hx)⟩
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)] with y hyx hy
  rw [greenFunction_ball hn hx hy fun h ↦ hyx (h ▸ rfl), Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **Green potentials of a ball are integrable on it.** Outside dimensions zero and two, for a
measure `ν` finite on `B(c, R)`, `∫_{B(c,R)} ∫_{B(c,R)} G(x, y) dν(y) dx < ⊤`. -/
theorem setLIntegral_setLIntegral_greenFunction_ball_lt_top (hn : n ≠ 2) (hn0 : n ≠ 0)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    ∫⁻ x in ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν < ∞ := by
  obtain ⟨C, hC, hCle⟩ := exists_setLIntegral_greenFunction_ball_le hn hn0 c R
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  calc ∫⁻ x in ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν
      = ∫⁻ y in ball c R, (∫⁻ x in ball c R, greenFunction (ball c R) y x) ∂ν :=
        setLIntegral_setLIntegral_greenFunction_ball_swap hn hn0 measurableSet_ball subset_rfl
    _ ≤ ∫⁻ _ in ball c R, C ∂ν := setLIntegral_mono' measurableSet_ball hCle
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top hC.lt_top hν.lt_top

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
and two, for a measure `ν` s-finite on `B(c, R)` and a closed ball `closedBall x r ⊆ B(c, R)`,
the Green potential `p(z) = ∫_{B(c,R)} G(z, y) dν(y)` satisfies `∫_{B(x, r)} p ≤ |B(x, r)| p(x)`.
-/
theorem setLIntegral_ball_setLIntegral_greenFunction_ball_le (hn : n ≠ 2) (hn0 : n ≠ 0)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite (ν.restrict (ball c R))]
    (hxr : closedBall x r ⊆ ball c R) :
    ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν ≤
      volume (ball x r) * ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν := by
  have hxrB : ball x r ⊆ ball c R := ball_subset_closedBall.trans hxr
  -- Tonelli's theorem, then the inequality for each pole `y`.
  calc ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν
      = ∫⁻ y in ball c R, (∫⁻ z in ball x r, greenFunction (ball c R) y z) ∂ν :=
        setLIntegral_setLIntegral_greenFunction_ball_swap hn hn0 measurableSet_ball hxrB
    _ ≤ ∫⁻ y in ball c R, volume (ball x r) * greenFunction (ball c R) x y ∂ν :=
        setLIntegral_mono' measurableSet_ball fun y hy ↦ by
          rw [setLIntegral_congr_fun measurableSet_ball fun z hz ↦
            greenFunction_ball_comm hn hy (hxrB hz)]
          exact setLIntegral_ball_greenFunction_ball_le hn hxr hy
    _ = volume (ball x r) * ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν :=
        lintegral_const_mul' _ _ measure_ball_lt_top.ne

/-- The Green potential is lower semicontinuous on the ball, by Fatou's lemma. -/
private theorem lowerSemicontinuousOn_setLIntegral_greenFunction_ball (hn : 3 ≤ n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    LowerSemicontinuousOn (fun x ↦ ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν)
      (ball c R) := by
  intro x hx
  have h := lowerSemicontinuousAt_lintegral (ρ := ν.restrict (ball c R))
    (F := greenKernelAux n c R) (x₀ := x)
    (fun _ ↦ ((measurable_greenKernelAux (by omega)).comp measurable_prodMk_left).aemeasurable)
    ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
      (continuousAt_greenKernelAux hn hx hy).lowerSemicontinuousAt)
  exact (h.lowerSemicontinuousWithinAt _).congr_of_eventuallyEq hx
    (eventually_nhdsWithin_of_forall fun x' hx' ↦
      (setLIntegral_greenFunction_ball_eq_greenKernelAux hn ν hx').symm)

/-- **Green potentials on a ball are superharmonic.** For `n ≥ 3` and a measure `ν` finite on the
ball `B = B(c, R)`, the Green potential `x ↦ ∫_B G(x, y) dν(y)` of `ν`, with `G` the Green
function of `B`, is superharmonic on `B`. -/
theorem isSuperharmonicOn_setLIntegral_greenFunction_ball (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    IsSuperharmonicOn
      (fun x ↦ ((∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν : ℝ≥0∞) : EReal))
      (ball c R) := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  refine ⟨continuous_coe_ennreal_ereal.comp_lowerSemicontinuousOn
      (lowerSemicontinuousOn_setLIntegral_greenFunction_ball hn ν)
      fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h,
    fun x _ ↦ EReal.coe_ennreal_ne_bot _, fun x r hr hxr ↦ ?_, fun x hx ↦ ?_⟩
  · -- The ball mean is at most the lower average, which is at most the value at the centre.
    refine (ballMean_coe_ennreal_le_setLAverage _).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
    rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume x hr).ne'
      measure_ball_lt_top.ne, mul_comm]
    exact setLIntegral_ball_setLIntegral_greenFunction_ball_le (by omega) (by omega) hxr
  · -- A potential that is `⊤` on the whole ball would have infinite integral over it.
    rw [(convex_ball c R).isPreconnected.connectedComponentIn hx]
    by_contra! htop
    refine (setLIntegral_setLIntegral_greenFunction_ball_lt_top (by omega) (by omega) hν).ne ?_
    rw [setLIntegral_congr_fun (g := fun _ ↦ ∞) measurableSet_ball fun z hz ↦
        EReal.coe_ennreal_eq_top_iff.1 (htop z hz),
      setLIntegral_const, ENNReal.top_mul (measure_ball_pos volume c (pos_of_mem_ball hx)).ne']

/-- **The Green function of a ball is superharmonic in its pole.** For `n ≥ 3` and `y` in the ball
`B(c, R)`, the function `x ↦ G(x, y)`, equal to `⊤` at `x = y`, is superharmonic on the ball. This
is the Green potential of the point mass `δ_y`. -/
theorem isSuperharmonicOn_greenFunction_ball (hn : 3 ≤ n) (hy : y ∈ ball c R) :
    IsSuperharmonicOn (fun x ↦ (greenFunction (ball c R) x y : EReal)) (ball c R) := by
  classical
  refine (isSuperharmonicOn_setLIntegral_greenFunction_ball hn (ν := Measure.dirac y)
    (measure_ne_top _ _)).congr fun x _ ↦ ?_
  simp only [setLIntegral_dirac, hy, ite_true]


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
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      ((Measure.countable_positiveSingletons (ν.restrict (ball c R))).measure_zero volume)]
      with x hx
    simpa using hx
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
