/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Greenian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.MeasureTheory.Integral.Average.Ball
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity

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

This is the regularity of the Green potential that the Riesz representation of a subharmonic
function `u` on a ball needs, `u = P[u] - ∫_B G(·, y) dμ_u(y)` with `μ_u = Δu` its Riesz measure.
Approximating `u` by smooth functions gives the formula almost everywhere, and both sides are
superharmonic functions (up to sign), so the formula holds at every point because superharmonic
functions equal almost everywhere are equal (`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`). Off the
atoms of `ν`, which form a Lebesgue null set, the potential is the integral of the real Green
kernel (`TauCeti.setLIntegral_greenFunction_ball_eq_ofReal`), the form in which Green potentials
of measures appear in `TauCeti.Analysis.PDE.GreenFunction.Representation.L1`; its real part is
then the Bochner integral of the real kernel
(`TauCeti.setIntegral_rescaledBallGreenKernel_eq_toReal_setLIntegral_greenFunction_ball`). A
potential finite at a point of the ball has no atom there
(`TauCeti.measure_singleton_eq_zero_of_setLIntegral_greenFunction_ball_ne_top`), as `G(x, x) = ⊤`.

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
  `B`, has the mean-value property. By Tonelli's theorem the potential inherits the inequality,
  which bounds its ball means (`TauCeti.ballMean_coe_ennreal_le_setLAverage`).
* **Finiteness somewhere.** Since `G(z, y) ≤ Φ(z - y)` and Newton's potential of the ball is
  bounded on it, the integral of `G(·, y)` over `B` is bounded uniformly in `y ∈ B`, so by
  Tonelli's theorem the potential is integrable on `B`, hence finite at some point of the
  connected set `B`.

In dimension one `Φ` is bounded near the origin, so the value `⊤` of `G` on the diagonal is not
lower semicontinuous there. In the plane the Green kernel of a disc is the logarithmic
`TauCeti.planarGreenKernelDisk` on `ℂ`, and `TauCeti.greenFunction_ball_eq` does not apply. Hence
`n ≥ 3` for the potential of `G`.

For `n ≤ 2` the real kernel `G_{c,R}` itself is jointly continuous, the diagonal included
(`TauCeti.continuous_rescaledBallGreenKernel_of_le_two`), and its super-mean-value inequality holds
at the pole too (`TauCeti.setAverage_ball_rescaledBallGreenKernel_le_of_le_two`). So the real Green
potential `x ↦ ∫_B G_{c,R}(x, y) dν(y)` is continuous and superharmonic on `B`
(`TauCeti.isSuperharmonicOn_setIntegral_rescaledBallGreenKernel_of_le_two`). In dimension one this
is the Green potential of the interval `B`; in dimensions zero and two `G_{c,R}` vanishes.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Chapter 4 (Green functions and Green potentials).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Proposition 4.22
  (the Riesz representation on balls).
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal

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

/-- Off the atoms of `ν`, the Bochner integral of the real Green kernel against `ν` is the real
part of the Green potential: outside dimension two, for `x` in the ball `B(c, R)` with `ν {x} = 0`,
`∫_B G_{c,R}(x, y) dν(y) = (∫_B G(x, y) dν(y)).toReal`. When the potential is `⊤`, both sides are
`0`. -/
theorem setIntegral_rescaledBallGreenKernel_eq_toReal_setLIntegral_greenFunction_ball
    (hn : n ≠ 2) {ν : Measure (EuclideanSpace ℝ (Fin n))} (hx : x ∈ ball c R) (hνx : ν {x} = 0) :
    ∫ y in ball c R, rescaledBallGreenKernel n c R x y ∂ν =
      (∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν).toReal := by
  rw [setLIntegral_greenFunction_ball_eq_ofReal hn hx hνx]
  refine integral_eq_lintegral_of_nonneg_ae ?_
    (measurable_rescaledBallGreenKernel n c R).of_uncurry_left.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (compl_mem_ae_iff.2 hνx)] with y hy hxy
  exact (rescaledBallGreenKernel_pos hn (mem_ball_iff_norm.1 hx) (mem_ball_iff_norm.1 hy) hxy).le

/-- **A Green potential is infinite at the atoms of its measure.** Outside dimensions zero and two,
if the Green potential `∫_B G(x, y) dν(y)` on the ball `B = B(c, R)` is finite at `x ∈ B`, then `ν`
has no atom at `x`, since `G(x, x) = ⊤`; this is the case `f = G(x, ·)` of
`TauCeti.measure_singleton_eq_zero_of_setLIntegral_ne_top`. -/
theorem measure_singleton_eq_zero_of_setLIntegral_greenFunction_ball_ne_top (hn : n ≠ 2)
    (hn0 : n ≠ 0) {ν : Measure (EuclideanSpace ℝ (Fin n))} (hx : x ∈ ball c R)
    (hfin : ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν ≠ ∞) : ν {x} = 0 :=
  measure_singleton_eq_zero_of_setLIntegral_ne_top hx (greenFunction_ball_self hn hn0 hx) hfin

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

/-- The Green potential satisfies the super-mean-value inequality, in integral form, by Tonelli's
theorem and `TauCeti.setLIntegral_ball_greenFunction_ball_le`. -/
private theorem setLIntegral_ball_setLIntegral_greenFunction_ball_le (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite (ν.restrict (ball c R))]
    (hxr : closedBall x r ⊆ ball c R) :
    ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν ≤
      (∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν) * volume (ball x r) := by
  have hK := measurable_greenKernelAux (n := n) (c := c) (R := R) (by omega)
  calc ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν
      = ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenKernelAux n c R z y ∂ν :=
        setLIntegral_congr_fun measurableSet_ball fun z hz ↦
          setLIntegral_greenFunction_ball_eq_greenKernelAux hn ν (hxr (ball_subset_closedBall hz))
    _ = ∫⁻ y in ball c R, (∫⁻ z in ball x r, greenKernelAux n c R z y) ∂ν :=
        lintegral_lintegral_swap hK.aemeasurable
    _ ≤ ∫⁻ y in ball c R, volume (ball x r) * greenFunction (ball c R) x y ∂ν := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        rw [← setLIntegral_congr_fun measurableSet_ball fun z hz ↦
          greenFunction_ball_eq_greenKernelAux hn (hxr (ball_subset_closedBall hz)) hy]
        exact setLIntegral_ball_greenFunction_ball_le (by omega) hxr hy
    _ = (∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν) * volume (ball x r) := by
        rw [lintegral_const_mul' _ _ measure_ball_lt_top.ne, mul_comm]

/-- The Green potential of a measure finite on the ball has finite integral over the ball: since
`G(z, y) ≤ Φ(z - y)`, the integral of `G(·, y)` over the ball is at most Newton's potential of the
ball at `y` (`TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`), which is bounded
uniformly in `y`. -/
private theorem setLIntegral_setLIntegral_greenFunction_ball_ne_top (hn : 3 ≤ n)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    ∫⁻ z in ball c R, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν ≠ ∞ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hbound : ∀ y ∈ ball c R, ∫⁻ z in ball c R, greenKernelAux n c R z y ≤
      ENNReal.ofReal (R ^ 2 / (n * (n - 2)) + R ^ 2 / (2 * n)) := by
    intro y hy
    calc ∫⁻ z in ball c R, greenKernelAux n c R z y
        ≤ ∫⁻ z in ball c R, ENNReal.ofReal (newtonianKernel n (z - y)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball,
            ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y))] with z hz hzy
          rw [← greenFunction_ball_eq_greenKernelAux hn hz hy,
            greenFunction_ball (by omega) hz hy hzy, newtonianKernel_sub_comm]
          exact ENNReal.ofReal_le_ofReal
            (rescaledBallGreenKernel_le_newtonianKernel_sub (by omega) c hR.le z y)
      _ = ENNReal.ofReal (R ^ 2 / (n * (n - 2)) + (R ^ 2 - ‖y - c‖ ^ 2) / (2 * n)) := by
          simp_rw [newtonianKernel_sub_comm n _ y]
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_ball_newtonianKernel_sub y c R)
              (ae_of_all _ fun _ ↦ newtonianKernel_nonneg n hn _),
            setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (by omega)
              (mem_ball_iff_norm.1 hy).le]
      _ ≤ ENNReal.ofReal (R ^ 2 / (n * (n - 2)) + R ^ 2 / (2 * n)) := by
          gcongr
          nlinarith [norm_nonneg (y - c)]
  rw [setLIntegral_congr_fun measurableSet_ball fun z hz ↦
      setLIntegral_greenFunction_ball_eq_greenKernelAux hn ν hz,
    lintegral_lintegral_swap (measurable_greenKernelAux (by omega)).aemeasurable]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν)
    ((setLIntegral_mono' measurableSet_ball hbound).trans_eq (setLIntegral_const _ _))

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
      measure_ball_lt_top.ne]
    exact setLIntegral_ball_setLIntegral_greenFunction_ball_le hn hxr
  · -- A potential that is `⊤` on the whole ball would have infinite integral over it.
    rw [(convex_ball c R).isPreconnected.connectedComponentIn hx]
    by_contra! htop
    refine setLIntegral_setLIntegral_greenFunction_ball_ne_top hn hν ?_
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

/-! ### Dimensions at most two

For `n ≤ 2` the real Green kernel `G_{c,R} = TauCeti.rescaledBallGreenKernel n c R` is jointly
continuous, the pole included, so the Green potential of a measure finite on the ball is a
continuous real function and no extended values are needed. In dimension one, where
`G_{c,R}` is the Green kernel of the interval `B(c, R)`, this is the form in which the Riesz
representation of a subharmonic function holds at every point. In dimensions zero and two the
kernel vanishes identically and the statements are trivial. -/

/-- **The super-mean-value inequality of the Green kernel also holds at its pole when `n ≤ 2`.**
For a pole `y` of the closed ball `‖y - c‖ ≤ R` and a closed ball `closedBall x r ⊆ B(c, R)` of
positive radius, the average of `G_{c,R}(·, y)` over `B(x, r)` is at most `G_{c,R}(x, y)`; unlike
`TauCeti.setAverage_ball_rescaledBallGreenKernel_le`, the centre `x` may be the pole. -/
theorem setAverage_ball_rescaledBallGreenKernel_le_of_le_two (hn : n ≤ 2) (hr : 0 < r)
    (hxr : closedBall x r ⊆ ball c R) (hy : ‖y - c‖ ≤ R) :
    ⨍ z in ball x r, rescaledBallGreenKernel n c R z y ≤ rescaledBallGreenKernel n c R x y := by
  rcases ne_or_eq x y with hxy | rfl
  · exact setAverage_ball_rescaledBallGreenKernel_le hr hxr hy hxy
  -- At the pole the Newtonian part is nonpositive and vanishes at the centre.
  simp_rw [rescaledBallGreenKernel_def]
  rw [setAverage_fun_sub (integrableOn_ball_newtonianKernel_sub _ _ r)
      (integrableOn_ball_rescaledBallGreenCorrector hxr hy),
    ((harmonicOnNhd_rescaledBallGreenCorrector_left hy).mono hxr).setAverage_ball_eq hr,
    sub_self, newtonianKernel_zero, setAverage_eq]
  exact sub_le_sub_right (smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 measureReal_nonneg)
    (setIntegral_nonpos measurableSet_ball fun z _ ↦ newtonianKernel_nonpos n hn _)) _

/-- For `n ≤ 2` and a measure `ν` finite on the ball `B = B(c, R)`, the Green potential
`x ↦ ∫_B G_{c,R}(x, y) dν(y)` of `ν` is continuous. -/
theorem continuous_setIntegral_rescaledBallGreenKernel_of_le_two (hn : n ≤ 2)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    Continuous fun x ↦ ∫ y in ball c R, rescaledBallGreenKernel n c R x y ∂ν := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  -- Integrate the continuous kernel over the compact closed ball against `ν` restricted to `B`.
  have h := continuous_parametric_integral_of_continuous (μ := ν.restrict (ball c R))
    (continuous_rescaledBallGreenKernel_of_le_two hn c R) (isCompact_closedBall c R)
  simpa only [Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_right.2 ball_subset_closedBall] using h

/-- **Real Green potentials on a ball are superharmonic when `n ≤ 2`.** For a measure `ν` finite on
the ball `B = B(c, R)`, the Green potential `x ↦ ∫_B G_{c,R}(x, y) dν(y)` of `ν`, with `G_{c,R}`
the real Green kernel, is superharmonic on `B`. -/
theorem isSuperharmonicOn_setIntegral_rescaledBallGreenKernel_of_le_two (hn : n ≤ 2)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν (ball c R) ≠ ∞) :
    IsSuperharmonicOn
      (fun x ↦ ((∫ y in ball c R, rescaledBallGreenKernel n c R x y ∂ν : ℝ) : EReal))
      (ball c R) := by
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  have hG := continuous_rescaledBallGreenKernel_of_le_two hn c R
  have hp := continuous_setIntegral_rescaledBallGreenKernel_of_le_two hn hν
  refine (isSuperharmonicOn_coe_iff_subharmonicOn_neg isOpen_ball hp.continuousOn).2
    ⟨hp.neg.continuousOn, fun x hx ↦ ?_⟩
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ ball c R ∧ 0 < r :=
    ((eventually_closedBall_subset (isOpen_ball.mem_nhds hx)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin
  refine hsmall.frequently.mono fun r ⟨hxr, hr⟩ ↦ ?_
  rw [average_neg, Pi.neg_apply, neg_le_neg_iff]
  -- The kernel is bounded on the compact set `closedBall x r ×ˢ closedBall c R`.
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x r).prod
    (isCompact_closedBall c R)).exists_bound_of_continuousOn hG.continuousOn
  have hint : Integrable (Function.uncurry (rescaledBallGreenKernel n c R))
      ((volume.restrict (ball x r)).prod (ν.restrict (ball c R))) := by
    have : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine .of_bound hG.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)] with p hp1 hp2
    exact hC p ⟨ball_subset_closedBall hp1, ball_subset_closedBall hp2⟩
  -- By Fubini's theorem the mean of the potential is the potential of the means of the kernel.
  calc ⨍ w in ball x r, ∫ y in ball c R, rescaledBallGreenKernel n c R w y ∂ν
      = ∫ y in ball c R, (⨍ w in ball x r, rescaledBallGreenKernel n c R w y) ∂ν := by
        simp_rw [setAverage_eq, integral_smul]
        rw [integral_integral_swap hint]
    _ ≤ ∫ y in ball c R, rescaledBallGreenKernel n c R x y ∂ν := by
        refine integral_mono_ae ?_ (.of_bound (hG.comp (f := fun y ↦ (x, y))
          (by fun_prop)).aestronglyMeasurable C ?_) ?_
        · simp_rw [setAverage_eq]
          exact Integrable.smul (volume.real (ball x r))⁻¹ hint.integral_prod_right
        · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          exact hC (x, y) ⟨mem_closedBall_self hr.le, ball_subset_closedBall hy⟩
        · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          exact setAverage_ball_rescaledBallGreenKernel_le_of_le_two hn hr hxr
            (mem_ball_iff_norm.1 hy).le

end TauCeti
