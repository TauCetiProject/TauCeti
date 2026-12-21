/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Greenian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.GreenFunction.Superharmonic
import TauCeti.MeasureTheory.Integral.Kernel.Potential
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# Green potentials of a ball: integrability and the Green kernel

Let `B = B(c, R)` be a ball of `ℝⁿ` and `G = TauCeti.greenFunction B` its Green function, valued in
`[0, ⊤]`: off the diagonal it is the Green kernel `TauCeti.rescaledBallGreenKernel n c R` of the
ball (`TauCeti.greenFunction_ball`), and on the diagonal it is `⊤`
(`TauCeti.greenFunction_ball_self`). For a measure `ν` finite on `B`, the **Green potential**
of `ν` is

`x ↦ ∫_B G(x, y) dν(y)`.

For `n ≥ 3` the Green potential is superharmonic on `B`
(`TauCeti.isSuperharmonicOn_setLIntegral_greenFunction_ball`, in
`TauCeti.Analysis.PDE.GreenFunction.Superharmonic`). Outside dimensions zero and two, this file
shows that it satisfies the super-mean-value inequality on balls
(`TauCeti.setLIntegral_ball_setLIntegral_greenFunction_ball_le`), that it is integrable on `B`
(`TauCeti.setLIntegral_setLIntegral_greenFunction_ball_lt_top`), and that at almost every point
of `B` it is the real-valued potential `∫_B G_{c,R}(x, y) dν(y)` built from the Green kernel
`G_{c,R} = TauCeti.rescaledBallGreenKernel n c R`
(`TauCeti.ae_setLIntegral_greenFunction_ball_eq_ofReal_setIntegral`), which takes a finite value
on the diagonal instead of `⊤`.

This is what upgrades an almost-everywhere Riesz representation `s = P[s] + ∫_B G(·, y) dν(y)` of
a superharmonic function `s` with Riesz measure `ν` to an identity at every point of `B`: both
sides are superharmonic, and superharmonic functions equal almost everywhere are equal
(`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`).

## The argument

The super-mean-value inequality of `G(·, y)` on a ball with closure in `B`
(`TauCeti.setLIntegral_ball_greenFunction_ball_le`) passes to the potential by Tonelli's theorem,
applied to a jointly measurable version of `G` and the symmetry `G(x, y) = G(y, x)`
(`TauCeti.greenFunction_ball_comm`). Integrability comes from the bound
`|G(x, y)| ≤ |Φ(x - y)| + C` (`TauCeti.exists_abs_rescaledBallGreenKernel_le`), with `Φ` the
locally integrable Newtonian kernel.

## Main statements

* `TauCeti.setLIntegral_ball_setLIntegral_greenFunction_ball_le`: the super-mean-value
  inequality of Green potentials on balls.
* `TauCeti.setLIntegral_setLIntegral_greenFunction_ball_lt_top`: Green potentials are integrable
  on the ball.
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

open InnerProductSpace MeasureTheory Metric Filter Topology Set
open scoped ENNReal

namespace TauCeti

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

/-- In the ball, the jointly measurable kernel is the Green function with the roles of pole and
variable exchanged. -/
private theorem ballGreenFunctionAux_eq_greenFunction_ball (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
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
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hsub : closedBall x r ⊆ ball c R) :
    ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν ≤
      volume (ball x r) * ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν := by
  -- Tonelli's theorem, then the inequality for each pole `y`.
  calc ∫⁻ z in ball x r, ∫⁻ y in ball c R, greenFunction (ball c R) z y ∂ν
      = ∫⁻ y in ball c R, (∫⁻ z in ball x r, greenFunction (ball c R) y z) ∂ν :=
        setLIntegral_setLIntegral_greenFunction_ball_swap hn hn0 measurableSet_ball
          (ball_subset_closedBall.trans hsub)
    _ ≤ ∫⁻ y in ball c R, volume (ball x r) * greenFunction (ball c R) x y ∂ν :=
        setLIntegral_mono' measurableSet_ball fun y hy ↦ by
          rw [setLIntegral_congr_fun measurableSet_ball fun z hz ↦
            greenFunction_ball_comm hn hy (hsub (ball_subset_closedBall hz))]
          exact setLIntegral_ball_greenFunction_ball_le hn hsub hy
    _ = volume (ball x r) * ∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν :=
        lintegral_const_mul' _ _ measure_ball_lt_top.ne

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
