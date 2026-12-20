/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
public import TauCeti.Analysis.PDE.GreenFunction.Greenian.Disk
public import TauCeti.Analysis.PDE.GreenFunction.Potential
public import TauCeti.Analysis.PDE.GreenFunction.Superharmonic
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

/-!
# The Riesz representation on a ball at every point

Let `u : ℝⁿ → [-∞, ∞)` be subharmonic (`TauCeti.ESubharmonicOn`) on a ball `B = B(c, R)`, let `f`
be harmonic on `B` and let `ν` be a measure finite on `B`. The Riesz representation of `u` on `B`
writes `u` as the Poisson integral `f = P[u]` of its boundary values minus the Green potential of
its Riesz measure `ν`:

`u(x) = f(x) - ∫_B G(x, y) dν(y)`.

Approximating `u` by smooth subharmonic functions gives this identity at almost every point of
`B`, with the Green potential computed from the real Green kernel. This file shows that the identity
then holds at **every** point of `B`. In dimensions `n ≥ 2` the Green potential is read in
`[0, ∞]`: it is infinite at the atoms of `ν`, for instance, and `u = -∞` wherever it is. Both
`f - u` and the Green potential are superharmonic, and superharmonic functions equal almost
everywhere are equal (`TauCeti.ESubharmonicOn.eqOn_sub_of_ae_eq`).

* For `n ≥ 3` the Green potential is `x ↦ ∫_B G(x, y) dν(y)` with `G = TauCeti.greenFunction B`,
  equal to `⊤` on the diagonal and to the Green kernel `TauCeti.rescaledBallGreenKernel n c R`
  off it (`TauCeti.ESubharmonicOn.eqOn_sub_setLIntegral_greenFunction_ball_of_ae_eq`).
* In the plane the Green function of the disc is the logarithmic kernel
  `TauCeti.planarGreenKernelDisk` read in coordinates `e : ℝ² ≃ ℂ` off the diagonal
  (`TauCeti.ESubharmonicOn.eqOn_sub_setLIntegral_greenFunction_ball_two_of_ae_eq`).
* In dimension one the Green kernel is bounded and continuous, also on the diagonal, and the
  Green potential is the real integral of the kernel at every point
  (`TauCeti.ESubharmonicOn.eqOn_coe_sub_setIntegral_rescaledBallGreenKernel_one_of_ae_eq`).

Almost everywhere the two forms of the Green potential agree: off the atoms of `ν`, which form a
Lebesgue null set, the Green function is the nonnegative Green kernel
(`TauCeti.ae_setLIntegral_greenFunction_ball_eq_ofReal_setIntegral`,
`TauCeti.ae_setLIntegral_greenFunction_ball_two_eq_ofReal_setIntegral`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Proposition 4.22.
-/

public section

open InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

/-- Off the diagonal let a kernel `K` be nonnegative on `s`, and let `ν` be a measure finite on
`s`. Then for `μ`-almost every `x ∈ s`, where `μ` gives no mass to points, the integral
`∫_s K(x, y) dν(y)` is nonnegative: the exceptions are the atoms of `ν`, a countable set. -/
private theorem ae_setIntegral_nonneg {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} [NullSingletonClass μ] {s : Set X}
    (hs : MeasurableSet s) (hν : ν s ≠ ∞) {K : X → X → ℝ}
    (hK : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → 0 ≤ K x y) :
    ∀ᵐ x ∂μ, x ∈ s → 0 ≤ ∫ y in s, K x y ∂ν := by
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hν
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    ((Measure.countable_positiveSingletons (ν.restrict s)).measure_zero μ)] with x hx hxs
  have hx0 : ν.restrict s {x} = 0 := by simpa using hx
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem hs, measure_eq_zero_iff_ae_notMem.1 hx0] with y hy hyx
  exact hK x hxs y hy fun h ↦ hyx (h ▸ rfl)

variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → EReal} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}

/-- **The Riesz representation on a ball holds at every point once it holds almost everywhere.**
Let `n ≥ 3`, let `u` be subharmonic and `f` harmonic on the ball `B = B(c, R)`, and let `ν` be a
measure finite on `B`. If `u(x) = f(x) - ∫_B G_{c,R}(x, y) dν(y)` for almost every `x ∈ B`, with
`G_{c,R} = TauCeti.rescaledBallGreenKernel n c R` the Green kernel, then at every `x ∈ B`,
`u(x) = f(x) - ∫_B G(x, y) dν(y)` with `G = TauCeti.greenFunction B` the Green function, valued
in `[0, ∞]`; both sides are `⊥` where the Green potential is infinite. -/
theorem ESubharmonicOn.eqOn_sub_setLIntegral_greenFunction_ball_of_ae_eq (hn : 3 ≤ n)
    (hu : ESubharmonicOn u (ball c R)) (hf : HarmonicOnNhd f (ball c R)) (hν : ν (ball c R) ≠ ∞)
    (hae : ∀ᵐ x, x ∈ ball c R →
      u x = ((f x - ∫ y in ball c R, rescaledBallGreenKernel n c R x y ∂ν : ℝ) : EReal)) :
    EqOn u (fun x ↦ (f x : EReal) -
      ((∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν : ℝ≥0∞) : EReal)) (ball c R) := by
  refine hu.eqOn_sub_of_ae_eq isOpen_ball hf
    (isSuperharmonicOn_setLIntegral_greenFunction_ball hn hν) ?_
  -- Almost everywhere the Green potential is the integral of the Green kernel, which is
  -- nonnegative off the atoms of `ν`, a Lebesgue null set.
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpot := (ae_restrict_iff' measurableSet_ball).1
    (ae_setLIntegral_greenFunction_ball_eq_ofReal_setIntegral (by omega) (by omega) hν)
  have hnn := ae_setIntegral_nonneg (μ := volume) measurableSet_ball hν fun x hx y hy hyx ↦
    (rescaledBallGreenKernel_pos (by omega) (mem_ball_iff_norm.1 hx) (mem_ball_iff_norm.1 hy)
      hyx).le
  filter_upwards [hae, hpot, hnn] with x hx hxp hxn hxB
  rw [hx hxB, hxp hxB, EReal.coe_ennreal_ofReal, max_eq_left (hxn hxB), EReal.coe_sub]

/-- **The Riesz representation on a disc holds at every point once it holds almost everywhere.**
In the plane, read in coordinates given by a linear isometry `e : ℝ² ≃ ℂ`, let `u` be subharmonic
and `f` harmonic on the disc `B = B(c, R)`, and let `ν` be a measure finite on `B`. If
`u(x) = f(x) - ∫_B G(x, y) dν(y)` for almost every `x ∈ B`, with `G` the logarithmic Green kernel
`TauCeti.planarGreenKernelDisk` of the disc, then at every `x ∈ B`,
`u(x) = f(x) - ∫_B G_B(x, y) dν(y)` with `G_B = TauCeti.greenFunction B` the Green function, valued
in `[0, ∞]`; both sides are `⊥` where the Green potential is infinite. -/
theorem ESubharmonicOn.eqOn_sub_setLIntegral_greenFunction_ball_two_of_ae_eq
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) {u : EuclideanSpace ℝ (Fin 2) → EReal}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} (hu : ESubharmonicOn u (ball c R))
    (hf : HarmonicOnNhd f (ball c R)) (hν : ν (ball c R) ≠ ∞)
    (hae : ∀ᵐ x, x ∈ ball c R →
      u x = ((f x - ∫ y in ball c R, planarGreenKernelDisk (e c) R (e x) (e y) ∂ν : ℝ) :
        EReal)) :
    EqOn u (fun x ↦ (f x : EReal) -
      ((∫⁻ y in ball c R, greenFunction (ball c R) x y ∂ν : ℝ≥0∞) : EReal)) (ball c R) := by
  refine hu.eqOn_sub_of_ae_eq isOpen_ball hf
    (isSuperharmonicOn_setLIntegral_greenFunction_ball_two hν) ?_
  -- Almost everywhere the Green potential is the integral of the Green kernel, which is
  -- nonnegative off the atoms of `ν`, a Lebesgue null set.
  have hpot := (ae_restrict_iff' measurableSet_ball).1
    (ae_setLIntegral_greenFunction_ball_two_eq_ofReal_setIntegral e hν)
  have hnorm {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ ball c R) : ‖e z - e c‖ < R := by
    rw [← map_sub, e.norm_map, ← mem_ball_iff_norm]
    exact hz
  have hnn := ae_setIntegral_nonneg (μ := volume) measurableSet_ball hν fun x hx y hy hyx ↦
    (planarGreenKernelDisk_pos (pos_of_mem_ball hx) (hnorm hx) (hnorm hy)
      (e.injective.ne hyx)).le
  filter_upwards [hae, hpot, hnn] with x hx hxp hxn hxB
  rw [hx hxB, hxp hxB, EReal.coe_ennreal_ofReal, max_eq_left (hxn hxB), EReal.coe_sub]

/-- **The Riesz representation on an interval holds at every point once it holds almost
everywhere.** In dimension one, let `u` be subharmonic and `f` harmonic on the ball `B = B(c, R)`,
and let `ν` be a measure finite on `B`. If `u(x) = f(x) - ∫_B G_{c,R}(x, y) dν(y)` for almost every
`x ∈ B`, with `G_{c,R} = TauCeti.rescaledBallGreenKernel 1 c R` the Green kernel, then this holds
at every `x ∈ B`. -/
theorem ESubharmonicOn.eqOn_coe_sub_setIntegral_rescaledBallGreenKernel_one_of_ae_eq
    {u : EuclideanSpace ℝ (Fin 1) → EReal} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {c : EuclideanSpace ℝ (Fin 1)} {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hu : ESubharmonicOn u (ball c R)) (hf : HarmonicOnNhd f (ball c R)) (hν : ν (ball c R) ≠ ∞)
    (hae : ∀ᵐ x, x ∈ ball c R →
      u x = ((f x - ∫ y in ball c R, rescaledBallGreenKernel 1 c R x y ∂ν : ℝ) : EReal)) :
    EqOn u (fun x ↦ ((f x - ∫ y in ball c R, rescaledBallGreenKernel 1 c R x y ∂ν : ℝ) : EReal))
      (ball c R) := by
  have h := hu.eqOn_sub_of_ae_eq isOpen_ball hf
    (isSuperharmonicOn_setIntegral_rescaledBallGreenKernel_one hν)
    (hae.mono fun x hx hxB ↦ by rw [hx hxB, EReal.coe_sub])
  intro x hx
  rw [h hx]
  dsimp only
  rw [EReal.coe_sub]

end TauCeti
