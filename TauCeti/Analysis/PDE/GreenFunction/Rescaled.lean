/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The Green kernel of a ball of any centre and radius

The Dirichlet Green kernel `TauCeti.ballGreenKernel n` of the unit ball of `ℝⁿ` is carried to the
ball `B(c, R)`, `R > 0`, by the similarity `σ(x) = R⁻¹ • (x - c)`, which maps `B(c, R)` onto the
unit ball. The Newtonian kernel is homogeneous of degree `2 - n` in every dimension,
`Φ(R⁻¹ • z) = R^(n - 2) Φ(z)` (`TauCeti.rpow_mul_newtonianKernel_inv_smul`), so the kernel

`G_{c,R}(x, y) = R^(2 - n) G(σ(x), σ(y)) = Φ(y - x) - φ_{c,R}(x, y)`

has the same singular part `Φ(y - x)` as the Green kernel of the unit ball, and a corrector
`φ_{c,R}(x, y) = R^(2 - n) φ(σ(x), σ(y))` harmonic in the ball
(`TauCeti.rescaledBallGreenKernel`, `TauCeti.rescaledBallGreenCorrector`,
`TauCeti.rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel`). It is the unit-ball kernel for
`c = 0` and `R = 1` (`TauCeti.rescaledBallGreenKernel_zero_one`).

This is the Green kernel of `B(c, R)` only outside dimension two. As for the unit ball, the
kernel is normalized like `TauCeti.newtonianKernel`, which vanishes identically in dimension two;
there the kernel and its corrector vanish identically too, and the planar Green kernel of a disk
is instead `TauCeti.planarGreenKernelDisk` on `ℂ`, built from the logarithmic kernel.

The kernel of `B(c, R)` inherits the properties of the kernel of the unit ball: it is symmetric,
zero when either variable lies on the sphere `‖x - c‖ = R`, harmonic in `B(c, R)` away from its
pole, positive in the ball off the diagonal outside dimension two, dominated by `Φ(y - x)` outside
dimension one, and bounded by `|Φ(x - y)| + C` on the ball. The Green representation on `B(c, R)`
built from these facts is in
`TauCeti.Analysis.PDE.GreenFunction.Representation.Rescaled`, and the identification of the kernel
with the Green function of the ball in
`TauCeti.Analysis.PDE.GreenFunction.Greenian`.

## Main definitions

* `TauCeti.rescaledBallGreenCorrector n c R`: the corrector of the Green kernel of `B(c, R)`.
* `TauCeti.rescaledBallGreenKernel n c R`: the Dirichlet Green kernel of `B(c, R)` for `n ≠ 2`;
  it vanishes identically for `n = 2`.

## Main statements

* `TauCeti.rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel`: the kernel of `B(c, R)` is the
  rescaled kernel of the unit ball.
* `TauCeti.rescaledBallGreenKernel_comm`,
  `TauCeti.rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_right`,
  `TauCeti.rescaledBallGreenKernel_pos`, `TauCeti.rescaledBallGreenKernel_le_newtonianKernel_sub`:
  symmetry, boundary values, positivity and domination by `Φ`.
* `TauCeti.harmonicOnNhd_rescaledBallGreenCorrector`,
  `TauCeti.harmonicOnNhd_rescaledBallGreenCorrector_left`,
  `TauCeti.harmonicOnNhd_rescaledBallGreenKernel`: the corrector is harmonic in the ball in each
  variable, the kernel off its pole.
* `TauCeti.exists_abs_rescaledBallGreenKernel_le`: `|G_{c,R}(x, y)| ≤ |Φ(x - y)| + C` on the ball.
* `TauCeti.continuous_rescaledBallGreenKernel_one`: in dimension one the kernel is jointly
  continuous, also on the diagonal.
* `TauCeti.integrableOn_ball_rescaledBallGreenKernel`,
  `TauCeti.setIntegral_ball_rescaledBallGreenKernel_le`: on a ball `B(z, r)` with closure in
  `B(c, R)` the kernel is integrable and satisfies the super-mean-value inequality.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4 (Green's function for a
  ball).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.5.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Filter Topology

variable {n : ℕ}

/-! ### The corrector -/

/-- The corrector of the Dirichlet Green kernel of the ball `B(c, R)`: the corrector
`TauCeti.ballGreenCorrector n` of the unit ball, read in the normalized coordinates
`R⁻¹ • (· - c)` and multiplied by `R^(2 - n)`, the homogeneity factor of the Newtonian kernel.
The radius `R` is intended to be positive. It is the corrector of the Green kernel only outside
dimension two: for `n = 2` it vanishes identically, and the planar kernel of a disk is
`TauCeti.planarGreenKernelDisk` on `ℂ`. -/
def rescaledBallGreenCorrector (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  R ^ (2 - (n : ℝ)) * ballGreenCorrector n (R⁻¹ • (x - c)) (R⁻¹ • (y - c))

/-- The defining formula for the corrector of the Green kernel of `B(c, R)`. -/
theorem rescaledBallGreenCorrector_def (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenCorrector n c R x y =
      R ^ (2 - (n : ℝ)) * ballGreenCorrector n (R⁻¹ • (x - c)) (R⁻¹ • (y - c)) := by
  rw [rescaledBallGreenCorrector]

/-- For the unit ball the corrector is `TauCeti.ballGreenCorrector`. -/
@[simp]
theorem rescaledBallGreenCorrector_zero_one (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenCorrector n 0 1 x y = ballGreenCorrector n x y := by
  simp [rescaledBallGreenCorrector_def]

/-- The corrector of the Green kernel of `B(c, R)` is symmetric. -/
theorem rescaledBallGreenCorrector_comm (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenCorrector n c R x y = rescaledBallGreenCorrector n c R y x := by
  rw [rescaledBallGreenCorrector_def, rescaledBallGreenCorrector_def, ballGreenCorrector_comm]

/-- On the sphere `‖y - c‖ = R` the corrector of the Green kernel of `B(c, R)` agrees with the
Newtonian kernel with pole `x`. -/
@[simp]
theorem rescaledBallGreenCorrector_eq_newtonianKernel_sub_of_norm_sub_eq_right
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y - c‖ = R) :
    rescaledBallGreenCorrector n c R x y = newtonianKernel n (y - x) := by
  rw [rescaledBallGreenCorrector_def, ballGreenCorrector_eq_newtonianKernel_sub_of_norm_eq_one_right
    _ ((norm_inv_smul_eq_one_iff hR).2 hy), ← smul_sub, sub_sub_sub_cancel_right,
    rpow_mul_newtonianKernel_inv_smul n hR]

/-- For a pole `x` on the sphere `‖x - c‖ = R` the corrector of the Green kernel of `B(c, R)`
agrees with the Newtonian kernel with pole `x`. -/
@[simp]
theorem rescaledBallGreenCorrector_eq_newtonianKernel_sub_of_norm_sub_eq_left
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - c‖ = R) (y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenCorrector n c R x y = newtonianKernel n (y - x) := by
  rw [rescaledBallGreenCorrector_comm,
    rescaledBallGreenCorrector_eq_newtonianKernel_sub_of_norm_sub_eq_right hR y hx,
    newtonianKernel_sub_comm]

/-- **The corrector is harmonic in the ball.** For a pole `x` in the closed ball
`‖x - c‖ ≤ R`, the corrector of the Green kernel of `B(c, R)` is harmonic in `B(c, R)`. -/
theorem harmonicOnNhd_rescaledBallGreenCorrector {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ ≤ R) :
    HarmonicOnNhd (rescaledBallGreenCorrector n c R x) (ball c R) := by
  obtain hR | hR := ((norm_nonneg _).trans hx).eq_or_lt
  · -- The ball of radius zero is empty.
    intro y hy
    rw [← hR, ball_zero] at hy
    exact hy.elim
  have hσx : ‖R⁻¹ • (x - c)‖ ≤ 1 := (norm_inv_smul_le_iff hR).2 (by rwa [mul_one])
  have h := ((harmonicOnNhd_comp_inv_smul_sub_ball_iff
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) c hR 1).2
    (harmonicOnNhd_ballGreenCorrector hσx)).const_smul (c := R ^ (2 - (n : ℝ)))
  rw [mul_one] at h
  convert h using 1
  funext y
  simp [rescaledBallGreenCorrector_def]

/-- **The corrector is harmonic in its first variable.** For a second variable `y` in the closed
ball `‖y - c‖ ≤ R`, the corrector `z ↦ φ_{c,R}(z, y)` of the Green kernel of `B(c, R)` is harmonic
in `B(c, R)`. -/
theorem harmonicOnNhd_rescaledBallGreenCorrector_left {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y - c‖ ≤ R) :
    HarmonicOnNhd (fun z ↦ rescaledBallGreenCorrector n c R z y) (ball c R) := by
  simp_rw [rescaledBallGreenCorrector_comm c R _ y]
  exact harmonicOnNhd_rescaledBallGreenCorrector hy

/-- The corrector of the Green kernel of `B(c, R)` is jointly smooth wherever
`‖x - c‖ ‖y - c‖ ≠ R ^ 2`; this holds when one point lies in the open ball and the other in the
closed one (`TauCeti.norm_sub_mul_norm_sub_lt_sq`). -/
theorem contDiffOn_rescaledBallGreenCorrector (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      rescaledBallGreenCorrector n c R p.1 p.2)
      {p | ‖p.1 - c‖ * ‖p.2 - c‖ ≠ R ^ 2} := by
  simp_rw [rescaledBallGreenCorrector_def]
  rcases eq_or_ne R 0 with rfl | hR
  · -- For `R = 0` the corrector is constant.
    simpa using contDiffOn_const
  refine contDiffOn_const.mul (contDiffOn_ballGreenCorrector.comp
    (by fun_prop : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (R⁻¹ • (p.1 - c), R⁻¹ • (p.2 - c)))).contDiffOn fun p hp => ?_)
  simp only [Set.mem_ofPred_eq, norm_smul, norm_inv, Real.norm_eq_abs] at hp ⊢
  have hR2 : |R| * |R| ≠ 0 := mul_ne_zero (abs_ne_zero.2 hR) (abs_ne_zero.2 hR)
  rw [show |R|⁻¹ * ‖p.1 - c‖ * (|R|⁻¹ * ‖p.2 - c‖) = ‖p.1 - c‖ * ‖p.2 - c‖ / (|R| * |R|) by
    field_simp, Ne, div_eq_one_iff_eq hR2, abs_mul_abs_self, ← sq]
  exact hp

/-- The corrector of the Green kernel of `B(c, R)` is jointly continuous wherever
`‖x - c‖ ‖y - c‖ ≠ R ^ 2`. -/
theorem continuousAt_rescaledBallGreenCorrector {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x - c‖ * ‖y - c‖ ≠ R ^ 2) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      rescaledBallGreenCorrector n c R p.1 p.2) (x, y) :=
  ((contDiffOn_rescaledBallGreenCorrector c R (k := 0)).continuousOn.continuousAt
    ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds h))

/-- The corrector of the Green kernel of `B(c, R)` is jointly measurable. -/
@[fun_prop]
theorem measurable_rescaledBallGreenCorrector (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Measurable (Function.uncurry (rescaledBallGreenCorrector n c R)) := by
  unfold Function.uncurry
  simp_rw [rescaledBallGreenCorrector_def]
  exact measurable_const.mul ((measurable_ballGreenCorrector n).comp
    (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (R⁻¹ • (p.1 - c), R⁻¹ • (p.2 - c))) (by fun_prop))

/-- Outside dimension one the corrector of the Green kernel of `B(c, R)` is nonnegative. -/
theorem rescaledBallGreenCorrector_nonneg (hn : n ≠ 1) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rescaledBallGreenCorrector n c R x y := by
  rw [rescaledBallGreenCorrector_def]
  exact mul_nonneg (Real.rpow_nonneg hR _) (ballGreenCorrector_nonneg hn _ _)

/-! ### The Green kernel -/

/-- The Dirichlet Green kernel of the ball `B(c, R)` with pole `x`: the Newtonian kernel with pole
`x`, corrected by `TauCeti.rescaledBallGreenCorrector` so that the difference vanishes on the
sphere `‖y - c‖ = R`. For `R > 0` it is the Green kernel of the unit ball read in the normalized
coordinates `R⁻¹ • (· - c)` and multiplied by `R^(2 - n)`
(`TauCeti.rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel`). This is the Green kernel of
`B(c, R)` only outside dimension two: for `n = 2` the Newtonian kernel and the corrector vanish
identically, and the planar Green kernel of a disk is `TauCeti.planarGreenKernelDisk` on `ℂ`. -/
def rescaledBallGreenKernel (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  newtonianKernel n (y - x) - rescaledBallGreenCorrector n c R x y

/-- The defining formula for the Green kernel of `B(c, R)`. -/
theorem rescaledBallGreenKernel_def (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenKernel n c R x y =
      newtonianKernel n (y - x) - rescaledBallGreenCorrector n c R x y := by
  rw [rescaledBallGreenKernel]

/-- For the unit ball the Green kernel is `TauCeti.ballGreenKernel`. -/
@[simp]
theorem rescaledBallGreenKernel_zero_one (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenKernel n 0 1 x y = ballGreenKernel n x y := by
  rw [rescaledBallGreenKernel_def, rescaledBallGreenCorrector_zero_one, ballGreenKernel_def]

/-- **The Green kernel of `B(c, R)` is the rescaled Green kernel of the unit ball**:
`G_{c,R}(x, y) = R^(2 - n) G(R⁻¹ • (x - c), R⁻¹ • (y - c))` for `R > 0`. -/
theorem rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenKernel n c R x y =
      R ^ (2 - (n : ℝ)) * ballGreenKernel n (R⁻¹ • (x - c)) (R⁻¹ • (y - c)) := by
  rw [rescaledBallGreenKernel_def, ballGreenKernel_def, ← smul_sub, sub_sub_sub_cancel_right,
    mul_sub, rpow_mul_newtonianKernel_inv_smul n hR, rescaledBallGreenCorrector_def]

/-- The Green kernel of `B(c, R)` is symmetric in the pole and the variable. -/
theorem rescaledBallGreenKernel_comm (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenKernel n c R x y = rescaledBallGreenKernel n c R y x := by
  rw [rescaledBallGreenKernel_def, rescaledBallGreenKernel_def, newtonianKernel_sub_comm,
    rescaledBallGreenCorrector_comm]

/-- The Green kernel of `B(c, R)` vanishes for `y` on the sphere `‖y - c‖ = R`. -/
@[simp]
theorem rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_right {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y - c‖ = R) :
    rescaledBallGreenKernel n c R x y = 0 := by
  rw [rescaledBallGreenKernel_def,
    rescaledBallGreenCorrector_eq_newtonianKernel_sub_of_norm_sub_eq_right hR x hy, sub_self]

/-- The Green kernel of `B(c, R)` vanishes for a pole `x` on the sphere `‖x - c‖ = R`. -/
@[simp]
theorem rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_left {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ = R)
    (y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenKernel n c R x y = 0 := by
  rw [rescaledBallGreenKernel_comm, rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_right hR y hx]

/-- For a pole in the closed ball `‖x - c‖ ≤ R`, the Green kernel of `B(c, R)` is harmonic on the
punctured open ball. -/
theorem harmonicOnNhd_rescaledBallGreenKernel {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ ≤ R) :
    HarmonicOnNhd (rescaledBallGreenKernel n c R x) (ball c R \ {x}) := by
  intro y hy
  have hG : rescaledBallGreenKernel n c R x =
      (fun z => newtonianKernel n (z - x)) - rescaledBallGreenCorrector n c R x := by
    funext z
    exact rescaledBallGreenKernel_def c R x z
  rw [hG]
  exact (harmonicAt_newtonianKernel_sub n hy.2).sub
    (harmonicOnNhd_rescaledBallGreenCorrector hx y hy.1)

/-- The Green kernel of `B(c, R)` with any pole `x` tends to `0` at every point `ξ` of the sphere
`‖ξ - c‖ = R`. -/
theorem tendsto_rescaledBallGreenKernel_of_norm_sub_eq_right {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ - c‖ = R) : Tendsto (rescaledBallGreenKernel n c R x) (𝓝 ξ) (𝓝 0) := by
  have hG : rescaledBallGreenKernel n c R x = fun y =>
      R ^ (2 - (n : ℝ)) * ballGreenKernel n (R⁻¹ • (x - c)) (R⁻¹ • (y - c)) :=
    funext (rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR x)
  have hσ : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => R⁻¹ • (y - c)) (𝓝 ξ)
      (𝓝 (R⁻¹ • (ξ - c))) := by
    have : Continuous fun y : EuclideanSpace ℝ (Fin n) => R⁻¹ • (y - c) := by fun_prop
    exact this.tendsto ξ
  rw [hG, ← mul_zero (R ^ (2 - (n : ℝ)))]
  exact ((tendsto_ballGreenKernel_of_norm_eq_one_right _
    ((norm_inv_smul_eq_one_iff hR).2 hξ)).comp hσ).const_mul _

/-- Outside dimension two, the Green kernel of `B(c, R)` is positive inside the ball away from
the pole. -/
theorem rescaledBallGreenKernel_pos (hn : n ≠ 2) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ < R) (hy : ‖y - c‖ < R) (hxy : y ≠ x) :
    0 < rescaledBallGreenKernel n c R x y := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hx
  have hσ : R⁻¹ • (y - c) ≠ R⁻¹ • (x - c) := fun h =>
    hxy (sub_left_inj.1 (smul_right_injective _ (inv_ne_zero hR.ne') h))
  rw [rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR]
  exact mul_pos (Real.rpow_pos_of_pos hR _) (ballGreenKernel_pos hn
    ((norm_inv_smul_lt_one_iff hR).2 hx) ((norm_inv_smul_lt_one_iff hR).2 hy) hσ)

/-- **The Green kernel of `B(c, R)` is dominated by the Newtonian kernel.** Outside dimension
one, `G_{c,R}(x, y) ≤ Φ(y - x)` for all `x` and `y`. -/
theorem rescaledBallGreenKernel_le_newtonianKernel_sub (hn : n ≠ 1)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) (x y : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenKernel n c R x y ≤ newtonianKernel n (y - x) := by
  rw [rescaledBallGreenKernel_def]
  exact sub_le_self _ (rescaledBallGreenCorrector_nonneg hn c hR x y)

/-- **The Green kernel of `B(c, R)` is dominated by the Newtonian kernel up to a constant.** There
is a constant `C` with `|G_{c,R}(x, y)| ≤ |Φ(x - y)| + C` for all `x ≠ y` in the ball. -/
theorem exists_abs_rescaledBallGreenKernel_le (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ C : ℝ, ∀ x ∈ ball c R, ∀ y ∈ ball c R, x ≠ y →
      |rescaledBallGreenKernel n c R x y| ≤ |newtonianKernel n (x - y)| + C := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, fun x hx => absurd hx (by simp [ball_eq_empty.2 hR])⟩
  obtain ⟨C, hC⟩ := exists_abs_ballGreenKernel_le n
  refine ⟨R ^ (2 - (n : ℝ)) * C, fun x hx y hy hxy => ?_⟩
  have hσ : R⁻¹ • (x - c) ≠ R⁻¹ • (y - c) := fun h =>
    hxy (sub_left_inj.1 (smul_right_injective _ (inv_ne_zero hR.ne') h))
  have hσx : R⁻¹ • (x - c) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, norm_inv_smul_lt_one_iff hR, ← dist_eq_norm]
    exact hx
  have hσy : R⁻¹ • (y - c) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, norm_inv_smul_lt_one_iff hR, ← dist_eq_norm]
    exact hy
  have hRpos : 0 < R ^ (2 - (n : ℝ)) := Real.rpow_pos_of_pos hR _
  have hΦ : R ^ (2 - (n : ℝ)) * |newtonianKernel n (R⁻¹ • (x - c) - R⁻¹ • (y - c))| =
      |newtonianKernel n (x - y)| := by
    rw [← rpow_mul_newtonianKernel_inv_smul n hR (x - y), abs_mul, abs_of_pos hRpos, ← smul_sub,
      sub_sub_sub_cancel_right]
  rw [rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR, abs_mul, abs_of_pos hRpos, ← hΦ,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (hC _ hσx _ hσy hσ) hRpos.le

/-! ### Integrals over subballs -/

/-- The singular part `y ↦ Φ(y - x)` of the Green kernel is integrable on every ball. -/
private theorem integrableOn_ball_newtonianKernel_sub_pole (x z : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : IntegrableOn (fun y ↦ newtonianKernel n (y - x)) (ball z r) :=
  (integrableOn_ball_newtonianKernel_sub x z r).congr_fun
    (fun y _ ↦ newtonianKernel_sub_comm n x y) measurableSet_ball

/-- For a pole in the closed ball `‖x - c‖ ≤ R`, the corrector of the Green kernel of `B(c, R)`
is integrable on every ball `B(z, r)` with closure in `B(c, R)`. -/
private theorem integrableOn_ball_rescaledBallGreenCorrector {c x z : EuclideanSpace ℝ (Fin n)}
    {R r : ℝ} (hx : ‖x - c‖ ≤ R) (hsub : closedBall z r ⊆ ball c R) :
    IntegrableOn (rescaledBallGreenCorrector n c R x) (ball z r) :=
  ((((harmonicOnNhd_rescaledBallGreenCorrector hx).mono hsub).continuousOn.integrableOn_compact
    (isCompact_closedBall z r)).mono_set ball_subset_closedBall)

/-- The Green kernel of `B(c, R)` with a pole `x` in the closed ball `‖x - c‖ ≤ R` is integrable
on every ball `B(z, r)` with closure in `B(c, R)`. -/
theorem integrableOn_ball_rescaledBallGreenKernel {c x z : EuclideanSpace ℝ (Fin n)} {R r : ℝ}
    (hx : ‖x - c‖ ≤ R) (hsub : closedBall z r ⊆ ball c R) :
    IntegrableOn (rescaledBallGreenKernel n c R x) (ball z r) :=
  ((integrableOn_ball_newtonianKernel_sub_pole x z r).sub
    (integrableOn_ball_rescaledBallGreenCorrector hx hsub)).congr_fun
    (fun y _ ↦ (rescaledBallGreenKernel_def c R x y).symm) measurableSet_ball

/-- **The super-mean-value inequality for the Green kernel of a ball.** For a pole `x` in the
closed ball `‖x - c‖ ≤ R` and a ball `B(z, r)` with closure in `B(c, R)` not centred at the pole,
`∫_{B(z, r)} G_{c,R}(x, y) dy ≤ |B(z, r)| G_{c,R}(x, z)`: the Newtonian kernel lies above its
averages across its pole, and the harmonic corrector is equal to them. -/
theorem setIntegral_ball_rescaledBallGreenKernel_le {c x z : EuclideanSpace ℝ (Fin n)}
    {R r : ℝ} (hx : ‖x - c‖ ≤ R) (hsub : closedBall z r ⊆ ball c R) (hxz : x ≠ z) :
    ∫ y in ball z r, rescaledBallGreenKernel n c R x y ≤
      volume.real (ball z r) * rescaledBallGreenKernel n c R x z := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hΦ := setAverage_ball_newtonianKernel_sub_le hxz hr
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (measureReal_ball_pos volume z hr),
    newtonianKernel_sub_comm n x z,
    setIntegral_congr_fun measurableSet_ball fun y _ ↦ newtonianKernel_sub_comm n x y] at hΦ
  rw [setIntegral_congr_fun measurableSet_ball fun y _ ↦ rescaledBallGreenKernel_def c R x y,
    integral_sub (integrableOn_ball_newtonianKernel_sub_pole x z r)
      (integrableOn_ball_rescaledBallGreenCorrector hx hsub),
    ((harmonicOnNhd_rescaledBallGreenCorrector hx).mono hsub).setIntegral_ball_eq, smul_eq_mul,
    rescaledBallGreenKernel_def, mul_sub]
  linarith

/-- **The Green kernel of an interval is continuous.** In dimension one the Green kernel
`TauCeti.rescaledBallGreenKernel 1 c R` is jointly continuous, also on the diagonal: its
Newtonian part is `-|x - y| / 2`, and its corrector is the square root of a square. -/
theorem continuous_rescaledBallGreenKernel_one (c : EuclideanSpace ℝ (Fin 1)) (R : ℝ) :
    Continuous (Function.uncurry (rescaledBallGreenKernel 1 c R)) := by
  unfold Function.uncurry
  simp_rw [rescaledBallGreenKernel_def, newtonianKernel_one, rescaledBallGreenCorrector_def,
    ballGreenCorrector_def]
  exact Continuous.sub (by fun_prop) (continuous_const.mul (continuous_const.mul
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ‖R⁻¹ • (p.1 - c)‖ ^ 2 * ‖R⁻¹ • (p.2 - c)‖ ^ 2 -
        2 * ⟪R⁻¹ • (p.1 - c), R⁻¹ • (p.2 - c)⟫_ℝ + 1).rpow_const
      fun _ ↦ .inr (by norm_num))))

/-- The Green kernel of `B(c, R)` is jointly measurable. -/
@[fun_prop]
theorem measurable_rescaledBallGreenKernel (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Measurable (Function.uncurry (rescaledBallGreenKernel n c R)) := by
  unfold Function.uncurry
  simp_rw [rescaledBallGreenKernel_def]
  have := measurable_rescaledBallGreenCorrector n c R
  unfold Function.uncurry at this
  fun_prop

end TauCeti
