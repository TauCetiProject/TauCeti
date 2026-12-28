/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Green kernel and the Poisson kernel of the Euclidean unit ball

This file constructs the Dirichlet Green kernel of the unit ball of `ℝⁿ` by the method of
images.  For a pole `x` in the ball, the corrector

`φˣ(y) = Φ(‖x‖ (y - x*))`, with `x* = x / ‖x‖²`,

is the Newtonian kernel `Φ` with its pole at the reflection of `x` through the unit sphere,
rescaled so that it agrees with `Φ(y - x)` on the sphere.  It is harmonic away from the reflected
pole, in particular on a neighbourhood of the closed ball, so the Green kernel

`G(x, y) = Φ(y - x) - φˣ(y)`

is harmonic in `y` away from the pole and vanishes for `‖y‖ = 1`.  The corrector is written
through the identity `‖‖x‖ y - x / ‖x‖‖² = ‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1`, whose right-hand side is
defined at `x = 0` as well, where the corrector is the constant value of `Φ` on the unit sphere.

Outside dimension two, the outward normal derivative of `G(x, ·)` on the unit sphere is the
negative of the **Poisson kernel** of the ball,

`K(x, y) = (1 - ‖x‖²) / (n ωₙ ‖x - y‖ⁿ)`,

where `ωₙ` is the volume of the unit ball.  This is the boundary term of Green's representation
formula on the ball, and the kernel of the Poisson integral solving the Dirichlet problem for the
Laplacian there.  For a boundary point `y`, the identity `1 - ‖x‖² = -(2 ⟪y, x - y⟫ + ‖x - y‖²)`
writes `K(·, y)` as a combination of the dipole `⟪y, x - y⟫ ‖x - y‖⁻ⁿ` and the radial power
`‖x - y‖^(2 - n)`, both harmonic away from `y`; so `K(·, y)` is harmonic in its pole away from
`y`, in every dimension.

The kernel is normalized for the negative Laplacian, as `TauCeti.newtonianKernel` is.  In
dimension two that kernel vanishes identically, so the planar case is instead
`TauCeti.planarGreenKernel`, built from the logarithmic kernel.

## Main declarations

* `TauCeti.ballGreenCorrector`: the reflected Newtonian kernel correcting the boundary values.
* `TauCeti.harmonicOnNhd_ballGreenCorrector`: harmonicity of the corrector inside the ball.
* `TauCeti.continuousAt_ballGreenCorrector`, `TauCeti.contDiffOn_ballGreenCorrector`,
  `TauCeti.measurable_ballGreenCorrector`: joint continuity and smoothness off the reflection
  locus `‖x‖ ‖y‖ = 1`, and joint measurability.
* `TauCeti.ballGreenKernel`: the Dirichlet Green kernel of the unit ball.
* `TauCeti.ballGreenKernel_comm`: symmetry of the Green kernel in its two arguments.
* `TauCeti.harmonicAt_ballGreenKernel`: harmonicity in `y` away from the pole.
* `TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_left`,
  `TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_right`: vanishing when either argument lies on
  the unit sphere.
* `TauCeti.tendsto_ballGreenKernel_of_norm_eq_one_right`: the kernel tends to `0` at every point
  of the unit sphere.
* `TauCeti.ballGreenKernel_pos`: positivity inside the ball outside dimension two.
* `TauCeti.ballGreenKernel_le_newtonianKernel_sub`: outside dimension one, domination by the
  Newtonian kernel, since the corrector is nonnegative (`TauCeti.ballGreenCorrector_nonneg`).
* `TauCeti.ballGreenCorrector_one`, `TauCeti.ballGreenKernel_one`: in dimension one, the
  corrector is `-|1 - ⟪x, y⟫| / 2`, and the Green kernel is the classical
  `(|1 - ⟪x, y⟫| - ‖y - x‖) / 2`.
* `TauCeti.newtonianKernel_sub_lt_ballGreenKernel_one`: in dimension one, `Φ(y - x) < G(x, y)`
  whenever `⟪x, y⟫ ≠ 1`, so domination fails at every pair of points of the ball;
  `TauCeti.forall_ballGreenKernel_le_newtonianKernel_sub_iff`: the domination holds on the ball
  exactly when `n ≠ 1`.
* `TauCeti.abs_ballGreenKernel_le`: the bound `|G(x, y)| ≤ |Φ(y - x)| + |Φ(z)|`, `‖z‖ = 2`, off the
  diagonal of the ball, from the lower bound `TauCeti.newtonianKernel_le_ballGreenCorrector`.
* `TauCeti.exists_abs_ballGreenKernel_le`: hence `|G(x, y)| ≤ |Φ(x - y)| + C` off the diagonal of
  the ball, for some constant `C`.
* `TauCeti.measurable_ballGreenKernel`: joint measurability.
* `TauCeti.ballPoissonKernel`: the Poisson kernel of the unit ball.
* `TauCeti.ballPoissonKernel_eq_zero_of_norm_eq_one_left`: it vanishes for a pole on the sphere.
* `TauCeti.ballPoissonKernel_le_mul_ballPoissonKernel_zero`,
  `TauCeti.mul_ballPoissonKernel_zero_le_ballPoissonKernel`: on the unit sphere, the comparison of
  the Poisson kernel with pole `x` with the kernel with pole at the centre, the kernel bounds behind
  Harnack's inequality.
* `TauCeti.ballPoissonKernel_smul_comm`: symmetry of the Poisson kernel, `K(r x, y) = K(r y, x)` for
  `‖x‖ = ‖y‖`.
* `TauCeti.contDiffOn_ballPoissonKernel`: joint smoothness of the Poisson kernel off the diagonal.
* `TauCeti.harmonicAt_ballPoissonKernel_left`, `TauCeti.harmonicOnNhd_ballPoissonKernel_left`:
  for a boundary point `y`, the Poisson kernel is harmonic in its pole away from `y`.
* `TauCeti.fderiv_ballGreenKernel_normal`: the outward normal derivative of the Green kernel on
  the unit sphere is the negative Poisson kernel outside dimension two.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.4 (Green's function for a ball).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.5.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric TopologicalSpace

open scoped RealInnerProductSpace

/-! ### Reflection through the unit sphere -/

section Reflection

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The reflection polynomial `‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1` is at least `(1 - ‖x‖ ‖y‖)²`. -/
theorem one_sub_norm_mul_norm_sq_le (x y : F) :
    (1 - ‖x‖ * ‖y‖) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by
  nlinarith [real_inner_le_norm x y]

/-- The reflection polynomial is positive unless `‖x‖ ‖y‖ = 1`; in particular it is positive
whenever one of `x`, `y` lies in the open unit ball and the other in the closed one. -/
theorem norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos {x y : F} (h : ‖x‖ * ‖y‖ ≠ 1) :
    0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
  (sq_pos_iff.mpr (sub_ne_zero.mpr h.symm)).trans_le (one_sub_norm_mul_norm_sq_le x y)

omit [InnerProductSpace ℝ F] in
/-- If `x` lies in the open unit ball and `y` in the closed one, then `‖x‖ ‖y‖ ≠ 1`, so the
reflection polynomial is positive at `(x, y)`. -/
theorem norm_mul_norm_ne_one_of_norm_lt_one_of_norm_le_one {x y : F} (hx : ‖x‖ < 1)
    (hy : ‖y‖ ≤ 1) : ‖x‖ * ‖y‖ ≠ 1 :=
  ((mul_le_of_le_one_right (norm_nonneg x) hy).trans_lt hx).ne

/-- On the unit sphere, the reflection polynomial is the squared distance to the pole. -/
theorem norm_sub_sq_eq_of_norm_eq_one (x : F) {y : F} (hy : ‖y‖ = 1) :
    ‖y - x‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by
  rw [norm_sub_sq_real, hy, real_inner_comm x y]
  ring

end Reflection

/-! ### The corrector -/

variable {n : ℕ}

/-- The corrector of the Green kernel of the unit ball with pole `x`: the Newtonian kernel with
its pole at the reflection `x / ‖x‖²` of `x` through the unit sphere, dilated by `‖x‖` so that it
matches the Newtonian kernel with pole `x` on the sphere.  It is written through the reflection
polynomial `‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1`, so at `x = 0` it is the constant value of the Newtonian
kernel on the unit sphere rather than a separate case. -/
def ballGreenCorrector (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2)

/-- The defining formula for the corrector. -/
theorem ballGreenCorrector_def (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenCorrector n x y =
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
  rw [ballGreenCorrector]

/-- The corrector is symmetric in the pole and the variable. -/
theorem ballGreenCorrector_comm (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenCorrector n x y = ballGreenCorrector n y x := by
  rw [ballGreenCorrector_def, ballGreenCorrector_def, real_inner_comm, mul_comm (‖x‖ ^ 2)]

/-- Away from the pole `x = 0`, the corrector is the Newtonian kernel evaluated at
`‖x‖ • y - x / ‖x‖`, that is, the method-of-images formula `Φ(‖x‖ (y - x*))`. -/
theorem ballGreenCorrector_eq_newtonianKernel {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    ballGreenCorrector n x y = newtonianKernel n (‖x‖ • y - ‖x‖⁻¹ • x) := by
  rw [ballGreenCorrector_def, newtonianKernel_def,
    ← norm_sq_norm_smul_sub_inv_norm_smul (norm_ne_zero_iff.mpr hx) y,
    ← Real.sq_rpow_div_two (norm_nonneg _)]

/-- At the pole `x = 0`, the corrector is the constant value of the Newtonian kernel on the unit
sphere. -/
@[simp]
theorem ballGreenCorrector_zero_left (y : EuclideanSpace ℝ (Fin n)) :
    ballGreenCorrector n 0 y =
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
  simp [ballGreenCorrector_def]

/-- At the center `y = 0`, the corrector is the constant value of the Newtonian kernel on the unit
sphere. -/
@[simp]
theorem ballGreenCorrector_zero_right (x : EuclideanSpace ℝ (Fin n)) :
    ballGreenCorrector n x 0 =
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
  rw [ballGreenCorrector_comm, ballGreenCorrector_zero_left]

/-- For `y` on the unit sphere, the corrector agrees with the Newtonian kernel with pole `x`. -/
@[simp]
theorem ballGreenCorrector_eq_newtonianKernel_sub_of_norm_eq_one_right
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) :
    ballGreenCorrector n x y = newtonianKernel n (y - x) := by
  rw [ballGreenCorrector_def, newtonianKernel_def, ← norm_sub_sq_eq_of_norm_eq_one x hy,
    ← Real.sq_rpow_div_two (norm_nonneg _)]

/-- For a pole `x` on the unit sphere, the corrector agrees with the Newtonian kernel with
pole `x`. -/
@[simp]
theorem ballGreenCorrector_eq_newtonianKernel_sub_of_norm_eq_one_left
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (y : EuclideanSpace ℝ (Fin n)) :
    ballGreenCorrector n x y = newtonianKernel n (y - x) := by
  rw [ballGreenCorrector_comm, ballGreenCorrector_eq_newtonianKernel_sub_of_norm_eq_one_right y hx,
    newtonianKernel_sub_comm]

/-- The corrector is harmonic in `y` wherever the reflection polynomial
`‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1` is positive, that is, away from the reflected pole `x / ‖x‖²`; by
`norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos` this holds wherever `‖x‖ ‖y‖ ≠ 1`, in
particular on a neighbourhood of the closed unit ball when the pole `x` lies in the open ball. -/
theorem harmonicAt_ballGreenCorrector {x y : EuclideanSpace ℝ (Fin n)}
    (h : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) :
    HarmonicAt (ballGreenCorrector n x) y := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hfun : ballGreenCorrector n 0 = fun _ =>
        ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
      funext z
      exact ballGreenCorrector_zero_left z
    rw [hfun]
    exact harmonicAt_const _
  · have hfun : ballGreenCorrector n x =
        fun z => newtonianKernel n (-(‖x‖⁻¹ • x) + ‖x‖ • z) := by
      funext z
      rw [ballGreenCorrector_eq_newtonianKernel hx, sub_eq_neg_add]
    have hne : -(‖x‖⁻¹ • x) + ‖x‖ • y ≠ 0 := by
      intro hzero
      have hsq := norm_sq_norm_smul_sub_inv_norm_smul (norm_ne_zero_iff.mpr hx) y
      rw [sub_eq_neg_add, hzero, norm_zero] at hsq
      exact h.ne' (by simpa using hsq.symm)
    rw [hfun]
    exact (harmonicAt_comp_const_add_smul_iff (-(‖x‖⁻¹ • x)) (norm_ne_zero_iff.mpr hx)).2
      (harmonicAt_newtonianKernel n hne)

/-- The reflected-pole corrector is harmonic throughout the open unit ball whenever the
pole lies in the closed unit ball. -/
theorem harmonicOnNhd_ballGreenCorrector {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1) : HarmonicOnNhd (ballGreenCorrector n x)
      (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) := by
  intro y hy
  have hy' : ‖y‖ < 1 := by simpa using hy
  have hxy : ‖x‖ * ‖y‖ < 1 := by
    calc
      ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg y)
      _ = ‖y‖ := one_mul _
      _ < 1 := hy'
  exact harmonicAt_ballGreenCorrector
    (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hxy.ne)

/-- For a pole in the open unit ball, the corrector is harmonic on a neighbourhood of the closed
unit ball. -/
theorem harmonicOnNhd_ballGreenCorrector_closedBall {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    HarmonicOnNhd (ballGreenCorrector n x) (closedBall 0 1) := fun _ hy =>
  harmonicAt_ballGreenCorrector (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos
    (norm_mul_norm_ne_one_of_norm_lt_one_of_norm_le_one hx (mem_closedBall_zero_iff.1 hy)))

/-- The scalar identity turning the derivative of the corrector into the normalization of the
derivative of the Newtonian kernel. -/
private theorem inv_mul_div_two_mul_two (hn : n ≠ 2) (w : ℝ) :
    ((n : ℝ) * ((n : ℝ) - 2) * w)⁻¹ * ((2 - (n : ℝ)) / 2) * 2 = -((n : ℝ) * w)⁻¹ := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rcases eq_or_ne (n : ℝ) 0 with hn0 | hn0
  · simp [hn0]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  field_simp
  ring

/-- The Fréchet derivative of the corrector in `y`, wherever the reflection polynomial
`‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1` is positive. -/
theorem hasFDerivAt_ballGreenCorrector (hn : n ≠ 2) {x y : EuclideanSpace ℝ (Fin n)}
    (h : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) :
    HasFDerivAt (ballGreenCorrector n x)
      ((-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
          (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ (-(n : ℝ) / 2)) •
        (‖x‖ ^ 2 • innerSL ℝ y - innerSL ℝ x)) y := by
  have hpoly : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ ^ 2 * ‖z‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + 1)
      (‖x‖ ^ 2 • (2 • innerSL ℝ y) - (2 : ℝ) • innerSL ℝ x) y := by
    have h₁ := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (‖x‖ ^ 2)
    have h₂ := ((innerSL ℝ x).hasFDerivAt (x := y)).const_mul (2 : ℝ)
    simpa only [smul_eq_mul, innerSL_apply_apply, Pi.sub_apply] using (h₁.sub h₂).add_const 1
  have hfun : ballGreenCorrector n x = fun z =>
      ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (‖x‖ ^ 2 * ‖z‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
    funext z
    exact ballGreenCorrector_def x z
  rw [hfun]
  refine ((hpoly.rpow_const (Or.inl h.ne')).const_mul _).congr_fderiv ?_
  have hexp : (2 - (n : ℝ)) / 2 - 1 = -(n : ℝ) / 2 := by ring
  rw [hexp]
  ext v
  simp only [smul_apply, sub_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply]
  have := inv_mul_div_two_mul_two hn
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  linear_combination
    ((‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ (-(n : ℝ) / 2) *
      (‖x‖ ^ 2 * ⟪y, v⟫_ℝ - ⟪x, v⟫_ℝ)) * this

/-- The corrector is jointly continuous wherever `‖x‖ ‖y‖ ≠ 1`, that is, off the reflection
locus. -/
theorem continuousAt_ballGreenCorrector {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ * ‖y‖ ≠ 1) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ballGreenCorrector n p.1 p.2) (x, y) := by
  simp_rw [ballGreenCorrector_def]
  exact continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop)
    (Or.inl (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos h).ne'))

/-- The corrector is jointly smooth on the set where `‖x‖ ‖y‖ ≠ 1`, that is, off the reflection
locus. -/
theorem contDiffOn_ballGreenCorrector {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ballGreenCorrector n p.1 p.2) {p | ‖p.1‖ * ‖p.2‖ ≠ 1} := by
  simp_rw [ballGreenCorrector_def]
  refine contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne ?_ fun p hp =>
    (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hp).ne')
  exact (((contDiff_norm_sq ℝ).comp contDiff_fst).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
    |>.sub (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd))
    |>.add contDiff_const).contDiffOn

/-- The corrector is jointly measurable. -/
@[fun_prop]
theorem measurable_ballGreenCorrector (n : ℕ) :
    Measurable (Function.uncurry (ballGreenCorrector n)) := by
  unfold Function.uncurry
  simp_rw [ballGreenCorrector_def]
  fun_prop

/-! ### The Green kernel -/

/-- The Dirichlet Green kernel of the Euclidean unit ball with pole `x`: the Newtonian kernel
with pole `x`, corrected by the reflected kernel so that the difference vanishes on the unit
sphere.  For a pole in the open ball it is harmonic in `y` away from `x`. -/
def ballGreenKernel (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  newtonianKernel n (y - x) - ballGreenCorrector n x y

/-- The defining formula for the Green kernel of the unit ball. -/
theorem ballGreenKernel_def (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernel n x y = newtonianKernel n (y - x) - ballGreenCorrector n x y := by
  rw [ballGreenKernel]

/-- In dimension two the normalizing constants of the Newtonian kernel and of the corrector are
`0⁻¹ = 0`, so `TauCeti.ballGreenKernel 2` is the zero function. -/
@[simp]
theorem ballGreenKernel_two : ballGreenKernel 2 = 0 :=
  funext₂ fun x y => by simp [ballGreenKernel_def, ballGreenCorrector_def]

/-- In dimension zero the normalizing constants of the Newtonian kernel and of the corrector are
`0⁻¹ = 0`, so `TauCeti.ballGreenKernel 0` is the zero function. -/
@[simp]
theorem ballGreenKernel_dim_zero : ballGreenKernel 0 = 0 :=
  funext₂ fun x y => by simp [ballGreenKernel_def, ballGreenCorrector_def]

/-- The Green kernel with pole `x`, as a function of the variable. -/
private theorem ballGreenKernel_fun (x : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernel n x = fun z => newtonianKernel n (z - x) - ballGreenCorrector n x z := by
  funext z
  exact ballGreenKernel_def x z

/-- The Green kernel of the unit ball is symmetric in the pole and the variable. -/
theorem ballGreenKernel_comm (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernel n x y = ballGreenKernel n y x := by
  rw [ballGreenKernel_def, ballGreenKernel_def, newtonianKernel_sub_comm,
    ballGreenCorrector_comm]

/-- The Green kernel of the unit ball vanishes for `y` on the unit sphere. -/
@[simp]
theorem ballGreenKernel_eq_zero_of_norm_eq_one_right (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) :
    ballGreenKernel n x y = 0 := by
  rw [ballGreenKernel_def, ballGreenCorrector_eq_newtonianKernel_sub_of_norm_eq_one_right x hy,
    sub_self]

/-- The Green kernel of the unit ball vanishes for a pole `x` on the unit sphere. -/
@[simp]
theorem ballGreenKernel_eq_zero_of_norm_eq_one_left {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernel n x y = 0 := by
  rw [ballGreenKernel_comm, ballGreenKernel_eq_zero_of_norm_eq_one_right y hx]

/-- The Green kernel of the unit ball is harmonic in `y` away from the pole, wherever the
reflection polynomial `‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1` is positive. -/
theorem harmonicAt_ballGreenKernel {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x)
    (h : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) :
    HarmonicAt (ballGreenKernel n x) y := by
  rw [ballGreenKernel_fun]
  exact (harmonicAt_newtonianKernel_sub n hxy).sub (harmonicAt_ballGreenCorrector h)

open Filter Topology in
/-- The Green kernel of the unit ball with any pole `x` tends to `0` at every point `ξ` of the
unit sphere. -/
theorem tendsto_ballGreenKernel_of_norm_eq_one_right (x : EuclideanSpace ℝ (Fin n))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) : Tendsto (ballGreenKernel n x) (𝓝 ξ) (𝓝 0) := by
  rcases eq_or_ne ‖x‖ 1 with hx | hx
  · -- For a pole on the sphere the kernel vanishes identically.
    have h0 : ballGreenKernel n x = fun _ ↦ 0 :=
      funext (ballGreenKernel_eq_zero_of_norm_eq_one_left hx)
    rw [h0]
    exact tendsto_const_nhds
  have hξx : ξ ≠ x := fun h ↦ hx (h ▸ hξ)
  have hpos : 0 < ‖x‖ ^ 2 * ‖ξ‖ ^ 2 - 2 * ⟪x, ξ⟫_ℝ + 1 :=
    norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (by rw [hξ, mul_one]; exact hx)
  simpa [ballGreenKernel_eq_zero_of_norm_eq_one_right x hξ] using
    (harmonicAt_ballGreenKernel hξx hpos).1.continuousAt.tendsto

/-- For a pole in the closed unit ball, the Green kernel is harmonic on the punctured open ball. -/
theorem harmonicOnNhd_ballGreenKernel {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    HarmonicOnNhd (ballGreenKernel n x) (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {x}) := by
  intro y hy
  rw [Set.mem_sdiff, mem_ball_zero_iff, Set.mem_singleton_iff] at hy
  have hxy : ‖x‖ * ‖y‖ < 1 :=
    (mul_le_of_le_one_left (norm_nonneg y) hx).trans_lt hy.1
  exact harmonicAt_ballGreenKernel hy.2
    (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hxy.ne)

/-- Outside dimension two, the Green kernel of the unit ball is positive inside the ball away
from the pole. -/
theorem ballGreenKernel_pos (hn : n ≠ 2) {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (hxy : y ≠ x) :
    0 < ballGreenKernel n x y := by
  have hsub : 0 < ‖y - x‖ ^ 2 := by
    have : y - x ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  have hlt : ‖y - x‖ ^ 2 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by
    have hx' : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hy' : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    rw [norm_sub_sq_real, real_inner_comm x y]
    nlinarith [mul_pos hx' hy']
  rw [ballGreenKernel_def, ballGreenCorrector_def, newtonianKernel_def,
    ← Real.sq_rpow_div_two (norm_nonneg _), mul_sub]
  exact sub_pos.mpr (by simpa only [mul_sub] using
    (newtonianKernel_rpow_sq_lt n hn
      (pos_of_ne_euclideanSpace hxy) hsub hlt))

/-- The Fréchet derivative of the Green kernel of the unit ball in `y`, away from the pole and
wherever the reflection polynomial `‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1` is positive. -/
theorem hasFDerivAt_ballGreenKernel (hn : n ≠ 2) {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x)
    (h : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) :
    HasFDerivAt (ballGreenKernel n x)
      ((-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
          ‖y - x‖ ^ (-(n : ℝ))) • innerSL ℝ (y - x) -
        (-(((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
          (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ (-(n : ℝ) / 2)) •
        (‖x‖ ^ 2 • innerSL ℝ y - innerSL ℝ x)) y := by
  rw [ballGreenKernel_fun]
  exact (hasFDerivAt_newtonianKernel_sub n hn hxy).sub (hasFDerivAt_ballGreenCorrector hn h)

/-- Outside dimension one the corrector of the Green kernel of the unit ball is nonnegative; in
dimensions zero and two it vanishes. -/
theorem ballGreenCorrector_nonneg (hn : n ≠ 1) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ballGreenCorrector n x y := by
  have hc : 0 ≤ (n : ℝ) * ((n : ℝ) - 2) := by
    obtain rfl | hn2 : n = 0 ∨ 2 ≤ n := by omega
    · simp
    · have hn2ℝ : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      exact mul_nonneg (by linarith) (by linarith)
  rw [ballGreenCorrector_def]
  exact mul_nonneg (inv_nonneg.2 (mul_nonneg hc (volume_real_unitBall_pos n).le))
    (Real.rpow_nonneg ((sq_nonneg _).trans (one_sub_norm_mul_norm_sq_le x y)) _)

/-- **The Green kernel of the unit ball is dominated by the Newtonian kernel.** Outside dimension
one, `G(x, y) ≤ Φ(y - x)` for all `x` and `y`. -/
theorem ballGreenKernel_le_newtonianKernel_sub (hn : n ≠ 1) (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernel n x y ≤ newtonianKernel n (y - x) := by
  rw [ballGreenKernel_def]
  exact sub_le_self _ (ballGreenCorrector_nonneg hn x y)

/-- In dimension one the corrector of the Green kernel of the unit ball is `-|1 - ⟪x, y⟫| / 2`:
on the line `⟪x, y⟫² = ‖x‖² ‖y‖²`, so the reflection polynomial is `(1 - ⟪x, y⟫)²`. -/
theorem ballGreenCorrector_one (x y : EuclideanSpace ℝ (Fin 1)) :
    ballGreenCorrector 1 x y = -|1 - ⟪x, y⟫_ℝ| / 2 := by
  have hP : ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 = (1 - ⟪x, y⟫_ℝ) ^ 2 := by
    have hxy : ⟪x, y⟫_ℝ = x 0 * y 0 := by simp [PiLp.inner_apply, mul_comm]
    rw [hxy, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_one]
    ring
  rw [ballGreenCorrector_def,
    volume_real_ball_of_finrank_eq_one finrank_euclideanSpace_fin 0 zero_le_one, hP]
  norm_num [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, div_eq_inv_mul]

/-- **The Green kernel of the unit interval.** In dimension one
`G(x, y) = (|1 - ⟪x, y⟫| - ‖y - x‖) / 2`; for `x`, `y` in `(-1, 1)` this is the classical
`(1 - x y - |x - y|) / 2`. -/
theorem ballGreenKernel_one (x y : EuclideanSpace ℝ (Fin 1)) :
    ballGreenKernel 1 x y = (|1 - ⟪x, y⟫_ℝ| - ‖y - x‖) / 2 := by
  rw [ballGreenKernel_def, newtonianKernel_one, ballGreenCorrector_one]
  ring

/-- **In dimension one the Green kernel of the unit ball lies strictly above the Newtonian
kernel**: `Φ(y - x) < G(x, y)` whenever `⟪x, y⟫ ≠ 1`, in particular for all `x`, `y` in the open
unit ball. So the domination `G(x, y) ≤ Φ(y - x)` of
`TauCeti.ballGreenKernel_le_newtonianKernel_sub` fails at every pair of points of the ball when
`n = 1`: there `G(x, y) - Φ(y - x) = |1 - ⟪x, y⟫| / 2` is the negative of the corrector. -/
theorem newtonianKernel_sub_lt_ballGreenKernel_one {x y : EuclideanSpace ℝ (Fin 1)}
    (hxy : ⟪x, y⟫_ℝ ≠ 1) :
    newtonianKernel 1 (y - x) < ballGreenKernel 1 x y := by
  have h : 0 < |1 - ⟪x, y⟫_ℝ| := abs_pos.2 (sub_ne_zero.2 hxy.symm)
  rw [ballGreenKernel_def, ballGreenCorrector_one]
  linarith

/-- **The Green kernel of the unit ball is dominated by the Newtonian kernel exactly outside
dimension one.** `G(x, y) ≤ Φ(y - x)` for all `x`, `y` in the open unit ball of `ℝⁿ` if and only
if `n ≠ 1`. In dimension two both kernels vanish identically, and the planar Green kernel
`TauCeti.planarGreenKernel` built from the logarithmic kernel is not dominated either
(`TauCeti.planarNewtonianKernel_sub_lt_planarGreenKernel_neg`). -/
theorem forall_ballGreenKernel_le_newtonianKernel_sub_iff :
    (∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ < 1 → ‖y‖ < 1 →
      ballGreenKernel n x y ≤ newtonianKernel n (y - x)) ↔ n ≠ 1 := by
  refine ⟨?_, fun hn x y _ _ => ballGreenKernel_le_newtonianKernel_sub hn x y⟩
  rintro h rfl
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 1))‖ < 1 := by simp
  exact (newtonianKernel_sub_lt_ballGreenKernel_one (by simp)).not_ge (h 0 0 h0 h0)

/-- The corrector is bounded below by the value of the Newtonian kernel at distance `2` whenever
`‖x‖ ‖y‖ < 1`: outside dimension two the corrector is the radially decreasing profile of `Φ` at
the square root of the reflection polynomial `‖x‖² ‖y‖² - 2 ⟪x, y⟫ + 1`, which lies in `(0, 4]`,
and in dimension two both sides vanish. -/
theorem newtonianKernel_le_ballGreenCorrector {x y z : EuclideanSpace ℝ (Fin n)}
    (hxy : ‖x‖ * ‖y‖ < 1) (hz : ‖z‖ = 2) :
    newtonianKernel n z ≤ ballGreenCorrector n x y := by
  obtain rfl | hn := eq_or_ne n 2
  · simp [newtonianKernel_def, ballGreenCorrector_def]
  have hn0 : 0 < n := pos_of_ne_euclideanSpace (x := z) (y := 0) (by rintro rfl; norm_num at hz)
  have hpos := norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hxy.ne
  have hle : ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 ≤ (2 : ℝ) ^ 2 := by
    have hi := neg_le_of_abs_le (abs_real_inner_le_norm x y)
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  rw [newtonianKernel_def, ← Real.sq_rpow_div_two (norm_nonneg z), hz, ballGreenCorrector_def]
  rcases hle.lt_or_eq with hlt | heq
  · exact (newtonianKernel_rpow_sq_lt n hn hn0 hpos hlt).le
  · rw [heq]

/-- The Green kernel of the unit ball is bounded off the diagonal by
`|G(x, y)| ≤ |Φ(y - x)| + |Φ(z)|` for any `z` with `‖z‖ = 2`; so `|G(x, ·)|` is integrable over the
ball, uniformly in `x`. -/
theorem abs_ballGreenKernel_le {x y z : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hxy : y ≠ x) (hz : ‖z‖ = 2) :
    |ballGreenKernel n x y| ≤ |newtonianKernel n (y - x)| + |newtonianKernel n z| := by
  obtain rfl | hn := eq_or_ne n 2
  · simp [ballGreenKernel_def, newtonianKernel_def, ballGreenCorrector_def]
  have hG := ballGreenKernel_pos hn hx hy hxy
  have hφ := newtonianKernel_le_ballGreenCorrector
    ((mul_le_of_le_one_left (norm_nonneg y) hx.le).trans_lt hy) hz
  rw [abs_of_pos hG]
  rw [ballGreenKernel_def] at hG ⊢
  linarith [le_abs_self (newtonianKernel n (y - x)), neg_abs_le (newtonianKernel n z)]

/-- **The Green kernel of the unit ball is dominated by the Newtonian kernel.** There is a constant
`C` with `|G(x, y)| ≤ |Φ(x - y)| + C` for all `x ≠ y` in the unit ball. -/
theorem exists_abs_ballGreenKernel_le (n : ℕ) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1, x ≠ y →
      |ballGreenKernel n x y| ≤ |newtonianKernel n (x - y)| + C := by
  rcases n with _ | n
  · exact ⟨0, fun x _ y _ hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩
  refine ⟨|newtonianKernel (n + 1) (EuclideanSpace.single 0 2)|, fun x hx y hy hxy ↦ ?_⟩
  rw [newtonianKernel_sub_comm _ x y]
  exact abs_ballGreenKernel_le (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy) hxy.symm (by simp)

/-- The Green kernel of the unit ball is jointly measurable. -/
@[fun_prop]
theorem measurable_ballGreenKernel (n : ℕ) :
    Measurable (Function.uncurry (ballGreenKernel n)) := by
  unfold Function.uncurry
  simp_rw [ballGreenKernel_def]
  fun_prop

/-! ### The Poisson kernel -/

/-- The Poisson kernel of the Euclidean unit ball,

`K(x, y) = (1 - ‖x‖²) / (n ωₙ ‖x - y‖ⁿ)`,

for `x` in the ball and `y` on the unit sphere; `ωₙ` is the volume of the unit ball.  Outside
dimension two, it is the negative outward normal derivative of `ballGreenKernel n x` on the
sphere. -/
def ballPoissonKernel (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) /
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖x - y‖ ^ n)

/-- The defining formula for the Poisson kernel of the unit ball. -/
theorem ballPoissonKernel_def (x y : EuclideanSpace ℝ (Fin n)) :
    ballPoissonKernel n x y =
      (1 - ‖x‖ ^ 2) /
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖x - y‖ ^ n) := by
  rw [ballPoissonKernel]

/-- The Poisson kernel of the unit ball vanishes for a pole `x` on the unit sphere. -/
@[simp]
theorem ballPoissonKernel_eq_zero_of_norm_eq_one_left {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (y : EuclideanSpace ℝ (Fin n)) : ballPoissonKernel n x y = 0 := by
  rw [ballPoissonKernel_def, hx]
  simp

/-- **Symmetry of the Poisson kernel.** For two points `x` and `y` of the same norm, moving the
radial factor `r` from one to the other does not change the kernel: `K(r x, y) = K(r y, x)`. -/
theorem ballPoissonKernel_smul_comm {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ = ‖y‖) (r : ℝ) :
    ballPoissonKernel n (r • x) y = ballPoissonKernel n (r • y) x := by
  have hdist : ‖r • x - y‖ = ‖r • y - x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, inner_smul_left, inner_smul_left, real_inner_comm, h]
  rw [ballPoissonKernel_def, ballPoissonKernel_def, hdist, norm_smul, norm_smul, h]

/-- The Poisson kernel of the unit ball is positive for a pole in the open ball and any other
point. -/
theorem ballPoissonKernel_pos {x y : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (hxy : x ≠ y) :
    0 < ballPoissonKernel n x y := by
  have hn : 0 < n := pos_of_ne_euclideanSpace hxy
  have hω := volume_real_unitBall_pos n
  have hsub : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hx' : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [ballPoissonKernel_def]
  positivity

/-- The Poisson kernel with a pole in the open ball is positive on the unit sphere. -/
theorem ballPoissonKernel_pos_on_sphere (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ballPoissonKernel n x y := by
  apply ballPoissonKernel_pos hx
  intro h
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  rw [h] at hx
  linarith

/-- On the unit sphere, the Poisson kernel with pole `x` is at most
`(1 + ‖x‖) / (1 - ‖x‖) ^ (n - 1)` times the Poisson kernel with pole at the centre, which is the
constant `1 / (n ωₙ)`.  This is the upper half of the kernel comparison behind Harnack's
inequality with the sharp constant. -/
theorem ballPoissonKernel_le_mul_ballPoissonKernel_zero {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) :
    ballPoissonKernel n x y ≤ (1 + ‖x‖) / (1 - ‖x‖) ^ (n - 1) * ballPoissonKernel n 0 y := by
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (pos_of_ne_euclideanSpace hy0).ne'
  have hN := mul_pos (Nat.cast_pos.mpr k.succ_pos) (volume_real_unitBall_pos (k + 1))
  -- The distance from the pole to the boundary point is at least `1 - ‖x‖`.
  have hm : 1 - ‖x‖ ≤ ‖x - y‖ := by
    simpa [hy, norm_sub_rev] using norm_sub_norm_le y x
  rw [ballPoissonKernel_def, ballPoissonKernel_def, Nat.add_sub_cancel]
  generalize ((k + 1 : ℕ) : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) = N
    at hN ⊢
  simp only [norm_zero, zero_sub, norm_neg, hy, one_pow, mul_one]
  calc (1 - ‖x‖ ^ 2) / (N * ‖x - y‖ ^ (k + 1))
      ≤ (1 - ‖x‖ ^ 2) / (N * (1 - ‖x‖) ^ (k + 1)) := by
        gcongr
        nlinarith [norm_nonneg x]
    _ = (1 + ‖x‖) / (1 - ‖x‖) ^ k * ((1 - 0 ^ 2) / N) := by
        field_simp
        ring

/-- On the unit sphere, the Poisson kernel with pole `x` is at least
`(1 - ‖x‖) / (1 + ‖x‖) ^ (n - 1)` times the Poisson kernel with pole at the centre.  This is the
lower half of the kernel comparison behind Harnack's inequality with the sharp constant. -/
theorem mul_ballPoissonKernel_zero_le_ballPoissonKernel {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) :
    (1 - ‖x‖) / (1 + ‖x‖) ^ (n - 1) * ballPoissonKernel n 0 y ≤ ballPoissonKernel n x y := by
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (pos_of_ne_euclideanSpace hy0).ne'
  have hN := mul_pos (Nat.cast_pos.mpr k.succ_pos) (volume_real_unitBall_pos (k + 1))
  have hm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by simp [h, hy] at hx)
  -- The distance from the pole to the boundary point is at most `1 + ‖x‖`.
  have hm' : ‖x - y‖ ≤ 1 + ‖x‖ := by
    simpa [hy, add_comm] using norm_sub_le x y
  rw [ballPoissonKernel_def, ballPoissonKernel_def, Nat.add_sub_cancel]
  generalize ((k + 1 : ℕ) : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) = N
    at hN ⊢
  simp only [norm_zero, zero_sub, norm_neg, hy, one_pow, mul_one]
  calc (1 - ‖x‖) / (1 + ‖x‖) ^ k * ((1 - 0 ^ 2) / N)
      = (1 - ‖x‖ ^ 2) / (N * (1 + ‖x‖) ^ (k + 1)) := by
        field_simp
        ring
    _ ≤ (1 - ‖x‖ ^ 2) / (N * ‖x - y‖ ^ (k + 1)) := by
        gcongr
        nlinarith [norm_nonneg x]

/-- The Poisson kernel of the unit ball is smooth, jointly in the pole and the boundary variable,
away from the diagonal. -/
theorem contDiffOn_ballPoissonKernel {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ballPoissonKernel n p.1 p.2) {p | p.1 ≠ p.2} := by
  intro p hp
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hn : (0 : ℝ) < n := by exact_mod_cast pos_of_ne_euclideanSpace hsub
  have hω := volume_real_unitBall_pos n
  have hden : (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖p.1 - p.2‖ ^ n ≠
      0 := by
    have := norm_pos_iff.mpr hsub
    positivity
  simp only [ballPoissonKernel_def]
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.div ?_ ?_ hden)
  · exact contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_fst)
  · exact contDiffAt_const.mul (((contDiffAt_norm ℝ hsub).comp p
      (contDiffAt_fst.sub contDiffAt_snd)).pow n)

/-- The Poisson kernel is continuous as a function of the boundary point. -/
theorem continuous_ballPoissonKernel_on_sphere (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ballPoissonKernel n x y) := by
  by_cases hx : ‖x‖ = 1
  · simp only [ballPoissonKernel_eq_zero_of_norm_eq_one_left hx]
    exact continuous_const
  refine (contDiffOn_ballPoissonKernel (n := n) (k := 0)).continuousOn.comp_continuous
    (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (x, (y : EuclideanSpace ℝ (Fin n))))
    (continuous_const.prodMk continuous_subtypeVal) ?_
  intro y hxy
  exact hx ((congrArg norm hxy).trans (norm_eq_of_mem_sphere y))

/-- The Poisson kernel is integrable over any subset of the sphere. -/
theorem integrableOn_ballPoissonKernel
    (x : EuclideanSpace ℝ (Fin n))
    (s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    IntegrableOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ballPoissonKernel n x y) s volume.toSphere := by
  have hint : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ballPoissonKernel n x y) volume.toSphere := by
    simpa only [integrableOn_univ] using
      (continuous_ballPoissonKernel_on_sphere x).continuousOn.integrableOn_compact
        isCompact_univ
  exact hint.integrableOn

/-- For a boundary point `y`, the Poisson kernel splits, away from `y`, into a dipole and a
radial power centred at `y`, using `1 - ‖x‖² = -(2 ⟪y, x - y⟫ + ‖x - y‖²)` on the unit sphere. -/
private theorem ballPoissonKernel_eq_of_norm_eq_one {x y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    ballPoissonKernel n x y =
      -((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (⟪(2 : ℝ) • y, x - y⟫_ℝ * ‖x - y‖ ^ (-(n : ℝ)) + ‖x - y‖ ^ (2 - n : ℝ)) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnum : 1 - ‖x‖ ^ 2 = -(2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2) := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hy, real_inner_comm]
    ring
  have hsplit : ‖x - y‖ ^ (2 - n : ℝ) = ‖x - y‖ ^ 2 * ‖x - y‖ ^ (-(n : ℝ)) := by
    rw [sub_eq_add_neg (2 : ℝ), Real.rpow_add hpos, Real.rpow_two]
  rw [ballPoissonKernel_def, hnum, hsplit, real_inner_smul_left, Real.rpow_neg hpos.le,
    Real.rpow_natCast, div_eq_mul_inv, mul_inv]
  ring

/-- For a point `y` of the unit sphere, the Poisson kernel `x ↦ K(x, y)` is harmonic in its pole
`x` away from `y`, in particular throughout the open unit ball. -/
theorem harmonicAt_ballPoissonKernel_left {x y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1)
    (hxy : x ≠ y) :
    HarmonicAt (fun z ↦ ballPoissonKernel n z y) x := by
  set c := -((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hG : HarmonicAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      c * (⟪(2 : ℝ) • y, w⟫_ℝ * ‖w‖ ^ (-(n : ℝ)) + ‖w‖ ^ (2 - n : ℝ))) (x + -y) := by
    have hw : x + -y ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
    have h := ((harmonicAt_inner_mul_norm_rpow_neg_finrank ((2 : ℝ) • y) hw).add
      (harmonicAt_norm_rpow_two_sub_finrank hw)).const_smul (c := c)
    simp only [finrank_euclideanSpace_fin] at h
    exact h
  have heq : (fun z ↦ ballPoissonKernel n z y) =ᶠ[nhds x] fun z ↦
      c * (⟪(2 : ℝ) • y, z + -y⟫_ℝ * ‖z + -y‖ ^ (-(n : ℝ)) + ‖z + -y‖ ^ (2 - n : ℝ)) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    rw [← sub_eq_add_neg, ballPoissonKernel_eq_of_norm_eq_one hy hz]
  exact (harmonicAt_congr_nhds heq).2 (harmonicAt_comp_add_right_iff.2 hG)

/-- For a point `y` of the unit sphere, the Poisson kernel `x ↦ K(x, y)` is harmonic on the
complement of `{y}`. -/
theorem harmonicOnNhd_ballPoissonKernel_left {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) :
    HarmonicOnNhd (fun z ↦ ballPoissonKernel n z y) {y}ᶜ :=
  fun _ hx ↦ harmonicAt_ballPoissonKernel_left hy hx

/-- **Outside dimension two, the Poisson kernel is the negative normal derivative of the Green
kernel.** On the unit sphere, the derivative of the Green kernel with pole `x`, taken in the
direction of the outward unit normal `y`, is the negative of the Poisson kernel. For a pole on
the sphere both sides vanish. -/
theorem fderiv_ballGreenKernel_normal (hn : n ≠ 2) {x y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ = 1) :
    fderiv ℝ (ballGreenKernel n x) y y = -ballPoissonKernel n x y := by
  by_cases hx : ‖x‖ = 1
  · simp [funext (ballGreenKernel_eq_zero_of_norm_eq_one_left hx),
      ballPoissonKernel_eq_zero_of_norm_eq_one_left hx]
  have hxy : y ≠ x := by
    rintro rfl
    exact hx hy
  have h : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
    norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (by rw [hy, mul_one]; exact hx)
  have _ : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [(hasFDerivAt_ballGreenKernel hn hxy h).fderiv, ← norm_sub_sq_eq_of_norm_eq_one x hy,
    ballPoissonKernel_def, norm_sub_rev x y]
  have hpow : (‖y - x‖ ^ 2) ^ (-(n : ℝ) / 2) = ‖y - x‖ ^ (-(n : ℝ)) :=
    Real.sq_rpow_div_two (norm_nonneg _) _
  have hinv : ‖y - x‖ ^ (-(n : ℝ)) = (‖y - x‖ ^ n)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_left,
    real_inner_self_eq_norm_sq, hy, real_inner_comm y x, hpow, hinv]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- Outside dimension two, the radial derivative of the Green kernel of the unit ball at a
boundary point `y`, along the ray from the center through `y`, is the negative of the Poisson
kernel. -/
theorem hasDerivAt_ballGreenKernel_radial (hn : n ≠ 2) {x y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ = 1) :
    HasDerivAt (fun t : ℝ => ballGreenKernel n x (t • y)) (-ballPoissonKernel n x y) 1 := by
  by_cases hx : ‖x‖ = 1
  · simpa [ballPoissonKernel_eq_zero_of_norm_eq_one_left hx, hx] using
      hasDerivAt_const (1 : ℝ) (0 : ℝ)
  have hxy : y ≠ x := by
    rintro rfl
    exact hx hy
  have h : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
    norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (by rw [hy, mul_one]; exact hx)
  have hG := hasFDerivAt_ballGreenKernel hn hxy h
  have hcurve : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hG' : HasFDerivAt (ballGreenKernel n x) (fderiv ℝ (ballGreenKernel n x) y)
      ((fun t : ℝ => t • y) 1) := by
    simpa only [one_smul] using hG.differentiableAt.hasFDerivAt
  have hcomp := hG'.comp_hasDerivAt (1 : ℝ) hcurve
  rw [← fderiv_ballGreenKernel_normal hn hy]
  exact hcomp

end TauCeti

end
