/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# The Appell transform of the heat equation on the line

Functions `u : ℝ → ℝ → ℝ` take the time first, so `u t` is the spatial slice at time `t`, and
the heat operator is `∂ₜu - ∂ₓ²u`, with `∂ₜu = deriv (fun s ↦ u s x) t` and
`∂ₓ²u = iteratedDeriv 2 (u t) x`.

The **Appell transform** of `u` is

`v(t, x) = K_t(x) u(-1/t, x/t)`,

where `K_t(x) = (4πt)^(-1/2) exp(-x² / (4t))` is the heat kernel. It is used for `t > 0`, where
`-1/t < 0`: it carries functions defined at negative times to functions defined at positive
times. Its point is the identity

`∂ₜv(t, x) - ∂ₓ²v(t, x) = t⁻² K_t(x) (∂ₜu - ∂ₓ²u)(-1/t, x/t)`,

valid at every `t > 0` where `u` is of class `C²` near `(-1/t, x/t)`. So the transform maps
solutions of the heat equation to solutions, and, since `t⁻² K_t(x) > 0`, subsolutions to
subsolutions. This is how statements about nonnegative solutions on `(0, ∞)` give statements about
nonnegative ancient solutions, defined at all negative times: the transform preserves
nonnegativity, and `u` is recovered from `v` by the inversion formula
`v(-1/t, -x/t) = K_{-1/t}(-x/t) u(t, x)`, whose kernel factor is positive for `t < 0`.

For instance, `u = 1` is carried to the heat kernel itself, and the solution
`u(t, x) = exp(bx + b²t)` to the translated kernel `K_t(x - 2b)`.

## Main declarations

* `TauCeti.appellTransform`: the Appell transform `K_t(x) u(-1/t, x/t)`.
* `TauCeti.contDiffAt_appellTransform_uncurry`, `TauCeti.contDiffOn_appellTransform_uncurry`: the
  transform of a function of class `Cⁿ` is of class `Cⁿ` on the corresponding set of positive
  times.
* `TauCeti.contDiffAt_appellTransform`: the same for the time slices.
* `TauCeti.appellTransform_nonneg`: the transform preserves nonnegativity.
* `TauCeti.hasDerivAt_appellTransform`: the identity for the heat operator above.
* `TauCeti.hasDerivAt_appellTransform_of_deriv_eq`: the transform of a solution is a solution.
* `TauCeti.appellTransform_neg_inv`: the inversion formula.
* `TauCeti.appellTransform_one`, `TauCeti.appellTransform_exp`: the transforms of `1` and of
  `exp(bx + b²t)`.

## References

* P. Appell, *Sur l'équation `∂²z/∂x² - ∂z/∂y = 0` et la théorie de la chaleur*, J. Math. Pures
  Appl. (4) 8 (1892), 187–216.
* D. V. Widder, *The role of the Appell transformation in the theory of heat conduction*, Trans.
  Amer. Math. Soc. 109 (1963), 121–134.
* F. Güngör, *Equivalence and symmetries for linear parabolic equations and applications
  revisited*, arXiv:1501.01481, Example 2.4.
-/

public section

noncomputable section

namespace TauCeti

open Function Real Topology

variable {u : ℝ → ℝ → ℝ} {t x : ℝ}

/-- The **Appell transform** `K_t(x) u(-1/t, x/t)` of a function `u` of time and space on the line,
where `K_t` is the heat kernel. It is meaningful for `t > 0`. -/
def appellTransform (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  heatKernel t x * u (-t⁻¹) (x / t)

/-- The defining formula of the Appell transform. -/
theorem appellTransform_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    appellTransform u t x = heatKernel t x * u (-t⁻¹) (x / t) :=
  (rfl)

/-- A time slice of the Appell transform. -/
private theorem appellTransform_eq (u : ℝ → ℝ → ℝ) (t : ℝ) :
    appellTransform u t = fun y ↦ heatKernel t y * u (-t⁻¹) (y / t) :=
  funext (appellTransform_apply u t)

/-- The heat kernel on the line, `K_t(x) = (4πt)^(-1/2) exp(-x² / (4t))`. -/
private theorem heatKernel_real_apply (t x : ℝ) :
    heatKernel t x = (4 * π * t) ^ (-(1 : ℝ) / 2) * exp (-x ^ 2 / (4 * t)) := by
  simp [heatKernel_apply, Module.finrank_self, sq_abs]

/-- The Appell transform of the constant `1` is the heat kernel. -/
@[simp]
theorem appellTransform_one (t x : ℝ) : appellTransform (fun _ _ ↦ 1) t x = heatKernel t x := by
  simp [appellTransform_apply]

/-- The Appell transform of the solution `exp(bx + b²t)` of the heat equation is the translated
heat kernel `K_t(x - 2b)`. -/
theorem appellTransform_exp (b t x : ℝ) :
    appellTransform (fun s y ↦ exp (b * y + b ^ 2 * s)) t x = heatKernel t (x - 2 * b) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [appellTransform_apply, heatKernel_real_apply]
  · rw [appellTransform_apply, heatKernel_real_apply, heatKernel_real_apply, mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring

/-- **Inversion of the Appell transform.** For `t ≠ 0`, the transform of `u` at
`(-1/t, -x/t)` is `K_{-1/t}(-x/t) u(t, x)`. For `t < 0` the kernel factor is positive, so this
recovers `u` on negative times from its transform on positive times. -/
theorem appellTransform_neg_inv (u : ℝ → ℝ → ℝ) (ht : t ≠ 0) (x : ℝ) :
    appellTransform u (-t⁻¹) (-x / t) = heatKernel (-t⁻¹) (-x / t) * u t x := by
  have hx : -x / t / -t⁻¹ = x := by field_simp
  rw [appellTransform_apply, inv_neg, inv_inv, neg_neg, hx]

/-- The Appell transform as a function on the plane. -/
private theorem uncurry_appellTransform (u : ℝ → ℝ → ℝ) :
    uncurry (appellTransform u) =
      fun p : ℝ × ℝ ↦ heatKernel p.1 p.2 * uncurry u (-p.1⁻¹, p.2 / p.1) :=
  funext fun p ↦ appellTransform_apply u p.1 p.2

/-- The change of variables `(t, x) ↦ (-1/t, x/t)` is smooth away from `t = 0`. -/
private theorem contDiffAt_appellMap {p : ℝ × ℝ} (hp : p.1 ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ (-q.1⁻¹, q.2 / q.1)) p :=
  (contDiffAt_fst.inv hp).neg.prodMk (contDiffAt_snd.div contDiffAt_fst hp)

/-- The Appell transform of a function of class `Cⁿ` near `(-1/t, x/t)` is of class `Cⁿ` near
`(t, x)`, for `t > 0`. -/
theorem contDiffAt_appellTransform_uncurry {n : WithTop ℕ∞} (ht : 0 < t)
    (hu : ContDiffAt ℝ n (uncurry u) (-t⁻¹, x / t)) :
    ContDiffAt ℝ n (uncurry (appellTransform u)) (t, x) := by
  rw [uncurry_appellTransform]
  exact (contDiffAt_heatKernel_uncurry ht).mul (hu.comp (t, x) (contDiffAt_appellMap ht.ne'))

/-- The Appell transform of a function of class `Cⁿ` on `S` is of class `Cⁿ` on the set of
`(t, x)` with `t > 0` and `(-1/t, x/t) ∈ S`. -/
theorem contDiffOn_appellTransform_uncurry {n : WithTop ℕ∞} {S : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ n (uncurry u) S) :
    ContDiffOn ℝ n (uncurry (appellTransform u)) {p | 0 < p.1 ∧ (-p.1⁻¹, p.2 / p.1) ∈ S} := by
  rw [uncurry_appellTransform]
  rintro p ⟨hp, hpS⟩
  exact (contDiffAt_heatKernel_uncurry hp).contDiffWithinAt.mul
    ((hu _ hpS).comp p ((contDiffAt_appellMap hp.ne').contDiffWithinAt
      (s := {q | 0 < q.1 ∧ (-q.1⁻¹, q.2 / q.1) ∈ S})) fun _ hq ↦ hq.2)

/-- A time slice of the Appell transform is of class `Cⁿ` at `x` when the slice of `u` at time
`-1/t` is of class `Cⁿ` at `x/t`. -/
theorem contDiffAt_appellTransform {n : WithTop ℕ∞} (hu : ContDiffAt ℝ n (u (-t⁻¹)) (x / t)) :
    ContDiffAt ℝ n (appellTransform u t) x := by
  rw [appellTransform_eq]
  exact (contDiff_heatKernel t).contDiffAt.mul (hu.comp x (contDiffAt_id.div_const t))

/-- The Appell transform of a function which is nonnegative at `(-1/t, x/t)` is nonnegative at
`(t, x)`, for `t ≥ 0`. -/
theorem appellTransform_nonneg (ht : 0 ≤ t) (hu : 0 ≤ u (-t⁻¹) (x / t)) :
    0 ≤ appellTransform u t x := by
  rw [appellTransform_apply, heatKernel_apply]
  positivity

/-! ### The heat operator of the Appell transform -/

/-- The first derivative in space of the heat kernel on the line. -/
private theorem hasDerivAt_heatKernel_real (t y : ℝ) :
    HasDerivAt (heatKernel t) (-(2 * t)⁻¹ * (heatKernel t y * y)) y := by
  simpa using (hasGradientAt_heatKernel (E := ℝ) t y).hasDerivAt

/-- The first derivative in space of the Appell transform near `x`, when the slice of `u` at time
`-1/t` is of class `C¹` near `x/t`. -/
private theorem deriv_appellTransform_eventuallyEq (hu : ContDiffAt ℝ 1 (u (-t⁻¹)) (x / t)) :
    deriv (appellTransform u t) =ᶠ[𝓝 x] fun y ↦
      -(2 * t)⁻¹ * (heatKernel t y * y) * u (-t⁻¹) (y / t) +
        heatKernel t y * (deriv (u (-t⁻¹)) (y / t) * (1 / t)) := by
  have hc : Continuous fun y : ℝ ↦ y / t := by fun_prop
  filter_upwards [(hc.tendsto x).eventually (hu.eventually_differentiableAt le_rfl)] with y hy
  rw [appellTransform_eq]
  exact ((hasDerivAt_heatKernel_real t y).mul
    (hy.hasDerivAt.comp y ((hasDerivAt_id' y).div_const t))).deriv

/-- The second derivative in space of the Appell transform, when the slice of `u` at time `-1/t`
is of class `C²` at `x/t`. -/
private theorem iteratedDeriv_two_appellTransform (hu : ContDiffAt ℝ 2 (u (-t⁻¹)) (x / t)) :
    iteratedDeriv 2 (appellTransform u t) x =
      (x ^ 2 / (4 * t ^ 2) - (2 * t)⁻¹) * heatKernel t x * u (-t⁻¹) (x / t) -
        x / t ^ 2 * heatKernel t x * deriv (u (-t⁻¹)) (x / t) +
        heatKernel t x / t ^ 2 * iteratedDeriv 2 (u (-t⁻¹)) (x / t) := by
  have hK := hasDerivAt_heatKernel_real t x
  have hw := (hu.differentiableAt two_ne_zero).hasDerivAt.comp x ((hasDerivAt_id' x).div_const t)
  have hd := hu.differentiableAt_deriv_two.hasDerivAt.comp x ((hasDerivAt_id' x).div_const t)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (deriv_appellTransform_eventuallyEq (hu.of_le one_le_two)).deriv_eq]
  refine ((((hK.mul (hasDerivAt_id' x)).const_mul _).mul hw).add
    (hK.mul (hd.mul_const (1 / t)))).deriv.trans ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Function.comp_apply, Pi.mul_apply]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp
    ring

/-- **The heat operator of the Appell transform.** Let `t > 0` and let `u` be of class `C²` near
`(-1/t, x/t)`. Then the Appell transform `v` of `u` is differentiable in time at `(t, x)`, and
`∂ₜv(t, x) = ∂ₓ²v(t, x) + t⁻² K_t(x) (∂ₜu - ∂ₓ²u)(-1/t, x/t)`. -/
theorem hasDerivAt_appellTransform (ht : 0 < t) (hu : ContDiffAt ℝ 2 (uncurry u) (-t⁻¹, x / t)) :
    HasDerivAt (fun s ↦ appellTransform u s x)
      (iteratedDeriv 2 (appellTransform u t) x + heatKernel t x / t ^ 2 *
        (deriv (fun s ↦ u s (x / t)) (-t⁻¹) - iteratedDeriv 2 (u (-t⁻¹)) (x / t))) t := by
  have hU : DifferentiableAt ℝ (uncurry u) (-t⁻¹, x / t) := hu.differentiableAt two_ne_zero
  have hslice : ContDiffAt ℝ 2 (u (-t⁻¹)) (x / t) := by
    simpa [Function.comp_def] using hu.comp (x / t) (contDiff_prodMk_right (-t⁻¹)).contDiffAt
  -- The derivative in time of the transform, with the derivative of `uncurry u` split into the
  -- two partial derivatives of `u`.
  have hKt := hasDerivAt_heatKernel ht x
  rw [laplacian_heatKernel, Module.finrank_self, Real.norm_eq_abs, sq_abs] at hKt
  have hinv : HasDerivAt (fun s : ℝ ↦ -s⁻¹) (t ^ 2)⁻¹ t := by
    simpa using (hasDerivAt_inv ht.ne').fun_neg
  have hdiv : HasDerivAt (fun s : ℝ ↦ x / s) (-(x / t ^ 2)) t := by
    convert (hasDerivAt_const t x).div (hasDerivAt_id' t) ht.ne' using 1
    field_simp
    ring
  have hsplit : fderiv ℝ (uncurry u) (-t⁻¹, x / t) ((t ^ 2)⁻¹, -(x / t ^ 2)) =
      (t ^ 2)⁻¹ * deriv (fun s ↦ u s (x / t)) (-t⁻¹) -
        x / t ^ 2 * deriv (u (-t⁻¹)) (x / t) := by
    have hv : (((t ^ 2)⁻¹, -(x / t ^ 2)) : ℝ × ℝ) =
        (t ^ 2)⁻¹ • ((1 : ℝ), (0 : ℝ)) + (-(x / t ^ 2)) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [(hasDerivAt_parameterCurve_uncurry hU).deriv, (hasDerivAt_timeSlice_uncurry hU).deriv,
      hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hfun : (fun s ↦ appellTransform u s x) =
      fun s ↦ heatKernel s x * uncurry u (-s⁻¹, x / s) :=
    funext fun s ↦ appellTransform_apply u s x
  rw [hfun]
  refine (hKt.mul (hU.hasFDerivAt.comp_hasDerivAt t (hinv.prodMk hdiv))).congr_deriv ?_
  rw [hsplit, iteratedDeriv_two_appellTransform hslice, Function.comp_apply, uncurry_apply_pair]
  field_simp
  ring

/-- **The Appell transform of a solution is a solution.** Let `t > 0` and let `u` be of class
`C²` near `(-1/t, x/t)`, with `∂ₜu = ∂ₓ²u` at `(-1/t, x/t)`. Then the Appell transform
`v` of `u` is differentiable in time at `(t, x)` and solves `∂ₜv = ∂ₓ²v` there. -/
theorem hasDerivAt_appellTransform_of_deriv_eq (ht : 0 < t)
    (hu : ContDiffAt ℝ 2 (uncurry u) (-t⁻¹, x / t))
    (hsol : deriv (fun s ↦ u s (x / t)) (-t⁻¹) = iteratedDeriv 2 (u (-t⁻¹)) (x / t)) :
    HasDerivAt (fun s ↦ appellTransform u s x) (iteratedDeriv 2 (appellTransform u t) x) t := by
  simpa [hsol] using hasDerivAt_appellTransform ht hu

end TauCeti
