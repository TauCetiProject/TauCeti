/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Representation.Rescaled
public import TauCeti.Analysis.PDE.TorsionFunction.Ball
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.TorsionFunction.WeakSolution

/-!
# Green's representation formula on the unit ball

Let `B` be the unit ball of `ℝⁿ`, `n = 1` or `n ≥ 3`, and let `G = TauCeti.ballGreenKernel n` be
its Dirichlet Green kernel, `G(x, y) = Φ(y - x) - φ(x, y)`, with `Φ` the Newtonian kernel and `φ`
the reflected corrector `TauCeti.ballGreenCorrector`. This file proves that the Green kernel
inverts the Dirichlet Laplacian on `B`: the weak solution `u ∈ H¹₀(B)` of `-Δu = f` in `B`,
`u = 0` on `∂B`, is

`u(x) = ∫_B G(x, y) f(y) dy`

for almost every `x ∈ B`, for every `f ∈ L²(B)`
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul`).

The harmonic correction, the decomposition of the Green potential and the representation
formulas are the case `c = 0`, `R = 1` of their counterparts for a ball `B(c, R)` in
`TauCeti.Analysis.PDE.GreenFunction.Representation.Rescaled`, read through
`TauCeti.rescaledBallGreenKernel_zero_one` and `TauCeti.rescaledBallGreenCorrector_zero_one`.

## Smooth data

For `f` continuous with `tsupport f ⊆ B`, the corrector term `h(x) = ∫ φ(x, y) f(y) dy` is
harmonic in `B` (`TauCeti.harmonicOnNhd_integral_ballGreenCorrector_mul`) and continuous on the
closed ball, and on the unit sphere it equals the Newtonian potential
`Φ ⋆ f`, because `φ(x, ·) = Φ(· - x)` for `‖x‖ = 1`. So `h` is the harmonic function with
boundary values `Φ ⋆ f`, and on the closed ball

`∫ G(x, y) f(y) dy = (Φ ⋆ f)(x) - h(x)`

(`TauCeti.integral_ballGreenKernel_mul_eq_sub`): the Green potential is the Newtonian potential
corrected by the harmonic extension of its own trace on the sphere. Harmonicity of `h` comes from
differentiating under the integral sign over the compact set `tsupport f`: the corrector is
jointly smooth off `‖x‖ ‖y‖ = 1` and harmonic in `x` for every `y` in the ball
(`TauCeti.harmonicOnNhd_integral_mul_of_contDiffOn`). For `f` of class `C²` the Newtonian
potential solves `-Δ(Φ ⋆ f) = f` and the comparison of classical and weak solutions
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_newtonianKernel_convolution_sub`) identifies the
Green potential with the weak solution
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_integral_ballGreenKernel_mul`). The same
decomposition shows that the Green potential is itself the classical solution: of class `C^k` in
the ball for data of class `C^k`, continuous on the closed ball, zero on the sphere, and
`-Δ ∫ G(·, y) f(y) dy = f` in the ball (`TauCeti.laplacian_integral_ballGreenKernel_mul`).

## Data in `L²(B)`

For general `f ∈ L²(B)` the argument is by duality
(`TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_mul_of_forall_contDiff`). The Green
kernel is symmetric, and off the diagonal of the ball `|G(x, y)| ≤ |Φ(y - x)| + |Φ(z)|` with
`‖z‖ = 2` (`TauCeti.abs_ballGreenKernel_le`). As `Φ` is locally integrable, the Green operator
acts on `L¹(B)` (`TauCeti.integrable_ballGreenKernel_mul`), and the representation for smooth data
extends to `L²(B)`.

As a check, the torsion function of the ball: the weak solution of `-Δu = 1` in `B` is
`(1 - ‖x‖²) / (2n)` (`TauCeti.PDE.ballTorsionFunction`), so `∫_B G(x, y) dy = (1 - ‖x‖²) / (2n)`
for almost every `x ∈ B` (`TauCeti.ae_setIntegral_ballGreenKernel_eq`); for `n = 3` this is
`(1 - ‖x‖²) / 6`. The Newtonian potential of the ball is `1 / (n (n - 2)) + (1 - ‖x‖²) / (2n)` on
the closed ball (`TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`), constant on the
sphere, so the harmonic correction of the torsion function is the constant `1 / (n (n - 2))`
(`TauCeti.ae_setIntegral_ballGreenKernel_eq_setIntegral_newtonianKernel_sub`); in `ℝ³` the
potential is `(3 - ‖x‖²) / 6` and the correction is `1 / 3`.

## Main declarations

* `TauCeti.harmonicOnNhd_integral_ballGreenCorrector_mul`,
  `TauCeti.continuousOn_integral_ballGreenCorrector_mul`,
  `TauCeti.integral_ballGreenCorrector_mul_eq_convolution`: the harmonic correction and its
  boundary values.
* `TauCeti.integral_ballGreenKernel_mul_eq_sub`: the Green potential is the corrected Newtonian
  potential.
* `TauCeti.contDiffOn_integral_ballGreenKernel_mul`,
  `TauCeti.continuousOn_integral_ballGreenKernel_mul`,
  `TauCeti.integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one`,
  `TauCeti.laplacian_integral_ballGreenKernel_mul`: the Green potential of data of class `C²`
  supported in the ball is the classical solution of the Dirichlet problem.
* `TauCeti.integrable_ballGreenKernel_mul`: the Green operator on `L¹(B)`; it is bounded there by
  `MeasureTheory.LocallyIntegrable.exists_eLpNorm_setIntegral_mul_le_of_abs_le`.
* `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_integral_ballGreenKernel_mul`: the
  representation for data of class `C²` supported in the ball.
* `TauCeti.PDE.IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul`: the
  representation for data in `L²(B)`.
* `TauCeti.ae_setIntegral_ballGreenKernel_eq`: the torsion function of the ball.
* `TauCeti.ae_setIntegral_ballGreenKernel_eq_setIntegral_newtonianKernel_sub`: it is the Newtonian
  potential of the ball minus the constant value of that potential on the sphere.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.4 (Green's function, and
  Theorem 12 on the representation formula).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Sections 2.4 and 2.5.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian _root_.MeasureTheory Metric Set Filter Topology
open scoped Convolution ENNReal

/-! ### The Green operator on `L¹` of the ball -/

section Integrals

variable {n : ℕ}

/-- **The Green operator on `L¹` of the unit ball.** For `g` integrable on the unit ball, the
function `(x, y) ↦ G(x, y) g(y)` is integrable on the square of the ball. -/
theorem integrable_ballGreenKernel_mul {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : IntegrableOn g (ball 0 1)) :
    Integrable (Function.uncurry fun x y => ballGreenKernel (n + 1) x y * g y)
      ((volume.restrict (ball 0 1)).prod (volume.restrict (ball 0 1))) := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    integrable_rescaledBallGreenKernel_mul (c := 0) (R := 1) hg

end Integrals

/-! ### The harmonic correction for data supported in the ball -/

section Smooth

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **The harmonic correction is continuous up to the boundary.** For `f` continuous with
`tsupport f` inside the unit ball, `x ↦ ∫ φ(x, y) f(y) dy` is continuous on the closed ball. -/
theorem continuousOn_integral_ballGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun x => ∫ y, ballGreenCorrector n x y * f y) (closedBall 0 1) := by
  simpa only [rescaledBallGreenCorrector_zero_one] using
    continuousOn_integral_rescaledBallGreenCorrector_mul (c := 0) one_pos hf hsupp

/-- **The harmonic correction is harmonic.** For `f` continuous with `tsupport f` inside the unit
ball, `x ↦ ∫ φ(x, y) f(y) dy` is harmonic in the open unit ball. -/
theorem harmonicOnNhd_integral_ballGreenCorrector_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    HarmonicOnNhd (fun x => ∫ y, ballGreenCorrector n x y * f y) (ball 0 1) := by
  simpa only [rescaledBallGreenCorrector_zero_one] using
    harmonicOnNhd_integral_rescaledBallGreenCorrector_mul (c := 0) hf hsupp

/-- **Boundary values of the harmonic correction.** On the unit sphere the corrector is the
Newtonian kernel, so the harmonic correction equals the Newtonian potential `Φ ⋆ f` there. -/
theorem integral_ballGreenCorrector_mul_eq_convolution {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) :
    ∫ y, ballGreenCorrector n x y * f y = (newtonianKernel n ⋆ f) x := by
  simpa only [rescaledBallGreenCorrector_zero_one] using
    integral_rescaledBallGreenCorrector_mul_eq_convolution (c := 0) (f := f) one_pos
      (by rwa [sub_zero])

/-- **The Green potential is the corrected Newtonian potential.** For `f` continuous with
`tsupport f` inside the unit ball and `x` in the closed ball,
`∫ G(x, y) f(y) dy = (Φ ⋆ f)(x) - ∫ φ(x, y) f(y) dy`. The subtracted term is harmonic in the
ball, continuous on its closure and equal to `Φ ⋆ f` on the sphere. -/
theorem integral_ballGreenKernel_mul_eq_sub (hf : Continuous f) (hsupp : tsupport f ⊆ ball 0 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    ∫ y, ballGreenKernel n x y * f y =
      (newtonianKernel n ⋆ f) x - ∫ y, ballGreenCorrector n x y * f y := by
  simpa only [rescaledBallGreenKernel_zero_one, rescaledBallGreenCorrector_zero_one] using
    integral_rescaledBallGreenKernel_mul_eq_sub (c := 0) one_pos hf hsupp (by rwa [sub_zero])

/-- **The Green potential is smooth in the ball.** For `f` of class `C^k` with `tsupport f` inside
the unit ball, `x ↦ ∫ G(x, y) f(y) dy` is of class `C^k` in the ball: it is the Newtonian
potential `Φ ⋆ f`, of class `C^k`, minus a harmonic, hence analytic, correction. -/
theorem contDiffOn_integral_ballGreenKernel_mul {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    ContDiffOn ℝ k (fun x => ∫ y, ballGreenKernel n x y * f y) (ball 0 1) := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    contDiffOn_integral_rescaledBallGreenKernel_mul (c := 0) hf hsupp

/-- **The Green potential is continuous up to the boundary.** For `f` continuous with
`tsupport f` inside the unit ball, `x ↦ ∫ G(x, y) f(y) dy` is continuous on the closed ball. It
vanishes on the unit sphere, by `TauCeti.integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one`. -/
theorem continuousOn_integral_ballGreenKernel_mul (hf : Continuous f)
    (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun x => ∫ y, ballGreenKernel n x y * f y) (closedBall 0 1) := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    continuousOn_integral_rescaledBallGreenKernel_mul (c := 0) one_pos hf hsupp

/-- **The Green potential vanishes on the boundary.** For every `f`, the Green potential
`x ↦ ∫ G(x, y) f(y) dy` is zero on the unit sphere, since `G(x, ·) = 0` there. -/
theorem integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) : ∫ y, ballGreenKernel n x y * f y = 0 := by
  simp [ballGreenKernel_eq_zero_of_norm_eq_one_left hx]

/-- **The Green potential solves Poisson's equation.** For `n = 1` or `n ≥ 3` and `f` of class
`C²` with `tsupport f` inside the unit ball of `ℝⁿ`, the Green potential
`v(x) = ∫ G(x, y) f(y) dy` satisfies `-Δv = f` in the ball. With
`TauCeti.contDiffOn_integral_ballGreenKernel_mul`,
`TauCeti.continuousOn_integral_ballGreenKernel_mul` and
`TauCeti.integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one`, `v` is the classical solution of the
Dirichlet problem `-Δv = f` in the ball, `v = 0` on the sphere. -/
theorem laplacian_integral_ballGreenKernel_mul (hn : n ≠ 2) (hn0 : n ≠ 0) (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ ball 0 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    Δ (fun x => ∫ y, ballGreenKernel n x y * f y) x = -f x := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    laplacian_integral_rescaledBallGreenKernel_mul (c := 0) hn hn0 hf hsupp hx

end Smooth

/-! ### Weak solutions of the Dirichlet problem -/

namespace PDE

open TopologicalSpace

section Weak

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Green's representation formula for smooth data.** Let `n ≠ 1`, so that the dimension
`n + 1` is `1` or at least `3`, and let `f` be of class `C²` with `tsupport f` inside the unit
ball `B`. The weak solution `u ∈ H¹₀(B)` of `-Δu = f` in `B`, `u = 0` on `∂B`, is the Green
potential of `f`: `u(x) = ∫ G(x, y) f(y) dy` for almost every `x ∈ B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_integral_ballGreenKernel_mul (hn : n ≠ 1)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ ball 0 1)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hg : g =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 g u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x => ∫ y, ballGreenKernel (n + 1) x y * f y := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    hu.value_ae_eq_integral_rescaledBallGreenKernel_mul hn hf hsupp hΩ hg

/-- **Green's representation formula.** Let `n ≠ 1`, so that the dimension `n + 1` is `1` or at
least `3`, and let `B` be the unit ball. For every `f ∈ L²(B)`, the weak solution `u ∈ H¹₀(B)`
of `-Δu = f` in `B`, `u = 0` on `∂B`, is the Green potential of `f`:

`u(x) = ∫_B G(x, y) f(y) dy` for almost every `x ∈ B`. -/
theorem IsWeakSolutionDirichlet.value_ae_eq_setIntegral_ballGreenKernel_mul (hn : n ≠ 1)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume Omega 2} (hu : IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u) :
    W1p.value (u : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun x => ∫ y in ball 0 1, ballGreenKernel (n + 1) x y * f y := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    hu.value_ae_eq_setIntegral_rescaledBallGreenKernel_mul hn hΩ

end Weak

end PDE

/-- **The torsion function of the ball.** Let `n ≠ 1`, so that the dimension `n + 1` is `1` or at
least `3`. The Green potential of the constant `1` on the unit ball `B` of `ℝⁿ⁺¹` is
`∫_B G(x, y) dy = (1 - ‖x‖²) / (2(n + 1))` (`TauCeti.PDE.ballTorsionFunction`) for almost every
`x ∈ B`: it is the solution of `-Δu = 1` in `B`, `u = 0` on the sphere. In `ℝ³` (`n = 2`) this is
`(1 - ‖x‖²) / 6`. -/
theorem ae_setIntegral_ballGreenKernel_eq (hn : n ≠ 1) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      ∫ y in ball 0 1, ballGreenKernel (n + 1) x y = PDE.ballTorsionFunction (Fin (n + 1)) x := by
  let Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 1, isOpen_ball⟩
  have hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1 := rfl
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h1 : MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (1 : ℝ)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := memLp_const 1
  obtain ⟨u, hu, -⟩ := PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    (z := 0) (R := 1) hΩ.le (h1.toLp _)
  have hwu :=
    (PDE.isWeakSolutionDirichlet_iff_value_ae_eq_ballTorsionFunction hΩ h1.coeFn_toLp u).1 hu
  filter_upwards [hwu.symm.trans (hu.value_ae_eq_setIntegral_ballGreenKernel_mul hn hΩ)]
    with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp] with y hy
  rw [hy, mul_one]

/-- **The harmonic correction of the torsion function is a constant.** Let `n ≠ 1`, so that the
dimension `N = n + 1` is `1` or at least `3`. The Newtonian potential `v(x) = ∫_B Gₙ(x - y) dy` of
the unit ball `B` of `ℝᴺ` takes the constant value `1 / (N (N - 2))` on the unit sphere
(`TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`), so the harmonic function with
the boundary values of `v` is this constant, and the Green potential of the constant `1`, the
solution of `-Δu = 1` in `B`, `u = 0` on the sphere, is `v` corrected by it:
`∫_B G(x, y) dy = v(x) - 1 / (N (N - 2))` for almost every `x ∈ B`. In `ℝ³` (`n = 2`) this reads
`(1 - ‖x‖²) / 6 = (3 - ‖x‖²) / 6 - 1 / 3`. -/
theorem ae_setIntegral_ballGreenKernel_eq_setIntegral_newtonianKernel_sub (hn : n ≠ 1) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      ∫ y in ball 0 1, ballGreenKernel (n + 1) x y =
        (∫ y in ball 0 1, newtonianKernel (n + 1) (x - y)) -
          (((n : ℝ) + 1) * ((n : ℝ) + 1 - 2))⁻¹ := by
  have hn' : (n : ℝ) + 1 - 2 ≠ 0 := by
    have : (n : ℝ) ≠ 1 := by exact_mod_cast hn
    contrapose this
    linarith
  filter_upwards [ae_setIntegral_ballGreenKernel_eq hn, ae_restrict_mem measurableSet_ball]
    with x hx hxB
  rw [hx, PDE.ballTorsionFunction_apply, Fintype.card_fin,
    setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (by omega)
    (by simpa using (mem_ball_zero_iff.1 hxB).le), sub_zero]
  push_cast
  field_simp
  ring

end TauCeti
