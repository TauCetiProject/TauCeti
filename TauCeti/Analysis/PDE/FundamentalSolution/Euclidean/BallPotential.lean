/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.MulAction

/-!
# The Newtonian potential of a ball

Let `Gₙ = TauCeti.newtonianKernel n` be the Newtonian kernel of `ℝⁿ`, `n = 1` or `n ≥ 3`. This
file computes the Newtonian potential of a uniform ball,

`v(x) = ∫_{B(c, R)} Gₙ(x - y) dy`,

the potential `Gₙ ⋆ 1_{B(c, R)}` of the indicator of the ball. Inside the ball it is the quadratic

`v(x) = (n R² - (n - 2) ‖x - c‖²) / (2 n (n - 2))`

(`TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`), so `-Δv = 1` there
(`TauCeti.laplacian_setIntegral_ball_newtonianKernel_sub`), and on the sphere `‖x - c‖ = R` it
takes the constant value `R² / (n (n - 2))`. Outside the ball it is the potential of a point mass
`|B(c, R)|` at the centre, `v(x) = |B(c, R)| Gₙ(x - c)`
(`TauCeti.setIntegral_ball_newtonianKernel_sub_of_le_norm_sub`). For the unit ball of `ℝ³` this
is `v(x) = (3 - ‖x‖²) / 6` inside, with the value `1 / 3` on the unit sphere and `1 / (3 ‖x‖)`
outside; in dimension one it is `-(1 + x²) / 2` on `[-1, 1]`, the integral of `-|x - y| / 2`.

These are **Newton's theorems** on the attraction of spherical shells. For the uniform measure on
the sphere of radius `s` about the origin, parametrized by the unit sphere with the surface measure
`μ.toSphere`, the potential at a point `x` outside the sphere is that of the total mass placed at
the centre (`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_lt_norm`), and inside the sphere
it is constant, equal to its value at the centre
(`TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_norm_lt`). The ball formulas follow by
integrating over the shells in polar coordinates
(`TauCeti.setIntegral_ball_zero_eq_integral_Ioo`).

Dividing by the volume of the ball gives the averages `⨍_{B(c, R)} Gₙ(x - y) dy` of the kernel with
pole `x`, which is harmonic on `ℝⁿ ∖ {x}` and, for `n ≥ 3`, a multiple of `‖· - x‖^(2 - n)`. They
show that `Gₙ` has no harmonic extension across its pole: the mean-value property
`⨍_{B(c, R)} Gₙ(x - y) dy = Gₙ(x - c)` holds exactly for the balls that do not contain the pole
(`TauCeti.setAverage_ball_newtonianKernel_sub_eq_iff`). On a ball containing the pole off its centre
the average is strictly smaller than the value at the centre
(`TauCeti.setAverage_ball_newtonianKernel_sub_lt`), the kernel being superharmonic across the pole.
On the balls centred at the pole the average is `n / 2` times the value of the kernel on the
bounding sphere (`TauCeti.setAverage_ball_newtonianKernel_sub_self`), a strictly decreasing
function of the radius (`TauCeti.strictAntiOn_setAverage_ball_newtonianKernel_sub`), so no value
assigned at the pole satisfies the mean-value property for two different radii.

## The argument

Outside the sphere, `y ↦ Gₙ(x - y)` is harmonic on a neighbourhood of the closed ball of radius
`s`, and the mean-value property on spheres
(`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq`) evaluates its sphere integral. Inside the
sphere, write `x = ρ η` with `ρ = ‖x‖ < s` and `η` a unit vector. For unit vectors `η` and `θ` the
distances `‖ρ η - s θ‖` and `‖s η - ρ θ‖` agree, as both squares are `ρ² - 2 ρ s ⟪η, θ⟫ + s²`.
So the sphere integral of radius `s` of `y ↦ Gₙ(x - y)` is the sphere integral of radius `ρ` of
`y ↦ Gₙ(s η - y)`, which is harmonic on a neighbourhood of the closed ball of radius `ρ`; the
mean-value property gives `|S| Gₙ(s η)`, which is also the value at the centre.

For a pole `x` at distance `0 < ρ < R` from the centre `c`, the two ball formulas compare the
potential `(R² + (n - 2) (R² - ρ²) / 2) / (n (n - 2))` of the ball at `x` with the potential
`|B(c, R)| Gₙ(x - c) = Rⁿ ρ^(2 - n) / (n (n - 2))` of its mass placed at the centre. With
`u = (R / ρ)² > 1` the first is `ρ² (1 + (n / 2) (u - 1)) / (n (n - 2))` and the second is
`ρ² u^(n / 2) / (n (n - 2))`, so Bernoulli's inequality `1 + p (u - 1) < u ^ p` for `p = n / 2 > 1`
(`one_add_mul_self_lt_rpow_one_add`) shows that the first is smaller for `n ≥ 3`; for `n = 1` the
reverse inequality at `p = 1 / 2` (`rpow_one_add_lt_one_add_mul_self`) and the sign of `n (n - 2)`
give the same conclusion.

## Main declarations

* `TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_lt_norm`,
  `TauCeti.integral_toSphere_newtonianKernel_sub_smul_of_norm_lt`: Newton's theorems for a
  spherical shell, outside and inside.
* `TauCeti.toSphere_real_univ_mul_newtonianKernel`: the total surface measure of the unit sphere
  times the kernel, `σ(S) Gₙ(y) = ‖y‖^(2 - n) / (n - 2)`.
* `TauCeti.setIntegral_ball_newtonianKernel_sub_of_le_norm_sub`: outside a ball its Newtonian
  potential is that of a point mass at the centre.
* `TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le`: the Newtonian potential of a ball
  on the closed ball.
* `TauCeti.laplacian_setIntegral_ball_newtonianKernel_sub`: it solves `-Δv = 1` in the ball.
* `TauCeti.setIntegral_ball_newtonianKernel_sub_lt`,
  `TauCeti.setAverage_ball_newtonianKernel_sub_lt`: the kernel exceeds its averages over the balls
  containing its pole off their centre.
* `TauCeti.setAverage_ball_newtonianKernel_sub_eq_iff`: the mean-value property holds exactly on
  the balls not containing the pole.
* `TauCeti.setAverage_ball_newtonianKernel_sub_self`,
  `TauCeti.strictAntiOn_setAverage_ball_newtonianKernel_sub`: the averages over the balls centred
  at the pole.

## References

* I. Newton, *Philosophiæ Naturalis Principia Mathematica*, Book I, Section XII, Propositions 70
  and 71.
* E. H. Lieb, M. Loss, *Analysis*, 2nd ed., Theorem 9.7 (Newton's theorem).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.2.1.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set

variable {n : ℕ}

/-! ### Newton's theorems for a spherical shell -/

section Shell

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

/-- **Newton's theorem outside a spherical shell.** For `0 ≤ s < ‖x‖`, the Newtonian potential at
`x` of the uniform measure on the sphere of radius `s` about the origin, parametrized by the unit
sphere with the surface measure `μ.toSphere`, is that of its total mass placed at the origin:
`∫_S Gₙ(x - s θ) dθ = |S| Gₙ(x)`. -/
theorem integral_toSphere_newtonianKernel_sub_smul_of_lt_norm {x : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hs : 0 ≤ s) (hsx : s < ‖x‖) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere = μ.toSphere.real univ * newtonianKernel n x := by
  have hu : HarmonicOnNhd (fun y ↦ newtonianKernel n (y - x)) (closedBall 0 s) := fun y hy ↦
    harmonicOnNhd_newtonianKernel_sub n x y fun hyx : y = x ↦ by
      rw [hyx, mem_closedBall_zero_iff] at hy
      exact hy.not_gt hsx
  simpa [newtonianKernel_sub_comm n _ x, newtonianKernel_eq_of_norm_eq n (norm_neg x)] using
    hu.integral_toSphere_eq (μ := μ) (x₀ := 0) hs

/-- **Newton's theorem inside a spherical shell.** For `‖x‖ < s`, the Newtonian potential at `x`
of the uniform measure on the sphere of radius `s` about the origin, parametrized by the unit
sphere with the surface measure `μ.toSphere`, does not depend on `x`: it equals its value at the
centre, `∫_S Gₙ(x - s θ) dθ = ∫_S Gₙ(s θ) dθ`. -/
theorem integral_toSphere_newtonianKernel_sub_smul_of_norm_lt {x : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hxs : ‖x‖ < s) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (x - s • (θ : _))
        ∂μ.toSphere =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (s • (θ : _))
        ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
  · have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : EuclideanSpace ℝ (Fin n)) 0] using
        norm_eq_of_mem_sphere θ⟩
    simp [Measure.eq_zero_of_isEmpty]
  -- Write `x = ρ η` with `ρ = ‖x‖` and `η` a unit vector.
  obtain ⟨η, hη, hxη⟩ : ∃ η : EuclideanSpace ℝ (Fin n), ‖η‖ = 1 ∧ x = ‖x‖ • η := by
    rcases eq_or_ne x 0 with rfl | hx
    · obtain ⟨η, hη⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
      exact ⟨η, hη, by simp⟩
    · exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx], by simp [smul_smul, hx]⟩
  have hs : 0 < s := (norm_nonneg x).trans_lt hxs
  -- For unit vectors `η` and `θ`, `‖ρ η - s θ‖ = ‖s η - ρ θ‖`.
  have hswap : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (x - s • (θ : _)) = newtonianKernel n ((0 + ‖x‖ • (θ : _)) - s • η) := by
    intro θ
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere θ
    refine newtonianKernel_eq_of_norm_eq n ?_
    rw [zero_add, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
      norm_sub_sq_real]
    conv_lhs => rw [hxη]
    simp only [norm_smul, norm_norm, hη, hθ, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm η]
  have hu : HarmonicOnNhd (fun y ↦ newtonianKernel n (y - s • η)) (closedBall 0 ‖x‖) :=
    fun y hy ↦ harmonicOnNhd_newtonianKernel_sub n (s • η) y fun hyη : y = s • η ↦ by
      rw [hyη, mem_closedBall_zero_iff, norm_smul, hη, mul_one, Real.norm_of_nonneg hs.le] at hy
      exact hy.not_gt hxs
  have hconst : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      newtonianKernel n (s • (θ : _)) = newtonianKernel n (0 - s • η) := fun θ ↦
    newtonianKernel_eq_of_norm_eq n <| by
      rw [zero_sub, norm_neg, norm_smul, norm_smul, hη, norm_eq_of_mem_sphere θ]
  simp_rw [hswap, hconst, hu.integral_toSphere_eq (μ := μ) (norm_nonneg x), integral_const]

end Shell

/-- The surface measure of the unit sphere times the Newtonian kernel:
`σ(S) Gₙ(y) = ‖y‖^(2 - n) / (n - 2)`, the normalization `σ(S) = n ωₙ` cancelling the factor
`n ωₙ` of the kernel. -/
theorem toSphere_real_univ_mul_newtonianKernel (y : EuclideanSpace ℝ (Fin n)) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ * newtonianKernel n y =
      ‖y‖ ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Subsingleton.elim y 0]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hω := (volume_real_unitBall_pos n).ne'
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, newtonianKernel_def]
  rcases eq_or_ne ((n : ℝ) - 2) 0 with h2 | h2
  · simp [h2]
  field_simp

/-! ### The Newtonian potential of a ball -/

section Ball

/-- The kernel `y ↦ Gₙ(x - y)` with pole `x` is integrable on every ball. -/
private theorem integrableOn_ball_newtonianKernel_sub (x c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IntegrableOn (fun y ↦ newtonianKernel n (x - y)) (ball c R) :=
  ((locallyIntegrable_newtonianKernel n).comp_sub_left x).integrableOn_isCompact
    (isCompact_closedBall c R) |>.mono_set ball_subset_closedBall

/-- The Newtonian potential of a ball centred at the origin, in polar coordinates: the integral
over the radii `s ∈ (r, R)` of the potentials of the spheres of radius `s`. -/
private theorem setIntegral_ball_sdiff_closedBall_newtonianKernel_sub
    [Nontrivial (EuclideanSpace ℝ (Fin n))] (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (R : ℝ) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 r, newtonianKernel n (x - y) =
      ∫ s in Ioo r R, s ^ (n - 1) * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (x - s • (θ : _)) ∂volume.toSphere := by
  simpa [finrank_euclideanSpace_fin] using setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo
    (μ := volume) hr ((integrableOn_ball_newtonianKernel_sub x 0 R).mono_set sdiff_subset)

/-- **The Newtonian potential of a ball, outside the ball.** At a point `x` with
`R ≤ ‖x - c‖`, the Newtonian potential of the ball `B(c, R)` is that of its total mass placed at
the centre: `∫_{B(c, R)} Gₙ(x - y) dy = |B(c, R)| Gₙ(x - c)`. -/
theorem setIntegral_ball_newtonianKernel_sub_of_le_norm_sub {x c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : R ≤ ‖x - c‖) :
    ∫ y in ball c R, newtonianKernel n (x - y) =
      volume.real (ball c R) * newtonianKernel n (x - c) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
  · simp [fun y : EuclideanSpace ℝ (Fin n) ↦ Subsingleton.elim (x - y) 0]
  rw [setIntegral_ball_eq_setIntegral_ball_zero_add, Measure.addHaar_real_ball_center]
  simp_rw [sub_add_eq_sub_sub_swap]
  rw [setIntegral_ball_zero_eq_integral_Ioo (integrableOn_ball_newtonianKernel_sub (x - c) 0 R),
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [integral_toSphere_newtonianKernel_sub_smul_of_lt_norm hs.1.le (hs.2.trans_le hR)],
    integral_smul_const, smul_eq_mul, ← mul_assoc, integral_Ioo_pow_mul_toSphere_real_univ]

/-- The Newtonian kernel at `x` times the volume `‖x‖ⁿ |B(0, 1)|` of the ball through `x` is
`‖x‖² / (n (n - 2))`: the potential at `x` of the ball `B(0, ‖x‖)`, whose mass is placed at the
centre. -/
theorem pow_norm_mul_measureReal_ball_mul_newtonianKernel (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * newtonianKernel n x =
      ‖x‖ ^ 2 / (n * (n - 2)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 2 with rfl | hn2
  · norm_num
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hn2' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn2)
  have hω := (volume_real_unitBall_pos n).ne'
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_pow hn0, zero_pow two_ne_zero, zero_mul, zero_mul, zero_div]
  rw [newtonianKernel_def]
  calc ‖x‖ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ((n * (n - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
          ‖x‖ ^ (2 - (n : ℝ)))
      = (‖x‖ ^ n * ‖x‖ ^ (2 - (n : ℝ))) / (n * (n - 2)) := by field_simp
    _ = ‖x‖ ^ 2 / (n * (n - 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]
      norm_num

/-- The surface measure of the unit sphere times the Newtonian kernel at radius `s > 0`, weighted
by the radial Jacobian `s ^ (n - 1)`, is `s / (n - 2)`: the integrand of the potential of a ball
at its centre. -/
private theorem pow_mul_integral_toSphere_newtonianKernel_smul (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) :
    s ^ (n - 1) * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        newtonianKernel n (s • (θ : _)) ∂volume.toSphere = s / ((n : ℝ) - 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hsθ : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖s • (θ : EuclideanSpace ℝ (Fin n))‖ = s := fun θ ↦
    norm_smul_of_mem_sphere hs.le θ
  have hω := (volume_real_unitBall_pos n).ne'
  have hθ : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, newtonianKernel n (s • (θ : _)) =
      s ^ 2 / (n * (n - 2)) / (s ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    fun θ ↦ by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hs.ne') hω), mul_comm]
      simpa [hsθ θ] using pow_norm_mul_measureReal_ball_mul_newtonianKernel
        (s • (θ : EuclideanSpace ℝ (Fin n)))
  have hpow : s ^ n = s ^ (n - 1) * s := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]
  simp_rw [hθ, integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, hpow]
  rcases eq_or_ne ((n : ℝ) - 2) 0 with h2 | h2
  · simp [h2]
  field_simp

/-- **The Newtonian potential of a ball, inside the ball.** For `n ≠ 2` and a point `x` of the
closed ball `‖x - c‖ ≤ R`, the Newtonian potential of the ball `B(c, R)` is

`∫_{B(c, R)} Gₙ(x - y) dy = R² / (n (n - 2)) + (R² - ‖x - c‖²) / (2 n)`.

The first term is the constant value of the potential on the sphere `‖x - c‖ = R`, the second is
the torsion function of the ball, which solves `-Δu = 1` with zero boundary values. For the unit
ball of `ℝ³` the potential is `(3 - ‖x‖²) / 6`; in dimension one it is `-(1 + x²) / 2`. -/
theorem setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (hn : n ≠ 2)
    {x c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx : ‖x - c‖ ≤ R) :
    ∫ y in ball c R, newtonianKernel n (x - y) =
      R ^ 2 / (n * (n - 2)) + (R ^ 2 - ‖x - c‖ ^ 2) / (2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have : NeZero n := ⟨hn0⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
  rw [setIntegral_ball_eq_setIntegral_ball_zero_add]
  simp_rw [sub_add_eq_sub_sub_swap]
  set z := x - c
  -- The potential of the inner ball `B(0, ‖z‖)`, on whose sphere `z` lies, is that of a point mass.
  have hinner : ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) ‖z‖, newtonianKernel n (z - y) =
      ‖z‖ ^ 2 / (n * (n - 2)) := by
    rw [setIntegral_ball_newtonianKernel_sub_of_le_norm_sub (by rw [sub_zero]), sub_zero,
      Measure.addHaar_real_ball _ _ (norm_nonneg z), finrank_euclideanSpace_fin,
      pow_norm_mul_measureReal_ball_mul_newtonianKernel]
  rcases hx.eq_or_lt with hzR | hzR
  · rw [← hzR, hinner, sub_self, zero_div, add_zero]
  -- Split the ball into the closed inner ball and the shell `‖z‖ < ‖y‖ < R`.
  rw [← union_sdiff_cancel (closedBall_subset_ball hzR),
    setIntegral_union disjoint_sdiff_right (measurableSet_ball.diff measurableSet_closedBall)
      (integrableOn_ball_newtonianKernel_sub z 0 R |>.mono_set (closedBall_subset_ball hzR))
      (integrableOn_ball_newtonianKernel_sub z 0 R |>.mono_set sdiff_subset),
    setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball volume 0 ‖z‖), hinner,
    setIntegral_ball_sdiff_closedBall_newtonianKernel_sub z (norm_nonneg z) R,
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [integral_toSphere_newtonianKernel_sub_smul_of_norm_lt hs.1,
        pow_mul_integral_toSphere_newtonianKernel_smul hn0 ((norm_nonneg z).trans_lt hs.1)],
    integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hzR.le,
    integral_id]
  field_simp
  ring

/-- **The Newtonian potential of a ball solves Poisson's equation in the ball.** For `n = 1` or
`n ≥ 3`, the Newtonian potential `v(x) = ∫_{B(c, R)} Gₙ(x - y) dy` of the ball `B(c, R)` satisfies
`-Δv = 1` at every point of the ball. -/
theorem laplacian_setIntegral_ball_newtonianKernel_sub (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx : x ∈ ball c R) :
    Δ (fun x ↦ ∫ y in ball c R, newtonianKernel n (x - y)) x = -1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  -- In the ball the potential is the quadratic `a + b ‖y - c‖²` with `b = -1 / (2 n)`.
  set a : ℝ := R ^ 2 / (n * (n - 2)) + R ^ 2 / (2 * n) with ha
  set b : ℝ := -(2 * (n : ℝ))⁻¹ with hb
  have hq : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hΔq : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2) x = 2 * n := by
    rw [laplacian_norm_sub_sq, finrank_euclideanSpace_fin]
  have heq : (fun x ↦ ∫ y in ball c R, newtonianKernel n (x - y)) =ᶠ[nhds x]
      fun y ↦ a + b * ‖y - c‖ ^ 2 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ by
      dsimp only
      rw [setIntegral_ball_newtonianKernel_sub_of_norm_sub_le hn (mem_ball_iff_norm.1 hy).le, ha,
        hb]
      ring
  have hsmul : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ b * ‖y - c‖ ^ 2) x =
      b * Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2) x :=
    laplacian_smul b hq.contDiffAt
  have hadd : Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ a + b * ‖y - c‖ ^ 2) x =
      Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) x +
        Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ b * ‖y - c‖ ^ 2) x :=
    contDiffAt_const.laplacian_add (contDiffAt_const.mul hq.contDiffAt)
  rw [(laplacian_congr_nhds heq).eq_of_nhds, hadd, laplacian_const, Pi.zero_apply, zero_add,
    hsmul, hΔq, hb]
  field_simp

end Ball

/-! ### Ball averages and the mean-value property -/

section Average

/-- For `n = 1` or `n ≥ 3` and `0 < ρ < R`, the Newtonian potential of the ball `B(c, R)` at a
point at distance `ρ` from the centre is less than the potential `Rⁿ ρ² / (n (n - 2) ρⁿ)` of the
same mass placed at the centre. -/
private theorem add_div_lt_pow_mul_div_div_pow (hn : n ≠ 2) (hn0 : n ≠ 0) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) :
    R ^ 2 / (n * (n - 2)) + (R ^ 2 - ρ ^ 2) / (2 * n) <
      R ^ n * (ρ ^ 2 / (n * (n - 2)) / ρ ^ n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
  set u := (R / ρ) ^ 2 with hu_def
  have hu : 1 < u := one_lt_pow₀ ((one_lt_div hρ).2 hρR) two_ne_zero
  have hRu : R ^ 2 = u * ρ ^ 2 := by
    rw [hu_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
  have hpow : R ^ n / ρ ^ n = u ^ ((n : ℝ) / 2) := by
    rw [← div_pow, hu_def, ← Real.rpow_natCast (R / ρ) 2,
      ← Real.rpow_mul (div_pos (hρ.trans hρR) hρ).le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  -- Both sides are `ρ² / (n (n - 2))` times `1 + (n / 2) (u - 1)` and `u ^ (n / 2)`.
  have hL : R ^ 2 / (n * (n - 2)) + (R ^ 2 - ρ ^ 2) / (2 * n) =
      ρ ^ 2 * (1 + n / 2 * (u - 1)) / (n * (n - 2)) := by
    rw [hRu]
    field_simp
    ring
  have hR : R ^ n * (ρ ^ 2 / (n * (n - 2)) / ρ ^ n) =
      ρ ^ 2 * u ^ ((n : ℝ) / 2) / (n * (n - 2)) := by
    rw [← hpow]
    field_simp
  rw [hL, hR, ← sub_neg, ← sub_div, ← mul_sub]
  have hs : (-1 : ℝ) ≤ u - 1 := by linarith
  have hs0 : u - 1 ≠ 0 := sub_ne_zero.2 hu.ne'
  rcases (by omega : n = 1 ∨ 3 ≤ n) with rfl | h3
  · -- In dimension one `n (n - 2) < 0`, and Bernoulli's inequality reverses at `p = 1 / 2`.
    have h := rpow_one_add_lt_one_add_mul_self hs hs0 (p := 1 / 2) (by norm_num) (by norm_num)
    rw [add_sub_cancel] at h
    refine div_neg_of_pos_of_neg (mul_pos (pow_pos hρ 2) ?_) (by norm_num)
    push_cast at h ⊢
    linarith
  · -- For `n ≥ 3`, `n (n - 2) > 0`, and Bernoulli's inequality holds at `p = n / 2 > 1`.
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have h := one_add_mul_self_lt_rpow_one_add hs hs0 (p := (n : ℝ) / 2) (by linarith)
    rw [add_sub_cancel] at h
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hρ 2) (by linarith))
      (by nlinarith)

/-- **The Newtonian kernel exceeds its potential over a ball containing the pole.** For `n = 1` or
`n ≥ 3` and a ball `B(c, R)` containing the pole `x` of `y ↦ Gₙ(x - y)` but not centred there, the
Newtonian potential of the ball at `x` is less than the potential of the same mass placed at the
centre: `∫_{B(c, R)} Gₙ(x - y) dy < |B(c, R)| Gₙ(x - c)`. -/
theorem setIntegral_ball_newtonianKernel_sub_lt (hn : n ≠ 2) {x c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hxc : x ≠ c) (hR : ‖x - c‖ < R) :
    ∫ y in ball c R, newtonianKernel n (x - y) <
      volume.real (ball c R) * newtonianKernel n (x - c) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
  · exact absurd (Subsingleton.elim x c) hxc
  have hρ : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hxc (Subsingleton.elim _ _)
  have hG : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * newtonianKernel n (x - c) =
      ‖x - c‖ ^ 2 / (n * (n - 2)) / ‖x - c‖ ^ n := by
    rw [eq_div_iff (pow_ne_zero n hρ.ne'), ← pow_norm_mul_measureReal_ball_mul_newtonianKernel]
    ring
  rw [setIntegral_ball_newtonianKernel_sub_of_norm_sub_le hn hR.le,
    Measure.addHaar_real_ball _ _ (hρ.trans hR).le, finrank_euclideanSpace_fin, mul_assoc, hG]
  exact add_div_lt_pow_mul_div_div_pow hn hn0 hρ hR

/-- **The mean-value property fails on the balls containing the pole off their centre.** For
`n = 1` or `n ≥ 3`, the Newtonian kernel `y ↦ Gₙ(x - y)`, harmonic away from its pole `x`, is
strictly larger at the centre `c ≠ x` of a ball `B(c, R)` containing the pole than its average over
the ball: `⨍_{B(c, R)} Gₙ(x - y) dy < Gₙ(x - c)`. -/
theorem setAverage_ball_newtonianKernel_sub_lt (hn : n ≠ 2) {x c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hxc : x ≠ c) (hR : ‖x - c‖ < R) :
    ⨍ y in ball c R, newtonianKernel n (x - y) < newtonianKernel n (x - c) := by
  have hpos : 0 < volume.real (ball c R) :=
    Metric.measureReal_ball_pos volume c ((norm_nonneg _).trans_lt hR)
  rw [setAverage_eq, smul_eq_mul, inv_mul_lt_iff₀ hpos]
  exact setIntegral_ball_newtonianKernel_sub_lt hn hxc hR

/-- **The average of the Newtonian kernel over a ball centred at its pole** is `n / 2` times the
value of the kernel on the bounding sphere: `⨍_{B(x, ‖x - z‖)} Gₙ(x - y) dy = (n / 2) Gₙ(x - z)`.
For `n ≥ 3` the average is finite although the kernel tends to `+∞` at the pole. -/
theorem setAverage_ball_newtonianKernel_sub_self (x z : EuclideanSpace ℝ (Fin n)) :
    ⨍ y in ball x ‖x - z‖, newtonianKernel n (x - y) = n / 2 * newtonianKernel n (x - z) := by
  rcases eq_or_ne n 2 with rfl | hn
  · simp
  rcases eq_or_ne x z with rfl | hxz
  · simp
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
  · exact absurd (Subsingleton.elim x z) hxz
  have hρ : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hxz (Subsingleton.elim _ _)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
  have hω := (volume_real_unitBall_pos n).ne'
  have hG : newtonianKernel n (x - z) = ‖x - z‖ ^ 2 / (n * (n - 2)) /
      (‖x - z‖ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero n hρ.ne') hω), mul_comm,
      ← pow_norm_mul_measureReal_ball_mul_newtonianKernel]
  have hxx : ‖x - x‖ ≤ ‖x - z‖ := by rw [sub_self, norm_zero]; positivity
  rw [setAverage_eq, smul_eq_mul, setIntegral_ball_newtonianKernel_sub_of_norm_sub_le hn hxx,
    Measure.addHaar_real_ball _ _ hρ.le, finrank_euclideanSpace_fin, hG, sub_self, norm_zero]
  field_simp
  ring

/-- `setAverage_ball_newtonianKernel_sub_self` with the radius written as the norm of a vector. -/
private theorem setAverage_ball_norm_newtonianKernel_sub (x v : EuclideanSpace ℝ (Fin n)) :
    ⨍ y in ball x ‖v‖, newtonianKernel n (x - y) = n / 2 * newtonianKernel n v := by
  simpa only [sub_sub_cancel] using setAverage_ball_newtonianKernel_sub_self x (x - v)

/-- **No value at the pole gives the mean-value property.** For `n = 1` or `n ≥ 3`, the average of
the Newtonian kernel `y ↦ Gₙ(x - y)` over the ball `B(x, R)` centred at its pole is a strictly
decreasing function of the radius `R > 0`. So whatever value is assigned at the pole, it is the
average over `B(x, R)` for at most one radius. -/
theorem strictAntiOn_setAverage_ball_newtonianKernel_sub (hn : n ≠ 2) (hn0 : n ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    StrictAntiOn (fun R ↦ ⨍ y in ball x R, newtonianKernel n (x - y)) (Ioi 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  intro R₁ hR₁ R₂ hR₂ hR
  -- Write the radii as norms of vectors `vᵢ`.
  obtain ⟨v₁, hv₁⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (le_of_lt hR₁)
  obtain ⟨v₂, hv₂⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (le_of_lt hR₂)
  dsimp only
  rw [← hv₁, ← hv₂, setAverage_ball_norm_newtonianKernel_sub,
    setAverage_ball_norm_newtonianKernel_sub]
  have hn' : (0 : ℝ) < n / 2 := by positivity
  exact mul_lt_mul_of_pos_left (newtonianKernel_lt_newtonianKernel_of_norm_lt n hn
    (norm_pos_iff.1 (hv₁ ▸ hR₁)) (by rw [hv₁, hv₂]; exact hR)) hn'

/-- **The mean-value property of the Newtonian kernel holds exactly off the pole.** For `n = 1` or
`n ≥ 3` and `R > 0`, the average of `y ↦ Gₙ(x - y)` over the ball `B(c, R)` equals its value
`Gₙ(x - c)` at the centre if and only if the ball does not contain the pole `x`. At the pole the
value `Gₙ(0) = 0` (the continuous value for `n = 1`, a junk value for `n ≥ 3`) is not the average
either. -/
theorem setAverage_ball_newtonianKernel_sub_eq_iff (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) :
    ⨍ y in ball c R, newtonianKernel n (x - y) = newtonianKernel n (x - c) ↔ R ≤ ‖x - c‖ := by
  have hpos : 0 < volume.real (ball c R) := Metric.measureReal_ball_pos volume c hR
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    rcases eq_or_ne x c with rfl | hxc
    · -- At the pole the average is `n / 2` times the value of the kernel on a sphere of radius
      -- `R`, which is not the value `0` at the pole.
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) hR.le
      rw [← hv, setAverage_ball_norm_newtonianKernel_sub, sub_self, newtonianKernel_zero,
        mul_eq_zero, div_eq_zero_iff] at h
      rcases h with (h | h) | h
      · exact hn0 (by exact_mod_cast h)
      · norm_num at h
      · exact newtonianKernel_ne_zero n hn (norm_pos_iff.1 (hv ▸ hR)) h
    · exact (setAverage_ball_newtonianKernel_sub_lt hn hxc hlt).ne h
  · rw [setAverage_eq, setIntegral_ball_newtonianKernel_sub_of_le_norm_sub h, smul_eq_mul,
      inv_mul_cancel_left₀ hpos.ne']

end Average

end TauCeti
