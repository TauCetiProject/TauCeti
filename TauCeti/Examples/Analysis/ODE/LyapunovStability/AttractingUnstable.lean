/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.ODE.Logistic

/-!
# An attracting equilibrium that is not stable

Convergence of nearby solutions does not imply Lyapunov stability. Teschl's example is the field
on `ℂ` that reads, in polar coordinates `z = r e^{iθ}`, `r′ = r (1 - r ^ 2)` and
`θ′ = 1 - cos θ = 2 sin² (θ / 2)`. In Cartesian form it is
`TauCeti.LyapunovStabilityExample.circleField`,
`f z = (1 - ‖z‖ ^ 2) • z + (1 - re z / ‖z‖) • (I * z)`, which is smooth away from the origin
(`TauCeti.LyapunovStabilityExample.contDiffAt_circleField`) and vanishes at `1`.

The radius tends to `1` along every solution off the origin, and the angle increases to the next
multiple of `2π`, so every forward solution from a point `z ≠ 0` tends to `1`
(`TauCeti.LyapunovStabilityExample.tendsto_of_mem_forwardSolutions_circleField`); in particular the
convergence clause of asymptotic stability holds with radius `1`
(`TauCeti.LyapunovStabilityExample.exists_tendsto_circleField`). But a solution starting on the
unit circle just above `1` runs once around the circle and passes through `-1`, at distance `2`
from `1`, so `1` is not Lyapunov stable
(`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_circleField`), and hence not
asymptotically stable (`TauCeti.LyapunovStabilityExample.not_isAsymptoticallyStable_circleField`):
the stability clause in the definition of asymptotic stability is not redundant.

The proofs use explicit solutions. The square of the radius solves the logistic equation
`ρ′ = 2 ρ (1 - ρ)`, so the radius is the square root of `TauCeti.logisticSolution`. On the
unit circle the point `ζ = e^{iθ}` satisfies `ζ′ = -(i / 2) (ζ - 1) ^ 2`, which the boundary
Cayley map `TauCeti.boundaryCayley x = (x - i) / (x + i)` turns into `x′ = 1`: from
`ζ 0 = TauCeti.boundaryCayley x₀` the solution is `ζ t = TauCeti.boundaryCayley (x₀ + t)`, and
from `ζ 0 = 1` it stays at `1`. Since the field is smooth along these curves, uniqueness of forward
solutions (`TauCeti.eqOn_of_mem_forwardSolutions_of_contDiffAt`) makes them the only ones.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Problem 6.16 on p. 200.
-/

public section

open Complex Filter Topology

namespace TauCeti.LyapunovStabilityExample

/-- Teschl's field on `ℂ` with an attracting but unstable equilibrium at `1`. In polar coordinates
`z = r e^{iθ}` it is `r′ = r (1 - r ^ 2)`, `θ′ = 1 - cos θ`: the unit circle attracts every orbit
off the origin, and on it the angle increases towards the next multiple of `2π`. -/
noncomputable def circleField (z : ℂ) : ℂ :=
  (1 - ‖z‖ ^ 2) • z + (1 - z.re / ‖z‖) • (I * z)

/-- Unfolding lemma for `circleField`. -/
theorem circleField_def (z : ℂ) :
    circleField z = (1 - ‖z‖ ^ 2) • z + (1 - z.re / ‖z‖) • (I * z) := (rfl)

/-- The point `1` is an equilibrium of `circleField`. -/
@[simp]
theorem circleField_one : circleField 1 = 0 := by
  simp [circleField_def]

/-- The origin is an equilibrium of `circleField`. -/
@[simp]
theorem circleField_zero : circleField 0 = 0 := by
  simp [circleField_def]

/-- `circleField` is smooth away from the origin. -/
theorem contDiffAt_circleField {n : WithTop ℕ∞} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n circleField z := by
  have hn : ContDiffAt ℝ n (fun z : ℂ ↦ ‖z‖) z := contDiffAt_norm ℝ hz
  have hre : ContDiffAt ℝ n (fun z : ℂ ↦ z.re) z := reCLM.contDiff.contDiffAt
  rw [show circleField = fun z ↦ (1 - ‖z‖ ^ 2) • z + (1 - z.re / ‖z‖) • (I * z) from
    funext circleField_def]
  exact ((contDiffAt_const.sub (hn.pow 2)).smul contDiffAt_id).add
    ((contDiffAt_const.sub (hre.div hn (norm_ne_zero_iff.mpr hz))).smul
      (contDiffAt_const.mul contDiffAt_id))

/-- In polar form, `circleField (r ζ)` with `r > 0` and `‖ζ‖ = 1` is
`r (1 - r ^ 2) ζ + r (1 - re ζ) i ζ`, and `(1 - re ζ) i ζ = -(i / 2) (ζ - 1) ^ 2` on the unit
circle. -/
private lemma circleField_ofReal_mul {r : ℝ} (hr : 0 < r) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    circleField (r * ζ) = r * ((1 - r ^ 2) * ζ - I / 2 * (ζ - 1) ^ 2) := by
  have hn : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have h := congrArg (· ^ 2) hζ
  simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
  rw [circleField_def, hn]
  apply Complex.ext
  · simp [pow_two]
    field_simp
    ring
  · simp [pow_two]
    field_simp
    linear_combination -h

/-! ### The radial part -/

/-- The solution of `r′ = r (1 - r ^ 2)` with `r 0 = r₀ ≥ 0`: its square solves the logistic
equation `ρ′ = 2 ρ (1 - ρ)`. -/
private noncomputable def radius (r₀ t : ℝ) : ℝ :=
  √(logisticSolution 2 1 (r₀ ^ 2) t)

private lemma radius_pos {r₀ : ℝ} (hr₀ : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) : 0 < radius r₀ t :=
  Real.sqrt_pos.mpr (logisticSolution_pos zero_le_two one_pos (pow_pos hr₀ 2) ht)

private lemma radius_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : radius r₀ 0 = r₀ := by
  rw [radius, logisticSolution_apply_zero _ one_ne_zero, Real.sqrt_sq hr₀]

private lemma radius_one (t : ℝ) : radius 1 t = 1 := by
  simp [radius]

private lemma hasDerivAt_radius {r₀ : ℝ} (hr₀ : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (radius r₀) (radius r₀ t * (1 - radius r₀ t ^ 2)) t := by
  have hρ := logisticSolution_pos zero_le_two one_pos (pow_pos hr₀ 2) ht
  have hden := logisticSolution_denom_pos zero_le_two one_pos (sq_nonneg r₀) ht
  have h := (hasDerivAt_logisticSolution hden.ne').sqrt hρ.ne'
  refine h.congr_deriv ?_
  rw [radius, Real.sq_sqrt hρ.le, logisticField_def]
  field_simp
  rw [Real.sq_sqrt hρ.le]
  ring

private lemma tendsto_radius {r₀ : ℝ} (hr₀ : 0 < r₀) : Tendsto (radius r₀) atTop (𝓝 1) := by
  have h := (tendsto_logisticSolution_atTop two_pos 1 (pow_ne_zero 2 hr₀.ne')).sqrt
  rwa [Real.sqrt_one] at h

/-! ### The angular part -/

/-- The solution of `ζ′ = -(i / 2) (ζ - 1) ^ 2` on the unit circle with `ζ 0 = ζ₀`: for
`ζ₀ = boundaryCayley x₀` it is `t ↦ boundaryCayley (x₀ + t)`, and from `ζ₀ = 1` it stays at `1`. -/
private noncomputable def angle (ζ₀ : ℂ) (t : ℝ) : ℂ :=
  if ζ₀ = 1 then 1 else boundaryCayley (inverseCayleyCoord ζ₀ + t)

private lemma angle_zero {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) : angle ζ₀ 0 = ζ₀ := by
  rw [angle]
  split_ifs with h1
  · exact h1.symm
  · simpa using cayley_inverseCayleyCoord hζ₀ h1

private lemma norm_angle (ζ₀ : ℂ) (t : ℝ) : ‖angle ζ₀ t‖ = 1 := by
  rw [angle]
  split_ifs
  · exact norm_one
  · exact Circle.norm_coe _

private lemma hasDerivAt_angle (ζ₀ : ℂ) (t : ℝ) :
    HasDerivAt (angle ζ₀) (-(I / 2) * (angle ζ₀ t - 1) ^ 2) t := by
  rcases eq_or_ne ζ₀ 1 with rfl | h1
  · rw [show angle 1 = fun _ ↦ 1 from funext fun _ ↦ by simp [angle]]
    simpa using hasDerivAt_const t (1 : ℂ)
  rw [show angle ζ₀ = fun t ↦ (boundaryCayley (inverseCayleyCoord ζ₀ + t) : ℂ) from
    funext fun _ ↦ by simp [angle, h1]]
  simp only [coe_boundaryCayley]
  set x := inverseCayleyCoord ζ₀
  have hs : HasDerivAt (fun t : ℝ ↦ ((x + t : ℝ) : ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).const_add x).ofReal_comp
  have hd : ((x + t : ℝ) : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have h := (hs.sub_const I).fun_div (hs.add_const I) hd
  convert h using 1
  field_simp
  linear_combination (-4 * I) * I_sq

private lemma tendsto_angle (ζ₀ : ℂ) : Tendsto (angle ζ₀) atTop (𝓝 1) := by
  rcases eq_or_ne ζ₀ 1 with rfl | h1
  · exact tendsto_const_nhds.congr fun t ↦ by simp [angle]
  have hs : Tendsto (fun t : ℝ ↦ ((inverseCayleyCoord ζ₀ + t : ℝ) : ℂ)) atTop
      (Bornology.cobounded ℂ) :=
    (RCLike.tendsto_ofReal_atTop_cobounded ℂ).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  refine (tendsto_sub_I_div_add_I_cobounded.comp hs).congr fun t ↦ ?_
  simp [angle, h1]

/-! ### The solutions -/

/-- The forward solution of `circleField` from `z ≠ 0`: radius times angle. -/
private noncomputable def solution (z : ℂ) (t : ℝ) : ℂ :=
  radius ‖z‖ t * angle (z / ‖z‖) t

private lemma norm_div_norm {z : ℂ} (hz : z ≠ 0) : ‖z / ‖z‖‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

private lemma solution_ne_zero {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 ≤ t) : solution z t ≠ 0 := by
  have hr := radius_pos (norm_pos_iff.mpr hz) ht
  have hζ := norm_angle (z / ‖z‖) t
  refine mul_ne_zero (ofReal_ne_zero.mpr hr.ne') fun h ↦ ?_
  simp [h] at hζ

private lemma solution_mem_forwardSolutions {z : ℂ} (hz : z ≠ 0) :
    solution z ∈ forwardSolutions circleField z := by
  refine mem_forwardSolutions_iff.mpr ⟨?_, fun t ht ↦ ?_⟩
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [solution, radius_zero (norm_nonneg z), angle_zero (norm_div_norm hz)]
    field_simp
  · have ht : 0 ≤ t := ht
    have hr := radius_pos (norm_pos_iff.mpr hz) ht
    have h := (hasDerivAt_radius (norm_pos_iff.mpr hz) ht).ofReal_comp.mul
      (hasDerivAt_angle (z / ‖z‖) t)
    refine HasDerivAt.hasDerivWithinAt ?_
    unfold solution
    dsimp only
    rw [circleField_ofReal_mul hr (norm_angle _ t)]
    convert h using 1
    push_cast
    ring

private lemma tendsto_solution {z : ℂ} (hz : z ≠ 0) : Tendsto (solution z) atTop (𝓝 1) := by
  have h := ((continuous_ofReal.tendsto 1).comp (tendsto_radius (norm_pos_iff.mpr hz))).mul
    (tendsto_angle (z / ‖z‖))
  rw [ofReal_one, one_mul] at h
  exact h

/-! ### Convergence without stability -/

/-- From every point a forward solution of `circleField` exists. -/
theorem nonempty_forwardSolutions_circleField (z : ℂ) :
    (forwardSolutions circleField z).Nonempty := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨fun _ ↦ 0, mem_forwardSolutions_of_isIntegralCurve
      (isIntegralCurve_const fun _ ↦ circleField_zero) rfl⟩
  · exact ⟨solution z, solution_mem_forwardSolutions hz⟩

/-- Every forward solution of `circleField` from a point other than the origin tends to `1`. -/
theorem tendsto_of_mem_forwardSolutions_circleField {z : ℂ} (hz : z ≠ 0) {γ : ℝ → ℂ}
    (hγ : γ ∈ forwardSolutions circleField z) : Tendsto γ atTop (𝓝 1) := by
  have heq := eqOn_of_mem_forwardSolutions_of_contDiffAt (solution_mem_forwardSolutions hz) hγ
    fun t ht ↦ contDiffAt_circleField (solution_ne_zero hz ht)
  exact (tendsto_solution hz).congr' ((eventually_ge_atTop 0).mono fun t ht ↦ heq ht)

/-- The convergence clause of asymptotic stability holds for `circleField` at `1`, with radius `1`:
from every point within distance `1` of `1` a forward solution exists, and every forward solution
tends to `1`. -/
theorem exists_tendsto_circleField : ∃ δ > 0, ∀ z, dist z 1 < δ →
    (forwardSolutions circleField z).Nonempty ∧
      ∀ γ ∈ forwardSolutions circleField z, Tendsto γ atTop (𝓝 1) := by
  refine ⟨1, one_pos, fun z hz ↦ ⟨nonempty_forwardSolutions_circleField z, fun γ hγ ↦ ?_⟩⟩
  refine tendsto_of_mem_forwardSolutions_circleField ?_ hγ
  rintro rfl
  simp at hz

/-- The equilibrium `1` of `circleField` is not Lyapunov stable: from points of the unit circle
arbitrarily close to `1`, the solution runs around the circle through `-1`, at distance `2`
from `1`. -/
theorem not_isLyapunovStable_circleField : ¬ IsLyapunovStable circleField 1 := by
  rw [not_isLyapunovStable_iff]
  refine ⟨2, two_pos, fun δ hδ ↦ ?_⟩
  set T : ℝ := 4 / δ with hT_def
  have hT : 0 < T := by positivity
  have hd : ((-T : ℝ) : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  set ζ₀ : ℂ := ↑(boundaryCayley (-T)) with hζ₀_def
  have hnorm : ‖ζ₀‖ = 1 := Circle.norm_coe _
  have hζ₀ : ζ₀ ≠ 0 := by
    intro h
    simp [h] at hnorm
  refine ⟨ζ₀, ?_, .inr ⟨solution ζ₀, solution_mem_forwardSolutions hζ₀, T, hT, ?_⟩⟩
  · have hle : T ≤ ‖((-T : ℝ) : ℂ) + I‖ := by
      simpa [abs_of_pos hT] using abs_re_le_norm (((-T : ℝ) : ℂ) + I)
    rw [dist_comm, dist_eq_norm, hζ₀_def, coe_boundaryCayley, one_sub_sub_I_div_add_I hd,
      norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
    calc 2 / ‖((-T : ℝ) : ℂ) + I‖ ≤ 2 / T := div_le_div_of_nonneg_left zero_le_two hT hle
      _ = δ / 2 := by rw [hT_def]; field_simp; ring
      _ < δ := half_lt_self hδ
  · have h1 : ζ₀ ≠ 1 := fun h ↦ boundaryCayley_ne_one _ (Circle.coe_eq_one.mp h)
    have hx : inverseCayleyCoord ζ₀ = -T := by
      rw [hζ₀_def, coe_boundaryCayley, inverseCayleyCoord_cayley, ofReal_re]
    have hsol : solution ζ₀ T = -1 := by
      simp only [solution, hnorm, ofReal_one, div_one, radius_one, one_mul, angle, h1, ↓reduceIte,
        hx, neg_add_cancel, coe_boundaryCayley]
      simp
    rw [hsol, dist_eq_norm]
    norm_num

/-- The equilibrium `1` of `circleField` is not asymptotically stable, although every forward
solution starting within distance `1` of it tends to it (`exists_tendsto_circleField`). -/
theorem not_isAsymptoticallyStable_circleField : ¬ IsAsymptoticallyStable circleField 1 :=
  fun h ↦ not_isLyapunovStable_circleField h.isLyapunovStable

end TauCeti.LyapunovStabilityExample
