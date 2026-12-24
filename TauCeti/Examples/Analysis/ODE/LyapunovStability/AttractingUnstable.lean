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
import Mathlib.Topology.Bornology.BoundedOperation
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
unit circle the point `ζ = e^{iθ}` satisfies `ζ′ = -(i / 2) (ζ - 1) ^ 2`, so `1 / (ζ - 1)` moves
with constant speed `i / 2`, and `ζ t = 1 + w / (1 + t (i w / 2))` for `w = ζ 0 - 1`. Since the
field is smooth along these curves, uniqueness of forward solutions
(`TauCeti.eqOn_of_mem_forwardSolutions_of_contDiffAt`) makes them the only ones.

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

private lemma logisticSolution_pos {r₀ : ℝ} (hr₀ : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < logisticSolution 2 1 (r₀ ^ 2) t := by
  rw [logisticSolution_def]
  exact div_pos (by positivity) (logisticSolution_denom_pos zero_le_two one_pos (sq_nonneg r₀) ht)

private lemma radius_pos {r₀ : ℝ} (hr₀ : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) : 0 < radius r₀ t :=
  Real.sqrt_pos.mpr (logisticSolution_pos hr₀ ht)

private lemma radius_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : radius r₀ 0 = r₀ := by
  rw [radius, logisticSolution_apply_zero _ one_ne_zero, Real.sqrt_sq hr₀]

private lemma radius_one (t : ℝ) : radius 1 t = 1 := by
  simp [radius]

private lemma hasDerivAt_radius {r₀ : ℝ} (hr₀ : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (radius r₀) (radius r₀ t * (1 - radius r₀ t ^ 2)) t := by
  have hρ := logisticSolution_pos hr₀ ht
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

/-- The solution of `ζ′ = -(i / 2) (ζ - 1) ^ 2` with `ζ 0 = 1 + w`. -/
private noncomputable def angle (w : ℂ) (t : ℝ) : ℂ :=
  1 + w / (1 + t * (I * w / 2))

/-- The condition `‖1 + w‖ = 1` in coordinates. -/
private lemma re_im_of_norm_one_add {w : ℂ} (hw : ‖1 + w‖ = 1) :
    w.re * w.re + 2 * w.re + w.im * w.im = 0 := by
  have h := congrArg (· ^ 2) hw
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im, zero_add,
    one_pow] at h
  linear_combination h

private lemma angle_denom_ne_zero {w : ℂ} (hw : ‖1 + w‖ = 1) (t : ℝ) :
    1 + t * (I * w / 2) ≠ 0 := by
  have h := re_im_of_norm_one_add hw
  intro h0
  have h1 := congrArg re h0
  have h2 := congrArg im h0
  simp only [add_re, one_re, mul_re, ofReal_re, div_ofNat_re, I_re, zero_mul, I_im, one_mul,
    zero_sub, ofReal_im, div_ofNat_im, mul_im, zero_add, sub_zero, zero_re, add_im, one_im,
    add_zero, zero_im, mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at h1 h2
  rcases h2 with rfl | hre
  · simp at h1
  · rw [hre] at h
    have him : w.im = 0 := mul_self_eq_zero.mp (by linarith)
    simp [him] at h1

private lemma norm_angle {w : ℂ} (hw : ‖1 + w‖ = 1) (t : ℝ) : ‖angle w t‖ = 1 := by
  have h := re_im_of_norm_one_add hw
  have hd := angle_denom_ne_zero hw t
  have hsq : ‖1 + t * (I * w / 2) + w‖ ^ 2 = ‖1 + t * (I * w / 2)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, div_ofNat_re, I_re, zero_mul, I_im, one_mul,
      zero_sub, ofReal_im, div_ofNat_im, mul_im, zero_add, sub_zero, add_im, one_im, add_zero]
    linear_combination h
  have hn : ‖1 + t * (I * w / 2) + w‖ = ‖1 + t * (I * w / 2)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [angle, show 1 + w / (1 + t * (I * w / 2)) = (1 + t * (I * w / 2) + w) / (1 + t * (I * w / 2))
    by rw [add_div, div_self hd], norm_div, hn, div_self (norm_ne_zero_iff.mpr hd)]

private lemma hasDerivAt_angle {w : ℂ} (hw : ‖1 + w‖ = 1) (t : ℝ) :
    HasDerivAt (angle w) (-(I / 2) * (angle w t - 1) ^ 2) t := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + (t : ℂ) * (I * w / 2)) (I * w / 2) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (I * w / 2)).const_add 1
  have hne := angle_denom_ne_zero hw t
  unfold angle
  convert ((hasDerivAt_const t w).fun_div hd hne).const_add 1 using 1
  rw [add_sub_cancel_left, div_pow]
  ring

private lemma tendsto_angle (w : ℂ) : Tendsto (angle w) atTop (𝓝 1) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact tendsto_const_nhds.congr fun t ↦ by simp [angle]
  have hd : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ) * (I * w / 2)) atTop (Bornology.cobounded ℂ) :=
    (tendsto_const_add_cobounded 1).comp ((tendsto_mul_right_cobounded (by simp [hw])).comp
      (RCLike.tendsto_ofReal_atTop_cobounded ℂ))
  have h := (tendsto_inv₀_cobounded.comp hd).const_mul w
  have h1 := h.const_add 1
  rw [mul_zero, add_zero] at h1
  refine h1.congr fun t ↦ ?_
  simp [angle, div_eq_mul_inv]

/-! ### The solutions -/

/-- The forward solution of `circleField` from `z ≠ 0`: radius times angle. -/
private noncomputable def solution (z : ℂ) (t : ℝ) : ℂ :=
  radius ‖z‖ t * angle (z / ‖z‖ - 1) t

private lemma norm_one_add_div_norm_sub_one {z : ℂ} (hz : z ≠ 0) : ‖1 + (z / ‖z‖ - 1)‖ = 1 := by
  rw [add_sub_cancel, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

private lemma solution_ne_zero {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 ≤ t) : solution z t ≠ 0 := by
  have hr := radius_pos (norm_pos_iff.mpr hz) ht
  have hζ := norm_angle (norm_one_add_div_norm_sub_one hz) t
  refine mul_ne_zero (ofReal_ne_zero.mpr hr.ne') fun h ↦ ?_
  simp [h] at hζ

private lemma solution_mem_forwardSolutions {z : ℂ} (hz : z ≠ 0) :
    solution z ∈ forwardSolutions circleField z := by
  have hw := norm_one_add_div_norm_sub_one hz
  refine mem_forwardSolutions_iff.mpr ⟨?_, fun t ht ↦ ?_⟩
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [solution, radius_zero (norm_nonneg z), angle, ofReal_zero, zero_mul, add_zero,
      div_one, add_sub_cancel]
    field_simp
  · have ht : 0 ≤ t := ht
    have hr := radius_pos (norm_pos_iff.mpr hz) ht
    have h := (hasDerivAt_radius (norm_pos_iff.mpr hz) ht).ofReal_comp.mul (hasDerivAt_angle hw t)
    refine HasDerivAt.hasDerivWithinAt ?_
    unfold solution
    dsimp only
    rw [circleField_ofReal_mul hr (norm_angle hw t)]
    convert h using 1
    push_cast
    ring

private lemma tendsto_solution {z : ℂ} (hz : z ≠ 0) : Tendsto (solution z) atTop (𝓝 1) := by
  have h := ((continuous_ofReal.tendsto 1).comp (tendsto_radius (norm_pos_iff.mpr hz))).mul
    (tendsto_angle (z / ‖z‖ - 1))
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
  have hd : (T : ℂ) * I + 1 ≠ 0 := by
    intro h
    simpa using congrArg re h
  set ζ₀ : ℂ := (T * I - 1) / (T * I + 1) with hζ₀_def
  have hsub : ζ₀ - 1 = -2 / (T * I + 1) := by
    rw [hζ₀_def]
    field_simp
    ring
  have hnorm : ‖ζ₀‖ = 1 := by
    rw [hζ₀_def, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hd),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
  have hζ₀ : ζ₀ ≠ 0 := by
    intro h
    simp [h] at hnorm
  refine ⟨ζ₀, ?_, .inr ⟨solution ζ₀, solution_mem_forwardSolutions hζ₀, T, hT, ?_⟩⟩
  · have hle : T ≤ ‖(T : ℂ) * I + 1‖ := by
      simpa [abs_of_pos hT] using abs_im_le_norm ((T : ℂ) * I + 1)
    rw [dist_eq_norm, hsub, norm_div, norm_neg, Complex.norm_two]
    calc 2 / ‖(T : ℂ) * I + 1‖ ≤ 2 / T := div_le_div_of_nonneg_left zero_le_two hT hle
      _ = δ / 2 := by rw [hT_def]; field_simp; ring
      _ < δ := half_lt_self hδ
  · have hsol : solution ζ₀ T = -1 := by
      simp only [solution, hnorm, radius_one, ofReal_one, div_one, one_mul, angle, hsub]
      field_simp
      ring
    rw [hsol, dist_eq_norm]
    norm_num

/-- The equilibrium `1` of `circleField` is not asymptotically stable, although every forward
solution starting within distance `1` of it tends to it (`exists_tendsto_circleField`). -/
theorem not_isAsymptoticallyStable_circleField : ¬ IsAsymptoticallyStable circleField 1 :=
  fun h ↦ not_isLyapunovStable_circleField h.isLyapunovStable

end TauCeti.LyapunovStabilityExample
