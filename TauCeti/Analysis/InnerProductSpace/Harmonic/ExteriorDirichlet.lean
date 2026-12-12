/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Euclidean.Inversion.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
import TauCeti.Analysis.InnerProductSpace.Laplacian.ExponentialDecay
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Geometry.Euclidean.Inversion

/-!
# The exterior Dirichlet problem for the unit sphere

A solution of the exterior Dirichlet problem for the unit sphere with data `f` is a function `u`
harmonic on `{‖x‖ > 1}`, continuous on `{‖x‖ ≥ 1}`, equal to `f` on the unit sphere and tending
to `0` at infinity (`TauCeti.IsExteriorDirichletSolution`).

In dimension `n ≥ 3` and for `f` continuous on the sphere a solution exists: it is the Kelvin
transform `‖x‖ ^ (2 - n) v(x / ‖x‖²)` of the solution `v` of the Dirichlet problem in the unit
ball, which tends to `0` at infinity because `|v|` is bounded. In every dimension two solutions
agree on `{‖x‖ ≥ 1}`: their difference vanishes on the sphere and tends to `0` at infinity, so the
exterior comparison principle `TauCeti.le_mul_exp_of_sq_mul_le_laplacian` (at rate `0`) bounds it
by `0` from both sides. The condition at infinity is needed: `0` and, for `n ≠ 2`,
`1 - ‖x‖ ^ (2 - n)`, or, for `n = 2`, `log ‖x‖`, are harmonic on `{‖x‖ > 1}`, continuous up to the
sphere and zero on it.

## Main results

* `TauCeti.IsExteriorDirichletSolution.eqOn`: uniqueness.
* `TauCeti.exists_isExteriorDirichletSolution`: existence in dimension at least three.
* `TauCeti.exteriorDirichlet`: existence and uniqueness.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic function theory*, 2nd ed., Graduate Texts in
  Mathematics **137**, Springer, 2001, Theorem 4.11 and the remark after it.
-/

public section

namespace TauCeti

open Filter Metric Set Module InnerProductSpace EuclideanGeometry
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A solution of the exterior Dirichlet problem for the unit sphere with data `f`: harmonic
outside the closed unit ball, continuous where `‖x‖ ≥ 1`, equal to `f` on the sphere, and
tending to `0` at infinity. -/
def IsExteriorDirichletSolution (f u : E → ℝ) : Prop :=
  HarmonicOnNhd u {x | 1 < ‖x‖} ∧ ContinuousOn u {x | 1 ≤ ‖x‖} ∧ EqOn u f (sphere 0 1) ∧
    Tendsto u (cocompact E) (𝓝 0)

/-- Unfolding `TauCeti.IsExteriorDirichletSolution`. -/
theorem isExteriorDirichletSolution_iff {f u : E → ℝ} :
    IsExteriorDirichletSolution f u ↔
      HarmonicOnNhd u {x | 1 < ‖x‖} ∧ ContinuousOn u {x | 1 ≤ ‖x‖} ∧ EqOn u f (sphere 0 1) ∧
        Tendsto u (cocompact E) (𝓝 0) :=
  Iff.rfl

/-- **Uniqueness for the exterior Dirichlet problem.** Two solutions with the same data agree on
`{‖x‖ ≥ 1}`. -/
theorem IsExteriorDirichletSolution.eqOn {f u v : E → ℝ} (hu : IsExteriorDirichletSolution f u)
    (hv : IsExteriorDirichletSolution f v) : EqOn u v {x | 1 ≤ ‖x‖} := by
  -- the exterior comparison principle at rate `0` bounds a difference of two solutions by `0`
  have key {u v : E → ℝ} (hu : IsExteriorDirichletSolution f u)
      (hv : IsExteriorDirichletSolution f v) {x : E} (hx : 1 ≤ ‖x‖) : u x - v x ≤ 0 := by
    obtain ⟨huh, huc, huf, hut⟩ := isExteriorDirichletSolution_iff.1 hu
    obtain ⟨hvh, hvc, hvf, hvt⟩ := isExteriorDirichletSolution_iff.1 hv
    have hh : HarmonicOnNhd (u - v) {x | 1 < ‖x‖} := huh.sub hvh
    simpa using le_mul_exp_of_sq_mul_le_laplacian (u := u - v) (R := 1) (c := 0) (M := 0)
      one_pos le_rfl le_rfl (huc.sub hvc) (fun y hy ↦ (hh y hy).1)
      (fun y hy ↦ by simp [(hh y hy).2.self_of_nhds])
      (fun y hy ↦ by simp [huf (mem_sphere_zero_iff_norm.2 hy),
        hvf (mem_sphere_zero_iff_norm.2 hy)])
      (by simpa [Pi.sub_def] using hut.sub hvt) hx
  intro x hx
  linarith [key hu hv hx, key hv hu hx]

/-- **Existence for the exterior Dirichlet problem.** In dimension at least three, for data `f`
continuous on the unit sphere, the exterior Dirichlet problem with data `f` has a solution. -/
theorem exists_isExteriorDirichletSolution (hn : 3 ≤ finrank ℝ E) {f : E → ℝ}
    (hf : ContinuousOn f (sphere 0 1)) : ∃ u, IsExteriorDirichletSolution f u := by
  obtain ⟨v, hvh, hvc, hvf⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hf
  have hne {x : E} (hx : 1 ≤ ‖x‖) : x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hx)
  have hinv {x : E} (hx : 1 ≤ ‖x‖) : inversion 0 1 x ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_inversion_zero_one]
    exact inv_le_one_of_one_le₀ hx
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hvc
  refine ⟨kelvinTransform v,
    isExteriorDirichletSolution_iff.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩⟩
  · refine hvh.kelvinTransform x ⟨?_, hne (le_of_lt hx)⟩
    rw [mem_preimage, mem_ball_zero_iff, norm_inversion_zero_one]
    exact inv_lt_one_of_one_lt₀ hx
  · rw [show kelvinTransform v = fun y ↦ ‖y‖ ^ (2 - finrank ℝ E : ℝ) • v (inversion 0 1 y) from
      funext (kelvinTransform_apply v)]
    exact (contDiffAt_norm_rpow_of_ne (n := 0) _ (hne hx)).continuousAt.continuousWithinAt.smul
      ((hvc _ (hinv hx)).comp (continuousAt_const.inversion continuousAt_const continuousAt_id
        (hne hx)).continuousWithinAt fun y hy ↦ hinv hy)
  · simp [kelvinTransform_apply, inversion_of_mem_sphere hx,
      mem_sphere_zero_iff_norm.1 hx, hvf hx]
  · -- `|K[v](x)| ≤ M ‖x‖ ^ (2 - n)` for `‖x‖ ≥ 1`
    have hp : (2 - finrank ℝ E : ℝ) < 0 := by
      have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
      linarith
    have hlim : Tendsto (fun x : E ↦ M * ‖x‖ ^ (2 - finrank ℝ E : ℝ)) (cocompact E) (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (neg_pos.2 hp)).comp
        (tendsto_norm_cocompact_atTop (E := E))).const_mul M |>.congr fun x ↦ by simp
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_ge_atTop 1] with x hx
    rw [kelvinTransform_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (hinv hx)) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **The exterior Dirichlet problem.** In dimension at least three, for data `f` continuous on
the unit sphere, a solution exists, and two solutions agree where `‖x‖ ≥ 1`. -/
theorem exteriorDirichlet (hn : 3 ≤ finrank ℝ E) {f : E → ℝ}
    (hf : ContinuousOn f (sphere 0 1)) :
    (∃ u, IsExteriorDirichletSolution f u) ∧
      ∀ u v, IsExteriorDirichletSolution f u → IsExteriorDirichletSolution f v →
        EqOn u v {x | 1 ≤ ‖x‖} :=
  ⟨exists_isExteriorDirichletSolution hn hf, fun _ _ hu hv ↦ hu.eqOn hv⟩

end TauCeti
