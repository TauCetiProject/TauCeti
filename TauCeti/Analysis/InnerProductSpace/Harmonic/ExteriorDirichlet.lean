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
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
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
agree on `{‖x‖ ≥ 1}`: their difference vanishes on the sphere and is small far out, and the
comparison principle on annuli `1 < ‖x‖ < R` bounds it everywhere. The condition at infinity is
needed: `1 - ‖x‖ ^ (2 - n)` and `0` are both harmonic on `{‖x‖ > 1}`, continuous up to the sphere
and zero on it.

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

/-- A function harmonic on `{‖x‖ > 1}`, continuous on `{‖x‖ ≥ 1}`, zero on the unit sphere and
tending to `0` at infinity is bounded by every `ε > 0` on `{‖x‖ ≥ 1}`. -/
private theorem abs_le_of_harmonicOnNhd_exterior [Nontrivial E] {w : E → ℝ}
    (hh : HarmonicOnNhd w {x | 1 < ‖x‖}) (hc : ContinuousOn w {x | 1 ≤ ‖x‖})
    (hs : EqOn w 0 (sphere 0 1)) (ht : Tendsto w (cocompact E) (𝓝 0)) {ε : ℝ} (hε : 0 < ε)
    {x : E} (hx : 1 ≤ ‖x‖) : |w x| ≤ ε := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  -- far out, `|w| ≤ ε`
  obtain ⟨K, hK, hKw⟩ := mem_cocompact.1 (ht.eventually (Metric.closedBall_mem_nhds 0 hε))
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ ‖x‖ + 1
  have hfar {y : E} (hy : R ≤ ‖y‖) : |w y| ≤ ε := by
    have hyK : y ∈ Kᶜ := fun h ↦ by
      have := mem_closedBall_zero_iff.1 (hR₀ h)
      linarith [le_max_left R₀ ‖x‖]
    simpa [Real.dist_eq] using hKw hyK
  rcases hx.eq_or_lt with hx1 | hx1
  · simp [hs (mem_sphere_zero_iff_norm.2 hx1.symm), hε.le]
  -- the comparison principle on the annulus `1 < ‖y‖ < R`
  set U := {y : E | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hcl : closure U ⊆ {y | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ R} := closure_minimal
    (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  have hUb : Bornology.IsBounded U :=
    (isBounded_closedBall (x := (0 : E)) (r := R)).subset fun y hy ↦
      mem_closedBall_zero_iff.2 hy.2.le
  have hUh : HarmonicOnNhd w U := hh.mono fun y hy ↦ hy.1
  have hUc : ContinuousOn w (closure U) := hc.mono fun y hy ↦ (hcl hy).1
  have hfr (y : E) (hy : y ∈ frontier U) : |w y| ≤ ε := by
    rw [hUo.frontier_eq] at hy
    obtain ⟨h1, -⟩ := hcl hy.1
    rcases h1.eq_or_lt with h1 | h1
    · simp [hs (mem_sphere_zero_iff_norm.2 h1.symm), hε.le]
    · exact hfar (not_lt.1 fun h ↦ hy.2 ⟨h1, h⟩)
  have hxU : x ∈ closure U := subset_closure ⟨hx1, by linarith [le_max_right R₀ ‖x‖]⟩
  have hle := hUh.subharmonicOn.le_of_le_frontier hUo hUb hUc (harmonicOnNhd_const ε)
    continuousOn_const (fun y hy ↦ (le_abs_self _).trans (hfr y hy)) x hxU
  have hge := hUh.neg.subharmonicOn.le_of_le_frontier hUo hUb hUc.neg (harmonicOnNhd_const ε)
    continuousOn_const (fun y hy ↦ (neg_le_abs _).trans (hfr y hy)) x hxU
  exact abs_le.2 ⟨by simpa using neg_le.1 hge, hle⟩

/-- **Uniqueness for the exterior Dirichlet problem.** Two solutions with the same data agree on
`{‖x‖ ≥ 1}`. -/
theorem IsExteriorDirichletSolution.eqOn {f u v : E → ℝ} (hu : IsExteriorDirichletSolution f u)
    (hv : IsExteriorDirichletSolution f v) : EqOn u v {x | 1 ≤ ‖x‖} := by
  intro x hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim x 0] at hx
    linarith
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  refine abs_le_of_harmonicOnNhd_exterior (w := u - v) (hu.1.sub hv.1) (hu.2.1.sub hv.2.1)
    (fun y hy ↦ ?_) (by rw [← sub_zero (0 : ℝ)]; exact hu.2.2.2.sub hv.2.2.2) hε hx
  simp [hu.2.2.1 hy, hv.2.2.1 hy]

/-- **Existence for the exterior Dirichlet problem.** In dimension at least three, for data `f`
continuous on the unit sphere, the Kelvin transform of the solution of the Dirichlet problem in
the unit ball solves the exterior problem. -/
theorem exists_isExteriorDirichletSolution (hn : 3 ≤ finrank ℝ E) {f : E → ℝ}
    (hf : ContinuousOn f (sphere 0 1)) : ∃ u, IsExteriorDirichletSolution f u := by
  obtain ⟨v, hvh, hvc, hvf⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hf
  have hne {x : E} (hx : 1 ≤ ‖x‖) : x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hx)
  have hinv {x : E} (hx : 1 ≤ ‖x‖) : inversion 0 1 x ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_inversion_zero_one]
    exact inv_le_one_of_one_le₀ hx
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hvc
  refine ⟨kelvinTransform v, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩⟩
  · refine hvh.kelvinTransform x ⟨?_, hne (le_of_lt hx)⟩
    rw [mem_preimage, mem_ball_zero_iff, norm_inversion_zero_one]
    exact inv_lt_one_of_one_lt₀ hx
  · rw [show kelvinTransform v = fun y ↦ ‖y‖ ^ (2 - finrank ℝ E : ℝ) • v (inversion 0 1 y) from
      funext (kelvinTransform_apply v)]
    exact (contDiffAt_norm_rpow_of_ne (n := 0) _ (hne hx)).continuousAt.continuousWithinAt.smul
      ((hvc _ (hinv hx)).comp (continuousAt_const.inversion continuousAt_const continuousAt_id
        (hne hx)).continuousWithinAt fun y hy ↦ hinv hy)
  · rw [kelvinTransform_apply, inversion_of_mem_sphere (by simpa using hx),
      mem_sphere_zero_iff_norm.1 hx, Real.one_rpow, one_smul, hvf hx]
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
