/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Planar
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# A `W^{1,∞}` function on the slit disc with no Lipschitz representative

On a convex open set `Ω`, a function `u ∈ W^{1,∞}(Ω)` has a representative that is Lipschitz on `Ω`
with constant `‖∇u‖_∞` (`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`), and on an
arbitrary open set its precise representative is locally Lipschitz
(`TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`). This file shows that on a general open
set the local statement cannot be made global, with any constant, even when `Ω` is connected.

The domain is the slit disc `Ω = B(0, 1) ∖ [0, 1) × {0}` (`TauCeti.slitUnitDisc`), which is
star-convex about `(-1/2, 0)` (`TauCeti.starConvex_slitUnitDisc`), hence path-connected, but not a
Lipschitz domain (`TauCeti.not_isLipschitzDomain_slitUnitDisc`). Let `ψ` be a smooth function on
`ℝ` vanishing on `(-∞, 0]` and positive on `(0, ∞)` (`Real.smoothTransition`), and let

`u(s, t) = ψ(s)` for `t > 0`, `u(s, t) = -ψ(s)` for `t ≤ 0`.

Near a point of `Ω` above or below the axis, `u` is `±ψ(s)`; near a point of `Ω` on the axis,
which lies to the left of the slit, `u` vanishes. So `u` is smooth on `Ω`, with `|u| ≤ 1` and a
gradient bounded on `Ω`, and represents an element of `W^{1,∞}(Ω)`. But across the slit `u` jumps
by `2ψ(s)`: the points `(1/2, ±ε)` of `Ω` are at distance `2ε`, while the values of `u` there differ
by `2ψ(1/2) > 0`. A function agreeing almost everywhere on `Ω` with `u` and continuous on `Ω` is `u`
itself on `Ω`, so no representative of `u` is Lipschitz on `Ω`
(`TauCeti.W1p.exists_forall_ae_eq_not_lipschitzOnWith_slitUnitDisc`). In particular the precise
representative of `u`, which is locally Lipschitz on `Ω`, is not Lipschitz on `Ω`, and the
convexity hypothesis of `TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex` cannot be
weakened to star-convexity.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.2 (the characterization of
  `W^{1,∞}` by Lipschitz functions, on domains with `C¹` boundary, and of `W^{1,∞}_loc` by locally
  Lipschitz functions).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Gradient

namespace TauCeti

/-- The function `ψ(s)` above the axis and `-ψ(s)` on and below it, with
`ψ = Real.smoothTransition`. It is smooth on the slit disc and jumps across the slit. -/
private def slitJump (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  if 0 < x.snd then Real.smoothTransition x.fst else -Real.smoothTransition x.fst

/-- `y ↦ ψ(y.fst)` is smooth, with `ψ = Real.smoothTransition`. -/
private theorem contDiff_smoothTransition_fst :
    ContDiff ℝ 1 fun y : WithLp 2 (ℝ × ℝ) ↦ Real.smoothTransition y.fst :=
  Real.smoothTransition.contDiff.comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff

/-- Two points of the plane with the same first coordinate are at distance `|s - t|`. -/
private theorem dist_toLp_mk_mk (a s t : ℝ) :
    dist (WithLp.toLp 2 (a, s)) (WithLp.toLp 2 (a, t)) = |s - t| := by
  simp [WithLp.prod_dist_eq_of_L2, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Near each point of the slit disc, `slitJump` is `s ψ(·.fst)` for a sign `s = ±1`. -/
private theorem exists_slitJump_eventuallyEq {x : WithLp 2 (ℝ × ℝ)} (hx : x ∈ slitUnitDisc) :
    ∃ s : ℝ, |s| = 1 ∧ slitJump =ᶠ[𝓝 x] fun y ↦ s * Real.smoothTransition y.fst := by
  have hfst : Continuous fun y : WithLp 2 (ℝ × ℝ) ↦ y.fst :=
    (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
  have hsnd : Continuous fun y : WithLp 2 (ℝ × ℝ) ↦ y.snd :=
    (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd
  rcases lt_trichotomy x.snd 0 with h | h | h
  · refine ⟨-1, by simp, ?_⟩
    filter_upwards [(isOpen_lt hsnd continuous_const).mem_nhds h] with y hy
    simp [slitJump, not_lt.2 (le_of_lt hy)]
  · have h0 : x.fst < 0 := by
      rcases slitUnitDisc_subset_setOf_fst_lt_zero_or_snd_ne_zero hx with h' | h'
      exacts [h', absurd h h']
    refine ⟨1, by simp, ?_⟩
    filter_upwards [(isOpen_lt hfst continuous_const).mem_nhds h0] with y hy
    rw [slitJump, Real.smoothTransition.zero_of_nonpos (le_of_lt hy)]
    simp
  · refine ⟨1, by simp, ?_⟩
    filter_upwards [(isOpen_lt continuous_const hsnd).mem_nhds h] with y hy
    simp [slitJump, hy]

/-- `slitJump` is smooth on the slit disc. -/
private theorem contDiffOn_slitJump : ContDiffOn ℝ 1 slitJump slitUnitDisc := fun x hx ↦ by
  obtain ⟨s, -, hs⟩ := exists_slitJump_eventuallyEq hx
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hs).contDiffWithinAt
  exact contDiffAt_const.mul contDiff_smoothTransition_fst.contDiffAt

/-- The gradient of `slitJump` is bounded on the slit disc. -/
private theorem exists_norm_gradient_slitJump_le :
    ∃ C : ℝ, ∀ x ∈ slitUnitDisc, ‖∇ slitJump x‖ ≤ C := by
  set f : WithLp 2 (ℝ × ℝ) → ℝ := fun y ↦ Real.smoothTransition y.fst
  have hf : ContDiff ℝ 1 f := contDiff_smoothTransition_fst
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : WithLp 2 (ℝ × ℝ)) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C, fun x hx ↦ ?_⟩
  obtain ⟨s, hs1, hs⟩ := exists_slitJump_eventuallyEq hx
  rw [gradient, LinearIsometryEquiv.norm_map, hs.fderiv_eq,
    fderiv_const_mul (hf.differentiable one_ne_zero x), norm_smul, Real.norm_eq_abs, hs1, one_mul]
  exact hC x (ball_subset_closedBall (slitUnitDisc_subset_ball hx))

/-- `slitJump` is bounded by one, so it lies in `L^∞` of the slit disc. -/
private theorem memLp_slitJump : MemLp slitJump ∞ (volume.restrict slitUnitDisc) := by
  refine memLp_top_of_bound (contDiffOn_slitJump.continuousOn.aestronglyMeasurable
    isOpen_slitUnitDisc.measurableSet) 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  unfold slitJump
  split_ifs <;> constructor <;>
    linarith [Real.smoothTransition.nonneg x.fst, Real.smoothTransition.le_one x.fst]

/-- The gradient of `slitJump` is continuous and bounded on the slit disc, so it lies in `L^∞`
there. -/
private theorem memLp_gradient_slitJump : MemLp (∇ slitJump) ∞ (volume.restrict slitUnitDisc) := by
  obtain ⟨C, hC⟩ := exists_norm_gradient_slitJump_le
  have hgc : ContinuousOn (∇ slitJump) slitUnitDisc :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (contDiffOn_slitJump.continuousOn_fderiv_of_isOpen isOpen_slitUnitDisc le_rfl)
  exact memLp_top_of_bound (hgc.aestronglyMeasurable isOpen_slitUnitDisc.measurableSet) C
    ((ae_restrict_iff' isOpen_slitUnitDisc.measurableSet).2 (Eventually.of_forall hC))

/-- The points `(1/2, t)` with `0 < |t| ≤ 1/4` lie in the slit disc. -/
private theorem toLp_one_half_mem_slitUnitDisc {t : ℝ} (ht : t ≠ 0) (ht' : |t| ≤ 1 / 4) :
    WithLp.toLp 2 ((1 / 2 : ℝ), t) ∈ slitUnitDisc := by
  refine mem_slitUnitDisc.2 ⟨?_, fun _ ↦ ht⟩
  have hsplit : WithLp.toLp 2 ((1 / 2 : ℝ), t) =
      WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ)) + WithLp.toLp 2 ((0 : ℝ), t) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num
  linarith

/-- `slitJump` is not Lipschitz on the slit disc: the points `(1/2, ±ε)` are at distance `2ε`,
but its values there differ by `2ψ(1/2) > 0`. -/
private theorem not_lipschitzOnWith_slitJump (K : ℝ≥0) :
    ¬ LipschitzOnWith K slitJump slitUnitDisc := by
  intro hK
  set c := Real.smoothTransition (1 / 2) with hc_def
  have hc : 0 < c := Real.smoothTransition.pos_of_pos (by norm_num)
  set ε : ℝ := min (1 / 4) (c / (2 * (K + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεq : |ε| ≤ 1 / 4 := by rw [abs_of_pos hε]; exact min_le_left _ _
  have hdist : dist (WithLp.toLp 2 ((1 / 2 : ℝ), ε)) (WithLp.toLp 2 ((1 / 2 : ℝ), -ε)) = 2 * ε := by
    rw [dist_toLp_mk_mk, abs_of_pos (by linarith)]
    ring
  have hval : dist (slitJump (WithLp.toLp 2 ((1 / 2 : ℝ), ε)))
      (slitJump (WithLp.toLp 2 ((1 / 2 : ℝ), -ε))) = 2 * c := by
    simp [slitJump, hε, not_lt_of_gt hε, Real.dist_eq, hc_def, ← two_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
  have h := hK.dist_le_mul _ (toLp_one_half_mem_slitUnitDisc hε.ne' hεq) _
    (toLp_one_half_mem_slitUnitDisc (neg_ne_zero.2 hε.ne') (by rwa [abs_neg]))
  rw [hdist, hval] at h
  have hKc : (K : ℝ) * (2 * ε) ≤ c :=
    calc (K : ℝ) * (2 * ε) ≤ (K + 1) * (2 * ε) := by gcongr; linarith
      _ = 2 * (K + 1) * ε := by ring
      _ ≤ 2 * (K + 1) * (c / (2 * (K + 1))) := by gcongr; exact min_le_right _ _
      _ = c := mul_div_cancel₀ _ (by positivity)
  linarith

/-- **A `W^{1,∞}` function on the slit disc with no Lipschitz representative.** There is
`u ∈ W^{1,∞}(Ω)` on the slit disc `Ω = B(0, 1) ∖ [0, 1) × {0}` such that no function agreeing
almost everywhere on `Ω` with `u` is Lipschitz on `Ω`, with any constant. The slit disc is
star-convex (`TauCeti.starConvex_slitUnitDisc`), and the precise representative of every element
of `W^{1,∞}(Ω)` is locally Lipschitz on `Ω`
(`TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`); on convex domains it is Lipschitz with
constant `‖∇u‖_∞` (`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`). -/
theorem W1p.exists_forall_ae_eq_not_lipschitzOnWith_slitUnitDisc :
    ∃ u : W1p volume slitUnitDiscOpens ∞, ∀ (g : WithLp 2 (ℝ × ℝ) → ℝ) (K : ℝ≥0),
      W1p.value u =ᵐ[volume.restrict (slitUnitDiscOpens : Set (WithLp 2 (ℝ × ℝ)))] g →
        ¬ LipschitzOnWith K g slitUnitDisc := by
  have hv := memLp_slitJump
  have hg := memLp_gradient_slitJump
  rw [← coe_slitUnitDiscOpens] at hv hg
  obtain ⟨u, hu, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume)
    (Omega := slitUnitDiscOpens) (coe_slitUnitDiscOpens ▸ contDiffOn_slitJump) hv hg
  refine ⟨u, fun g K hug hgK ↦ not_lipschitzOnWith_slitJump K fun x hx y hy ↦ ?_⟩
  -- A representative continuous on `Ω` is `slitJump` itself on `Ω`.
  have hjg := hu.symm.trans hug
  rw [coe_slitUnitDiscOpens] at hjg
  have heq : EqOn slitJump g slitUnitDisc := Measure.eqOn_open_of_ae_eq hjg isOpen_slitUnitDisc
    contDiffOn_slitJump.continuousOn hgK.continuousOn
  rw [heq hx, heq hy]
  exact hgK hx hy

end TauCeti
