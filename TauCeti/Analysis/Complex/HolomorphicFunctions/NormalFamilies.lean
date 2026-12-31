/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Analysis.Normed.Group.LocallyBounded
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Normal families: equicontinuity of a locally bounded family of holomorphic maps

A family of holomorphic maps on an open subset `U` of a proper complex normed space, such as `ℂ`
or `ℂⁿ`, that is *locally bounded* — uniformly bounded on every compact subset of `U` — is
automatically equicontinuous on `U` (`TauCeti.IsLocallyBoundedOn.equicontinuousOn`).  This is the
analytic heart of Montel's normal-families theorem: for a proper target, equicontinuity and the
pointwise norm bounds give relative compactness by the compact-open Arzelà–Ascoli theorem.  For a
complex normed space, properness is equivalent to finite-dimensionality.

The analytic input to equicontinuity is Mathlib's Schwarz lemma
`Complex.dist_le_div_mul_dist_of_mapsTo_ball`: a holomorphic map of a ball of radius `r` around `c`,
on any complex normed space, into the closed ball of radius `2 * C` around `f c` satisfies
`dist (f z) (f c) ≤ 2 * C / r * dist z c`.  A bound `C` on the norms gives exactly this mapping
property, and when `C` bounds the whole family on a compact ball the constant is uniform in the
family, which is equicontinuity at `c`.

The remaining estimates concern one complex variable.  They are stated for maps `ℂ → E` into a
complex normed space, because nothing in a Cauchy estimate uses the multiplicative structure of
the target: Mathlib's `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, their sole analytic
input, is itself `E`-valued.  The same estimate bounds the derivatives of a locally bounded family
on compact sets.  The Lipschitz bound with a constant depending only on the sup bound holds on every
complex normed space and is `TauCeti.norm_image_sub_le_of_forall_mem_ball_norm_le`.  Only
`TauCeti.IsLocallyBoundedOn.equicontinuousOn_deriv` needs `E` complete, and that is because it
differentiates twice.  Taking `E = ℂ` recovers the scalar statements.

Local boundedness and its general compact-open API are defined in
`TauCeti/Analysis/Normed/Group/LocallyBounded.lean`.

## Main results

* `TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le`: Cauchy's estimate at the centre of a
  closed ball from a sup bound on it.
* `TauCeti.norm_deriv_le_of_forall_mem_ball_norm_le`: Cauchy's estimate at the points of a smaller
  concentric ball.
* `TauCeti.norm_inv_smul_sub_inv_smul_le`: such a sup bound makes `z ↦ (w - z)⁻¹ • f z` Lipschitz
  near `y`, uniformly in poles `w` at a fixed positive distance.
* `TauCeti.IsLocallyBoundedOn.equicontinuousOn`: a locally bounded family of holomorphic
  maps on an open subset of a proper complex normed space is equicontinuous.  With
  `TauCeti.IsLocallyBoundedOn.exists_forall_norm_le`, this supplies the hypotheses of the
  compact-open Arzelà–Ascoli theorem when the target is proper.
* `TauCeti.IsLocallyBoundedOn.deriv` and `TauCeti.IsLocallyBoundedOn.equicontinuousOn_deriv`: the
  derivatives of a locally bounded family of holomorphic functions are again locally bounded, hence
  also equicontinuous.

## References

* Ahlfors, *Complex Analysis*, Ch. 5.
* Conway, *Functions of One Complex Variable I*, VII.
* The Montel equicontinuity argument in the Riemann mapping formalization
  [mathlib4#33505](https://github.com/leanprover-community/mathlib4/pull/33505).
-/

public section

namespace TauCeti

open Filter Metric Set Topology

variable {ι E : Type*} {U : Set ℂ} {f : ℂ → E}

section Estimates

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → ℂ → E}

/-- **Cauchy's estimate on a closed ball.** If `f` is holomorphic on an open set `U` containing
`closedBall c r` and `‖f‖ ≤ M` on that closed ball, then `‖deriv f c‖ ≤ M / r`.

This is Mathlib's `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` with its `DiffContOnCl`
hypothesis and its bound on the boundary circle both supplied from a sup bound on a closed ball
inside the domain of holomorphy, which is the form the family estimates below consume. -/
theorem norm_deriv_le_of_forall_mem_closedBall_norm_le (hf : DifferentiableOn ℂ f U) {c : ℂ}
    {r M : ℝ} (hr : 0 < r) (hsub : closedBall c r ⊆ U)
    (hM : ∀ w ∈ closedBall c r, ‖f w‖ ≤ M) : ‖deriv f c‖ ≤ M / r := by
  have hd := hf.diffContOnCl_ball hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd fun w hw =>
    hM w (sphere_subset_closedBall hw)

/-- **Cauchy's estimate on a smaller concentric ball.** If `f` is holomorphic on `ball c r` and
`‖f‖ ≤ M` there, then `‖deriv f z‖ ≤ M / (r - s)` for every `z ∈ ball c s`, `s < r`. -/
theorem norm_deriv_le_of_forall_mem_ball_norm_le {c : ℂ} {r s M : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) (hsr : s < r) (hM : ∀ w ∈ ball c r, ‖f w‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball c s) : ‖deriv f z‖ ≤ M / (r - s) := by
  have hsub : closedBall z (r - s) ⊆ ball c r :=
    closedBall_subset_ball' (by linarith [mem_ball.1 hz])
  exact norm_deriv_le_of_forall_mem_closedBall_norm_le hf (sub_pos.2 hsr) hsub
    fun w hw ↦ hM w (hsub hw)

/-- **A Lipschitz bound for the Cauchy kernel against a holomorphic function.** If `f` is
holomorphic on a set `U ⊇ closedBall y (2 * r)` and `‖f‖ ≤ M` there, and `w` is at distance at
least `d > 0` from `x ∈ ball y r` and from `y`, then the values of `z ↦ (w - z)⁻¹ • f z` at `x` and
`y` differ by at most `M * (r⁻¹ * d⁻¹ + (d ^ 2)⁻¹) * dist x y`.

The constant depends only on `M`, `r` and `d`, so the bound is uniform over a bounded family of
holomorphic functions and over poles `w` kept at distance `d`. -/
theorem norm_inv_smul_sub_inv_smul_le (hf : DifferentiableOn ℂ f U) {y : ℂ}
    {r M : ℝ} (hr : 0 < r) (hsub : closedBall y (2 * r) ⊆ U)
    (hM : ∀ z ∈ closedBall y (2 * r), ‖f z‖ ≤ M) {d : ℝ} (hd : 0 < d) {w x : ℂ}
    (hxy : dist x y < r) (hwx : d ≤ ‖w - x‖) (hwy : d ≤ ‖w - y‖) :
    ‖(w - x)⁻¹ • f x - (w - y)⁻¹ • f y‖ ≤ M * (r⁻¹ * d⁻¹ + (d ^ 2)⁻¹) * dist x y := by
  have hx0 : w - x ≠ 0 := norm_pos_iff.1 (hd.trans_le hwx)
  have hy0 : w - y ≠ 0 := norm_pos_iff.1 (hd.trans_le hwy)
  have hfy : ‖f y‖ ≤ M := hM y (mem_closedBall_self (by positivity))
  -- Cauchy's estimate makes `f` `M / r`-Lipschitz on `ball y r`.
  have hlip : dist (f x) (f y) ≤ M / r * dist x y := by
    have h := norm_image_sub_le_of_forall_mem_ball_norm_le (r := r)
      (hf.mono (ball_subset_closedBall.trans hsub)) (by linarith)
      (fun z hz ↦ hM z (ball_subset_closedBall hz)) (mem_closedBall.2 hxy.le)
      (mem_closedBall_self hr.le)
    rwa [show 2 * r - r = r by ring, ← dist_eq_norm, ← dist_eq_norm] at h
  have hsplit : (w - x)⁻¹ • f x - (w - y)⁻¹ • f y =
      (w - x)⁻¹ • (f x - f y) + ((x - y) * ((w - x)⁻¹ * (w - y)⁻¹)) • f y := by
    have hinv : (w - x)⁻¹ - (w - y)⁻¹ = (x - y) * ((w - x)⁻¹ * (w - y)⁻¹) := by
      field_simp
      ring
    rw [← hinv, smul_sub, sub_smul]
    abel
  have hxi : ‖(w - x)⁻¹‖ ≤ d⁻¹ := by rw [norm_inv]; exact inv_anti₀ hd hwx
  have hyi : ‖(w - y)⁻¹‖ ≤ d⁻¹ := by rw [norm_inv]; exact inv_anti₀ hd hwy
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_mul, ← dist_eq_norm]
  calc _ ≤ d⁻¹ * (M / r * dist x y) + dist x y * (d⁻¹ * d⁻¹) * M := by
        gcongr
    _ = M * (r⁻¹ * d⁻¹ + (d ^ 2)⁻¹) * dist x y := by ring

/-- **The derivatives of a locally bounded family of holomorphic functions are locally bounded.**

On a compact `K ⊆ U` choose `δ > 0` with `cthickening δ K ⊆ U`; a bound `C` for the family on that
compact thickening bounds each derivative on `K` by `C / δ`, by Cauchy's estimate on
`closedBall z δ` for `z ∈ K`. -/
theorem IsLocallyBoundedOn.deriv (hb : IsLocallyBoundedOn F U) (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) :
    IsLocallyBoundedOn (fun i => _root_.deriv (F i)) U := by
  refine isLocallyBoundedOn_def.mpr fun K hKU hK => ?_
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, hC⟩ := isLocallyBoundedOn_def.mp hb _ hδU hK.cthickening
  refine ⟨C / δ, fun i z hz => ?_⟩
  have hsub : closedBall z δ ⊆ cthickening δ K := closedBall_subset_cthickening hz δ
  exact norm_deriv_le_of_forall_mem_closedBall_norm_le (hF i) hδ (hsub.trans hδU)
    fun w hw => hC i w (hsub hw)

end Estimates

section Equicontinuity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **The equicontinuity half of Montel's theorem.** A locally bounded family of holomorphic maps
on an open subset `U` of a proper complex normed space `V`, such as `ℂ` or `ℂⁿ`, is equicontinuous
on `U`.

For a complex normed space, properness is equivalent to finite-dimensionality. Around a point
`z₀ ∈ U`, local boundedness gives one constant `C` bounding the whole family on a closed ball
`closedBall z₀ r ⊆ U`, and the Schwarz lemma then bounds `dist (F i z) (F i z₀)` by
`2 * C / r * dist z z₀` on the open ball, uniformly in `i`. -/
theorem IsLocallyBoundedOn.equicontinuousOn [ProperSpace V] {U : Set V} {F : ι → V → E}
    (hb : IsLocallyBoundedOn F U) (hU : IsOpen U) (hF : ∀ i, DifferentiableOn ℂ (F i) U) :
    EquicontinuousOn F U := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ U
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hr : 0 < R / 2 := half_pos hR
  have hsub : closedBall z₀ (R / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
  obtain ⟨C, hC⟩ := isLocallyBoundedOn_def.mp hb _ hsub (isCompact_closedBall z₀ (R / 2))
  refine Metric.equicontinuousAt_of_continuity_modulus (fun z => 2 * C / (R / 2) * dist z z₀) ?_
    F ?_
  · have hcont : Continuous fun z : V => 2 * C / (R / 2) * dist z z₀ :=
      continuous_const.mul (continuous_id.dist continuous_const)
    simpa using hcont.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ hr] with z hz i
    rw [dist_comm]
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((hF i).mono (ball_subset_closedBall.trans hsub))
      (mapsTo_closedBall_of_forall_norm_le (fun y hy => hC i y (ball_subset_closedBall hy))
        (mem_ball_self hr)) hz

end Equicontinuity

section Derivatives

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → ℂ → E}

/-- The derivatives of a locally bounded family of holomorphic functions are equicontinuous.

The result follows by applying the preceding equicontinuity theorem to the locally bounded
derivative family.  This is the one statement in this file that needs `E` complete, because
that theorem asks the derivatives themselves to be holomorphic, and holomorphy of `deriv f`
(`DifferentiableOn.deriv`) rests on the Cauchy integral formula. -/
theorem IsLocallyBoundedOn.equicontinuousOn_deriv [CompleteSpace E]
    (hb : IsLocallyBoundedOn F U) (hU : IsOpen U) (hF : ∀ i, DifferentiableOn ℂ (F i) U) :
    EquicontinuousOn (fun i => _root_.deriv (F i)) U :=
  (hb.deriv hU hF).equicontinuousOn hU fun i => (hF i).deriv hU

end Derivatives

end TauCeti
