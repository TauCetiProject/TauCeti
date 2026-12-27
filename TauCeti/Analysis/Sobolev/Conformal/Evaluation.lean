/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.LocallyConstant

/-!
# Evaluation at finitely many points on the conformal Sobolev space

Let `U ⊆ ℝ × ℝ` be an open set with a weight `ρ` of bounded geometry and let `2 < p < ∞`, so that
every element of `W^{1,p}_0(U, V)` has a bounded continuous representative
(`TauCeti.ConformalSobolev.continuousValue`). For a finite family of points `z : κ → ℝ × ℝ`, this
file studies the evaluation map
`TauCeti.ConformalSobolev.pointEval p hρ z : W^{1,p}_0(U, V) → V^κ`, `ξ ↦ (ξ (z i))ᵢ`,
the linearization of the evaluation of maps at marked points.

* **Interpolation.** Every function on a finite subset of `U` is the restriction of a test section
  (`TauCeti.ConformalSobolev.exists_testSection_eqOn`).
* **The range.** For points of `U`, possibly with repetitions, the values of the evaluation map are
  exactly the tuples which agree at coinciding points
  (`TauCeti.ConformalSobolev.range_pointEval`): the range depends only on the partition of the
  index set according to equality of the points. For distinct points the evaluation map is onto
  (`TauCeti.ConformalSobolev.pointEval_surjective`).
* **Dependence on the point.** Near every point of `U` the elements of `W^{1,p}_0(U, V)` satisfy a
  Hölder estimate that is uniform on bounded sets
  (`TauCeti.ConformalSobolev.exists_forall_mem_ball_dist_continuousValue_le`), so the evaluation at
  a point of `U` depends continuously on the point in the operator norm
  (`TauCeti.ConformalSobolev.continuousOn_evalCLM_comp_continuousValue`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.4 (evaluation maps) and Appendix B.1 (Morrey's
  inequality).
-/

public section

noncomputable section

open Function MeasureTheory Metric Module Set
open scoped BoundedContinuousFunction ENNReal NNReal Manifold

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} {κ : Type*}

/-- **Interpolation by test sections.** Every function on a finite subset `Z` of an open set `U`
is the restriction of a test section in `U`. -/
theorem exists_testSection_eqOn (hU : IsOpen U) {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) (hZU : Z ⊆ U)
    (f : ℝ × ℝ → V) : ∃ ξ : testSection V U, EqOn ξ f Z := by
  obtain ⟨K, hK, hZK, hKU⟩ := exists_compact_between hZ.isCompact hU hZU
  -- A smooth function equal to `f` on `Z` and to `0` off the interior of the compact set `K ⊆ U`.
  obtain ⟨ψ, hψ0, hψ⟩ := exists_contMDiffMap_eventually_eq_of_finite 𝓘(ℝ, ℝ × ℝ) (n := 2) hZ
    isOpen_interior.isClosed_compl (disjoint_compl_left_iff_subset.2 hZK) f
  have hψK (x : ℝ × ℝ) (hx : x ∉ K) : ψ x = 0 :=
    hψ0.self_of_nhdsSet x fun h ↦ hx (interior_subset h)
  exact ⟨⟨ψ, mem_testSection_iff.2 ⟨ψ.contMDiff.contDiff, .intro hK hψK,
    (closure_minimal (support_subset_iff'.2 hψK) hK.isClosed).trans hKU⟩⟩,
    fun x hx ↦ (hψ x hx).self_of_nhds⟩

variable [CompleteSpace V] [Fact (1 ≤ p)]

variable (p) in
/-- **Evaluation at a family of points** on `W^{1,p}_0(U, V)`, for a weight `ρ` of bounded geometry
on `U` and `2 < p < ∞`: the continuous linear map sending `ξ` to the values of its continuous
representative at the points `z i`. For `p ≤ 2` it is `0`, as
`TauCeti.ConformalSobolev.continuousValue` is. -/
def pointEval (hρ : HasBoundedGeometry U ρ) (z : κ → ℝ × ℝ) : W1p V U ρ p →L[ℝ] (κ → V) :=
  ContinuousLinearMap.pi fun i ↦ (BoundedContinuousFunction.evalCLM ℝ (z i)).comp
    (continuousValue p hρ)

/-- The evaluation map takes the values of the continuous representative. -/
@[simp]
theorem pointEval_apply (hρ : HasBoundedGeometry U ρ) (z : κ → ℝ × ℝ) (ξ : W1p V U ρ p) (i : κ) :
    pointEval p hρ z ξ i = continuousValue p hρ ξ (z i) :=
  (rfl)

/-- On a test section the evaluation map takes the values of the section. -/
theorem pointEval_toW1p (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) (z : κ → ℝ × ℝ)
    (ξ : testSection V U) : pointEval p hρ z (toW1p p hρ.isWeight ξ) = (ξ : ℝ × ℝ → V) ∘ z := by
  ext i
  rw [pointEval_apply, coe_continuousValue_toW1p hρ hp hpt, comp_apply]

/-- **The range of the evaluation map.** For `2 < p < ∞` and a finite family of points of `U`,
possibly with repetitions, the values of the evaluation map on `W^{1,p}_0(U, V)` are exactly the
tuples of the form `(f (z i))ᵢ`, that is, those which agree at coinciding points (the tuples `a`
with `a.FactorsThrough z`). -/
theorem range_pointEval [Finite κ] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {z : κ → ℝ × ℝ} (hz : ∀ i, z i ∈ U) :
    (pointEval (V := V) p hρ z).range = (LinearMap.funLeft ℝ V z).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact ⟨continuousValue p hρ ξ, rfl⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨ξ, hξ⟩ := exists_testSection_eqOn hρ.isWeight.isOpen (finite_range z)
      (range_subset_iff.2 hz) f
    exact ⟨toW1p p hρ.isWeight ξ, (pointEval_toW1p hρ hp hpt z ξ).trans
      (funext fun i ↦ hξ (mem_range_self i))⟩

/-- **Evaluation at distinct points is onto.** For `2 < p < ∞` and finitely many distinct points
of `U`, the evaluation map on `W^{1,p}_0(U, V)` is onto `V^κ`. -/
theorem pointEval_surjective [Finite κ] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {z : κ → ℝ × ℝ} (hz : ∀ i, z i ∈ U) (hzi : Injective z) :
    Surjective (pointEval (V := V) p hρ z) :=
  LinearMap.range_eq_top.1 ((range_pointEval hρ hp hpt hz).trans
    (LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective ℝ V z hzi)))

/-! ### Dependence on the point -/

/-- **A local Hölder estimate.** For `2 < p < ∞` every point `z₀` of `U` has a ball about it on
which the continuous representatives of the elements `ξ` of `W^{1,p}_0(U, V)` are Hölder continuous
with exponent `1 - 2 / p` and constant `C ‖ξ‖`, where `C` does not depend on `ξ`. -/
theorem exists_forall_mem_ball_dist_continuousValue_le (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ∃ C : ℝ≥0, ∀ (ξ : W1p V U ρ p), ∀ z ∈ ball z₀ r, ∀ w ∈ ball z₀ r,
      dist (continuousValue p hρ ξ z) (continuousValue p hρ ξ w) ≤
        C * ‖ξ‖ * dist z w ^ (1 - 2 / p.toReal) := by
  lift p to ℝ≥0 using hpt
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp' : (finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by rw [hn]; exact_mod_cast hp
  -- On a compact ball in `U` the weight is bounded above and below.
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hρ.isWeight.isOpen.mem_nhds hz₀)
  obtain ⟨a, b, ha, hab⟩ :=
    hρ.isWeight.exists_pos_forall_le_and_le (isCompact_closedBall z₀ R) hRU
  -- Morrey's inequality on the ball about the midpoint, with a constant depending only on `p`.
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ {ξ : ℝ × ℝ → V} {z w : ℝ × ℝ} {N : ℝ≥0}, ContDiff ℝ 1 ξ →
      eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖)) ≤ N →
        dist (ξ z) (ξ w) ≤ A * N * dist z w ^ (1 - finrank ℝ (ℝ × ℝ) / (p : ℝ)) :=
    ⟨_, fun hξ hN ↦ dist_le_of_contDiffOn_ball_midpoint_of_finrank_lt hξ.contDiffOn hp' hN⟩
  set D : ℝ≥0∞ := ENNReal.ofReal (2 * √b) * ENNReal.ofReal a⁻¹ ^ (1 / (p : ℝ≥0∞)).toReal
  have hD : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  refine ⟨R / 3, by positivity, A.toNNReal * D.toNNReal, fun ξ z hz w hw ↦ ?_⟩
  induction ξ using W1p_induction p hρ.isWeight with
  | hP =>
    refine isClosed_le ?_ (by fun_prop)
    exact (((BoundedContinuousFunction.evalCLM ℝ z).comp (continuousValue p hρ)).continuous).dist
      ((BoundedContinuousFunction.evalCLM ℝ w).comp (continuousValue p hρ)).continuous
  | h ξ =>
    have hξ : ContDiff ℝ 1 (ξ : ℝ × ℝ → V) :=
      (mem_testSection_iff.1 ξ.property).1.of_le one_le_two
    have hzw : ‖z - w‖ < 2 * (R / 3) := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right z w z₀, mem_ball.1 hz, mem_ball.1 hw]
    have hsub : ball (midpoint ℝ z w) ‖z - w‖ ⊆ closedBall z₀ R := fun y hy ↦ by
      have hm := (convex_ball z₀ (R / 3)).midpoint_mem hz hw
      rw [mem_closedBall]
      linarith [dist_triangle y (midpoint ℝ z w) z₀, mem_ball.1 hy, mem_ball.1 hm]
    have hj := (memLp_orthonormalJet hρ.isWeight ξ.property (p : ℝ≥0∞)).eLpNorm_ne_top
    have hN : eLpNorm (fderiv ℝ (ξ : ℝ × ℝ → V)) p
        (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖)) ≤
          ((D * eLpNorm (orthonormalJet ρ (ξ : ℝ × ℝ → V)) p (areaMeasure U ρ)).toNNReal :
            ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hD hj), mul_assoc]
      exact eLpNorm_fderiv_volume_restrict_le_mul_eLpNorm_orthonormalJet hρ.isWeight hξ.contDiffOn
        measurableSet_ball (hsub.trans hRU) ha (fun y hy ↦ hab y (hsub hy)) ENNReal.coe_ne_top
    rw [coe_continuousValue_toW1p hρ hp ENNReal.coe_ne_top, norm_toW1p]
    refine (hA hξ hN).trans ?_
    rw [hn, ENNReal.toNNReal_mul]
    push_cast
    rw [ENNReal.coe_toReal, ← mul_assoc]
    gcongr
    exact Real.le_coe_toNNReal A

/-- **Evaluation at a point is norm-continuous in the point.** For `2 < p < ∞`, the evaluations
`ξ ↦ ξ z` of the continuous representatives of the elements of `W^{1,p}_0(U, V)`, as bounded linear
maps to `V`, depend continuously on `z ∈ U` in the operator norm. -/
theorem continuousOn_evalCLM_comp_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) :
    ContinuousOn (fun z : ℝ × ℝ ↦
      (BoundedContinuousFunction.evalCLM ℝ z : (ℝ × ℝ →ᵇ V) →L[ℝ] V).comp (continuousValue p hρ))
      U := fun z₀ hz₀ ↦ by
  obtain ⟨r, hr, C, hC⟩ := exists_forall_mem_ball_dist_continuousValue_le (V := V) hρ hp hpt hz₀
  have h2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
  have hα : 0 < 1 - 2 / p.toReal := sub_pos.2 ((div_lt_one (by linarith)).2 h2)
  refine (((HolderOnWith.of_dist_clm_apply_le (C := C) (α := (1 - 2 / p.toReal).toNNReal)
    fun z hz w hw ξ ↦ ?_).continuousOn (Real.toNNReal_pos.2 hα)).continuousAt
      (ball_mem_nhds z₀ hr)).continuousWithinAt
  simpa only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    Real.coe_toNNReal _ hα.le] using hC ξ z hz w hw

end TauCeti.ConformalSobolev
