/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.ODE.CenterEquation.LinearizedOperator
public import TauCeti.Analysis.ODE.CenterEquation.ReversedEnd
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.ODE.TrajectoryOperator.HalfLine
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.InnerProductSpace.PointSpectrum.Kernel
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.ODE.CenterEquation.Index
import TauCeti.Analysis.ODE.CenterEquation.TailEstimateDirection
import TauCeti.Analysis.ODE.DysonSeries.Reflection

/-!
# The linearized operator at a degenerate end at `-∞`

Let `u` be a trajectory of a gradient flow with nonvanishing velocity `v = u_s`, and let `B` be the
smooth family of symmetric operators with `v' + B v = 0` along it, the Hessians. The files
`TauCeti.Analysis.ODE.CenterEquation.SemiFredholm` and `TauCeti.Analysis.ODE.CenterEquation.Index`
treat the linearized operator `∂_s + B : W_u → L_u` of a trajectory which converges to a degenerate
critical point at `+∞`. This file treats a trajectory which emanates from a degenerate critical
point, in the reversed coordinate `s ↦ -s` of `TauCeti.Analysis.ODE.CenterEquation.ReversedEnd`.

* **The reversed coordinate.** The reflections `R` of `W_u` and `L_u` conjugate `∂_s + B` to minus
  `∂_s + B'`, for the reflected weight data and the reflected family `B' s = -B (-s)`:
  `(∂_s + B') (R x) = -R ((∂_s + B) x)`
  (`TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`). This holds for any slowly
  varying weight data. So the two operators have corresponding kernels and ranges, and one is
  Fredholm exactly when the other is, with the same index.
* **A fold end at `-∞`.** Suppose that `B` tends at `-∞` to an operator `B₀` whose kernel is the
  line of the limiting direction of the velocity, with `‖v‖ = Θ(s⁻²)` and `v' = O(|s|⁻³)`, and at
  `+∞` to an injective operator `B₁`. The reversed velocity `s ↦ v (-s)` solves the equation of the
  family `B'`, which has a nondegenerate end with limit `-B₁` at `-∞` and a fold end with limit
  `-B₀` at `+∞`. So `∂_s + B : W_u → L_u`, for the weight data
  `TauCeti.DegenerateEndWeight.ofVelocityAtBot`, is Fredholm for `1 < q < ∞`, of index

  `ind (∂_s + B) = n⁻(-B₁) - n⁻(-B₀) = (n⁻(B₀) + 1) - n⁻(B₁)`,

  where `n⁻` counts negative eigenvalues with multiplicity. A degenerate critical point thus
  contributes its upper Morse index `n⁻(B₀) + 1` at `-∞`, and its lower Morse index `n⁻(B₀)` at `+∞`
  (`TauCeti.DegenerateEndWeight.index_linearizedCLM_ofVelocity`).

## Main results

* `TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`: the linearized operator in the
  reversed coordinate.
* `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_reflect_iff`,
  `TauCeti.DegenerateEndWeight.index_linearizedCLM_reflect`: the Fredholm property and the index are
  unchanged.
* `TauCeti.DegenerateEndWeight.linearizedCLM_toWeightedSobolev_ofVelocityAtBot`: along a degenerate
  end at `-∞`, the linearized operator is `ξ ↦ ξ' + B ξ` on test functions.
* `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityAtBot`: it is Fredholm at a fold
  end.
* `TauCeti.DegenerateEndWeight.map_evalCLM_ker_linearizedCLM_ofVelocityAtBot`,
  `TauCeti.DegenerateEndWeight.finrank_ker_linearizedCLM_ofVelocityAtBot`: its kernel is
  identified with the space of square integrable solutions, by evaluation at `0`.
* `TauCeti.DegenerateEndWeight.toWeightedLp_mem_range_linearizedCLM_ofVelocityAtBot_iff`: the test
  functions in its range.
* `TauCeti.DegenerateEndWeight.index_linearizedCLM_ofVelocityAtBot`: its index.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and *II*, arXiv:math/0505013 (degenerate ends at birth–death
  points).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff Topology

namespace TauCeti

namespace DegenerateEndWeight

/-! ### The linearized operator in the reversed coordinate -/

section Reflect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (w : DegenerateEndWeight E) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **Sections in the reversed coordinate.** The section of the reflection of an element `x` of
`W_u` is `s ↦ x(-s)`. -/
@[simp]
theorem evalCLM_reflectWeightedSobolev (s : ℝ) (x : w.weightedSobolev q) :
    w.reflect.evalCLM q s (w.reflectWeightedSobolev q x) = w.evalCLM q (-s) x := by
  refine congrFun ((w.denseRange_toWeightedSobolev q).equalizer
    ((w.reflect.evalCLM q s).continuous.comp (w.reflectWeightedSobolev q).continuous)
    (w.evalCLM q (-s)).continuous (funext fun ξ ↦ ?_)) x
  simp

variable {w q} {B B' : ℝ → E →L[ℝ] E} {K : ℝ}

/-- **The linearized operator in the reversed coordinate.** Let the weight data `w` vary slowly, and
let `B` be bounded with small composite with the operator family of `w`, as in
`TauCeti.DegenerateEndWeight.linearizedCLM_toWeightedSobolev`. For the reflected family
`B' s = -B (-s)`, the reflections `R` of `W_u` and `L_u` conjugate `∂_s + B` to minus `∂_s + B'`:
`(∂_s + B') (R x) = -R ((∂_s + B) x)`. -/
theorem linearizedCLM_reflectWeightedSobolev (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) (x : w.weightedSobolev q) :
    w.reflect.linearizedCLM q hB' (w.reflectWeightedSobolev q x) =
      -w.reflectWeightedLp q (w.linearizedCLM q hB x) := by
  have hBK' (s : ℝ) : ‖B' s‖ ≤ K := by simpa only [hBB', norm_neg] using hBK (-s)
  have hPB' (s : ℝ) : w.reflect.weight s * ‖w.reflect.proj s ∘L B' s‖ ≤
      K * √(w.reflect.weight s) := by
    simpa only [reflect_weight, reflect_proj, hBB', ContinuousLinearMap.comp_neg, norm_neg]
      using hPB (-s)
  refine congrFun ((w.denseRange_toWeightedSobolev q).equalizer
    ((w.reflect.linearizedCLM q hB').continuous.comp (w.reflectWeightedSobolev q).continuous)
    ((w.reflectWeightedLp q).continuous.comp (w.linearizedCLM q hB).continuous).neg
    (funext fun ξ ↦ ?_)) x
  simp only [Function.comp_apply, Pi.neg_apply]
  rw [reflectWeightedSobolev_toWeightedSobolev, w.reflect.linearizedCLM_toWeightedSobolev q hB'
    (w.abs_deriv_sqrt_reflect_weight_le hρ) (w.reflect_weight_mul_norm_deriv_proj_le hP) hBK' hPB',
    w.linearizedCLM_toWeightedSobolev q hB hρ hP hBK hPB, reflectWeightedLp_toWeightedLp, ← map_neg]
  congr 1
  ext s
  simp [hBB', add_comm]

/-- The conjugation of `TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev` as an
equality of operators. -/
private theorem linearizedCLM_reflect_comp (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    (((w.reflectWeightedLp q).trans (LinearIsometryEquiv.neg ℝ)).toContinuousLinearEquiv :
        w.weightedLp q →L[ℝ] w.reflect.weightedLp q) ∘L w.linearizedCLM q hB =
      w.reflect.linearizedCLM q hB' ∘L ((w.reflectWeightedSobolev q).toContinuousLinearEquiv :
        w.weightedSobolev q →L[ℝ] w.reflect.weightedSobolev q) :=
  ContinuousLinearMap.ext fun x ↦
    (linearizedCLM_reflectWeightedSobolev hB hB' hBB' hρ hP hBK hPB x).symm

/-- **The linearized operator is Fredholm if and only if it is so in the reversed coordinate.** The
hypotheses are those of `TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`. -/
theorem isFredholm_linearizedCLM_reflect_iff (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    (w.reflect.linearizedCLM q hB').IsFredholm ↔ (w.linearizedCLM q hB).IsFredholm :=
  (ContinuousLinearMap.isFredholm_iff_of_comp_eq _ _
    (linearizedCLM_reflect_comp hB hB' hBB' hρ hP hBK hPB)).symm

/-- **The index of the linearized operator is unchanged in the reversed coordinate.** The hypotheses
are those of `TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`. -/
theorem index_linearizedCLM_reflect (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    (w.reflect.linearizedCLM q hB').index = (w.linearizedCLM q hB).index := by
  have h := congrArg (fun T : w.weightedSobolev q →L[ℝ] w.reflect.weightedLp q ↦
    (T : w.weightedSobolev q →ₗ[ℝ] w.reflect.weightedLp q).index)
    (linearizedCLM_reflect_comp hB hB' hBB' hρ hP hBK hPB)
  rw [ContinuousLinearMap.index_def, ContinuousLinearMap.index_def]
  exact ((LinearMap.index_comp_equiv (w.reflect.linearizedCLM q hB').toLinearMap
    (w.reflectWeightedSobolev q).toLinearEquiv).symm.trans h.symm).trans
      (LinearMap.index_equiv_comp (w.linearizedCLM q hB).toLinearMap
        ((w.reflectWeightedLp q).trans (LinearIsometryEquiv.neg ℝ)).toLinearEquiv)

/-- **The kernel of the linearized operator in the reversed coordinate** is the reflection of the
kernel. The hypotheses are those of
`TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`. -/
theorem reflectWeightedSobolev_mem_ker_linearizedCLM_reflect_iff (hB : ContDiff ℝ ∞ B)
    (hB' : ContDiff ℝ ∞ B') (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) {x : w.weightedSobolev q} :
    w.reflectWeightedSobolev q x ∈ (w.reflect.linearizedCLM q hB').ker ↔
      x ∈ (w.linearizedCLM q hB).ker := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe,
    linearizedCLM_reflectWeightedSobolev hB hB' hBB' hρ hP hBK hPB, neg_eq_zero,
    LinearIsometryEquiv.map_eq_zero_iff]

/-- **The range of the linearized operator in the reversed coordinate** is the reflection of the
range. The hypotheses are those of
`TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`. -/
theorem reflectWeightedLp_mem_range_linearizedCLM_reflect_iff (hB : ContDiff ℝ ∞ B)
    (hB' : ContDiff ℝ ∞ B') (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) {y : w.weightedLp q} :
    w.reflectWeightedLp q y ∈ (w.reflect.linearizedCLM q hB').range ↔
      y ∈ (w.linearizedCLM q hB).range := by
  have h := linearizedCLM_reflectWeightedSobolev (q := q) hB hB' hBB' hρ hP hBK hPB
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-(w.reflectWeightedSobolev q).symm x, (w.reflectWeightedLp q).injective ?_⟩
    have hx' := h ((w.reflectWeightedSobolev q).symm x)
    rw [LinearIsometryEquiv.apply_symm_apply] at hx'
    rw [ContinuousLinearMap.coe_coe, map_neg, map_neg, ← hx', ← hx, ContinuousLinearMap.coe_coe]
  · rintro ⟨x, rfl⟩
    exact ⟨w.reflectWeightedSobolev q (-x), by
      rw [ContinuousLinearMap.coe_coe, h, map_neg, map_neg, neg_neg, ContinuousLinearMap.coe_coe]⟩

/-- Evaluation at `0` has the same image on the kernels of the linearized operator and of its
reflection. The hypotheses are those of
`TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`. -/
theorem map_evalCLM_zero_ker_linearizedCLM_reflect (hB : ContDiff ℝ ∞ B)
    (hB' : ContDiff ℝ ∞ B') (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    (w.reflect.linearizedCLM q hB').ker.map
        (w.reflect.evalCLM q 0 : w.reflect.weightedSobolev q →ₗ[ℝ] E) =
      (w.linearizedCLM q hB).ker.map (w.evalCLM q 0 : w.weightedSobolev q →ₗ[ℝ] E) := by
  ext c
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
  rw [(w.reflectWeightedSobolev q).surjective.exists]
  simp only [reflectWeightedSobolev_mem_ker_linearizedCLM_reflect_iff hB hB' hBB' hρ hP hBK hPB,
    evalCLM_reflectWeightedSobolev, neg_zero]

/-- The kernel of the linearized operator has the same dimension in the reversed coordinate. The
hypotheses are those of `TauCeti.DegenerateEndWeight.linearizedCLM_reflectWeightedSobolev`. -/
theorem finrank_ker_linearizedCLM_reflect (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (hBB' : ∀ s, B' s = -B (-s))
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hPB : ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K * √(w.weight s)) :
    Module.finrank ℝ (w.reflect.linearizedCLM q hB').ker =
      Module.finrank ℝ (w.linearizedCLM q hB).ker := by
  have h : (w.linearizedCLM q hB).ker = (w.reflect.linearizedCLM q hB').ker.comap
      ((w.reflectWeightedSobolev q).toLinearEquiv : w.weightedSobolev q →ₗ[ℝ] _) :=
    Submodule.ext fun _ ↦ (reflectWeightedSobolev_mem_ker_linearizedCLM_reflect_iff hB hB' hBB' hρ
      hP hBK hPB).symm
  rw [h]
  exact ((w.reflectWeightedSobolev q).toLinearEquiv.ofSubmodule' _).finrank_eq.symm

end Reflect

/-! ### The index along a trajectory with a degenerate end at `-∞` -/

section OfVelocityAtBot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E} {c a K : ℝ}
  {e : E} {B : ℝ → E →L[ℝ] E} {B₀ B₁ : E →L[ℝ] E}

/-- The equation `v' + B v = 0` in the reversed coordinate: `s ↦ v (-s)` solves it for the family
`s ↦ -B (-s)`. -/
private theorem neg_comp_neg_apply (hBv : ∀ s, B s (v s) = -deriv v s) (s : ℝ) :
    (-B (-s)) (v (-s)) = -deriv (fun s ↦ v (-s)) s := by
  rw [neg_apply, hBv, deriv_comp_neg]

/-- The fold estimates at `-∞` are those of the reversed velocity at `+∞`. -/
private theorem isBigO_deriv_comp_neg_of_fold_atBot
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ((fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v (-s)‖) ∧
      deriv (fun s ↦ v (-s)) =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹ := by
  obtain ⟨h, h'⟩ := isBigO_comp_neg_of_fold_atBot hfold hfold'
  refine ⟨h, ?_⟩
  rw [show deriv (fun s ↦ v (-s)) = fun s ↦ -deriv v (-s) from
    funext fun s ↦ deriv_comp_neg (f := v) (x := s)]
  exact h'.neg_left

/-- The bounds of `TauCeti.DegenerateEndWeight.exists_bound_linearizedCLM_ofVelocity` for the
reversed velocity and the family `s ↦ -B (-s)`. -/
private theorem exists_bound_linearizedCLM_reversed (hv : ContDiff ℝ ∞ fun s ↦ v (-s))
    (hne : ∀ s, v (-s) ≠ 0) (hc : 0 < c) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    let w := ofVelocity (fun s ↦ v (-s)) c a hv hne hc
    ∃ K', (∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K' * √(w.weight s)) ∧
      (∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K' * √(w.weight s)) ∧ (∀ s, ‖-B (-s)‖ ≤ K') ∧
      ∀ s, w.weight s * ‖w.proj s ∘L (-B (-s))‖ ≤ K' * √(w.weight s) := by
  obtain ⟨hfold₁, hfold₁'⟩ := isBigO_deriv_comp_neg_of_fold_atBot hfold hfold'
  exact exists_bound_linearizedCLM_ofVelocity hv hne hc
    (fun s ↦ (norm_neg _).trans_le (hBK (-s))) (fun s ↦ (hB (-s)).neg) (neg_comp_neg_apply hBv)
    hfold₁ hfold₁'

/-- **The bounds for the linearized operator along a degenerate end at `-∞`.** Let the velocity
`v = u_s` of a trajectory be smooth and never vanish, with the fold estimates `s⁻² = O(‖v s‖)` and
`v' = O(|s|⁻³)` at `-∞`, and let `B` be a bounded family of symmetric operators that the velocity
solves, `v' + B v = 0`. Then the weight data `TauCeti.DegenerateEndWeight.ofVelocityAtBot` varies
slowly, `B` is bounded and its longitudinal part is small, all with one constant. These are the
hypotheses of the general statements on `TauCeti.DegenerateEndWeight.linearizedCLM`. -/
theorem exists_bound_linearizedCLM_ofVelocityAtBot (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    let w := ofVelocityAtBot v c a hv hne hc
    ∃ K', (∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K' * √(w.weight s)) ∧
      (∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K' * √(w.weight s)) ∧ (∀ s, ‖B s‖ ≤ K') ∧
      ∀ s, w.weight s * ‖w.proj s ∘L B s‖ ≤ K' * √(w.weight s) := by
  rw [ofVelocityAtBot_def]
  obtain ⟨K', hρ, hP, hBK', hPB⟩ := exists_bound_linearizedCLM_reversed (a := a)
    (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc hBK hB hBv hfold hfold'
  refine ⟨K', abs_deriv_sqrt_reflect_weight_le _ hρ, reflect_weight_mul_norm_deriv_proj_le _ hP,
    fun s ↦ by simpa using hBK' (-s), fun s ↦ ?_⟩
  simpa only [reflect_weight, reflect_proj, neg_neg, ContinuousLinearMap.comp_neg, norm_neg]
    using hPB (-s)

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The linearized operator `∂_s + B : W_u → L_u` on test functions along a degenerate end at
`-∞`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.exists_bound_linearizedCLM_ofVelocityAtBot`, the operator
`TauCeti.DegenerateEndWeight.linearizedCLM` is `ξ ↦ ξ' + B ξ` on test functions. -/
theorem linearizedCLM_toWeightedSobolev_ofVelocityAtBot [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (hBs : ContDiff ℝ ∞ B) (hBK : ∀ s, ‖B s‖ ≤ K)
    (hB : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric) (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    (ofVelocityAtBot v c a hv hne hc).linearizedCLM q hBs
        ((ofVelocityAtBot v c a hv hne hc).toWeightedSobolev q ξ) =
      (ofVelocityAtBot v c a hv hne hc).toWeightedLp q
        (∂_{(1 : ℝ)} ξ + TestFunction.bilinLeftCLM (ContinuousLinearMap.apply ℝ E) hBs ξ) := by
  obtain ⟨K', hρ, hP, hBK', hPB⟩ :=
    exists_bound_linearizedCLM_ofVelocityAtBot (a := a) hv hne hc hBK hB hBv hfold hfold'
  exact (ofVelocityAtBot v c a hv hne hc).linearizedCLM_toWeightedSobolev q hBs hρ hP hBK' hPB ξ

/-- **The two ends in the reversed coordinate.** A trajectory with a fold end at `-∞` and a
nondegenerate end at `+∞` becomes one with a nondegenerate end at `-∞` and a fold end at `+∞`, for
the family `s ↦ -B (-s)`, whose limits are `-B₁` and `-B₀`. -/
private theorem reversed_ends (hv : ContDiff ℝ ∞ fun s ↦ v (-s)) (hne : ∀ s, v (-s) ≠ 0)
    (hc : 0 < c) (hB : Continuous B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (htop : Tendsto B atTop (𝓝 B₁)) (hinj : Function.Injective B₁) :
    let w := ofVelocity (fun s ↦ v (-s)) c a hv hne hc
    (∃ K, (∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s)) ∧
      (∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) ∧ (∀ s, ‖-B (-s)‖ ≤ K) ∧
      ∀ s, w.weight s * ‖w.proj s ∘L (-B (-s))‖ ≤ K * √(w.weight s)) ∧
    (∀ s, ((-B (-s) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) ∧
    (∀ s, (-B (-s)) (v (-s)) = -deriv (fun s ↦ v (-s)) s) ∧
    (fun s ↦ ‖v (-s)‖) =Θ[atTop] (fun s : ℝ ↦ (s ^ 2)⁻¹) ∧
    deriv (fun s ↦ v (-s)) =O[atTop] (fun s : ℝ ↦ (s ^ 3)⁻¹) ∧
    Tendsto (fun s ↦ ‖v (-s)‖⁻¹ • v (-s)) atTop (𝓝 e) ∧
    Tendsto (fun s ↦ -B (-s)) atTop (𝓝 (-B₀)) ∧ (-B₀).ker ≤ ℝ ∙ e ∧
    Tendsto (fun s ↦ -B (-s)) atBot (𝓝 (-B₁)) ∧ Function.Injective (-B₁) := by
  obtain ⟨K, hBK⟩ := hB.exists_forall_norm_le_of_tendsto hbot htop
  refine ⟨exists_bound_linearizedCLM_reversed hv hne hc hBK hBsymm hBv hfold.2 hfold',
    fun s ↦ (hBsymm (-s)).neg, neg_comp_neg_apply hBv, ?_,
    (isBigO_deriv_comp_neg_of_fold_atBot hfold.2 hfold').2, he.comp tendsto_neg_atTop_atBot,
    (hbot.comp tendsto_neg_atTop_atBot).neg, fun x hx ↦ hker ?_,
    (htop.comp tendsto_neg_atBot_atTop).neg, neg_injective.comp hinj⟩
  · exact ⟨by simpa [Function.comp_def] using hfold.1.comp_tendsto tendsto_neg_atTop_atBot,
      by simpa [Function.comp_def] using hfold.2.comp_tendsto tendsto_neg_atTop_atBot⟩
  · simpa using hx

variable {q} [FiniteDimensional ℝ E]

/-- **The linearized operator at a fold end at `-∞` is Fredholm.** Let `u` be a trajectory in a
finite-dimensional space with nonvanishing velocity `v`, emanating from a fold end at `-∞` and
tending to a nondegenerate end at `+∞`: the symmetric operators `B s` with `v' + B v = 0` have a
limit `B₀` at `-∞` whose kernel is the line of the limiting direction `e` of `v`, where
`‖v‖ = Θ(s⁻²)` and `v' = O(|s|⁻³)`, and an injective limit `B₁` at `+∞`. Then
`∂_s + B : W_u → L_u` is Fredholm for `1 < q < ∞`. -/
theorem isFredholm_linearizedCLM_ofVelocityAtBot (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (htop : Tendsto B atTop (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocityAtBot v c a hv hne hc).linearizedCLM q hB).IsFredholm := by
  have := FiniteDimensional.completeSpace ℝ E
  have hB' : ContDiff ℝ ∞ fun s ↦ -B (-s) := (hB.comp contDiff_neg).neg
  obtain ⟨⟨K, hρ, hP, hBK, hPB⟩, hBsymm', hBv', hfold₁, hfold₁', he', hbot', hker', htop', hinj'⟩ :=
    reversed_ends (a := a) (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc hB.continuous hBsymm hBv
      hfold hfold' he hbot hker htop hinj
  rw [ofVelocityAtBot_def,
    isFredholm_linearizedCLM_reflect_iff hB' hB (fun s ↦ by simp) hρ hP hBK hPB]
  exact isFredholm_linearizedCLM_ofVelocity _ _ hc hB' hBsymm' hBv' hfold₁
    hfold₁' he' hbot' hker' htop' hinj' hq hq'

/-- **The kernel of the linearized operator at a fold end at `-∞`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityAtBot`, evaluation at `0` maps the
kernel of `∂_s + B : W_u → L_u` onto the space of initial values of the square integrable solutions
of `x' + B x = 0` on the line, injectively by `TauCeti.DegenerateEndWeight.injOn_evalCLM_ker`. -/
theorem map_evalCLM_ker_linearizedCLM_ofVelocityAtBot (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (htop : Tendsto B atTop (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocityAtBot v c a hv hne hc).linearizedCLM q hB).ker.map
        ((ofVelocityAtBot v c a hv hne hc).evalCLM q 0 :
          (ofVelocityAtBot v c a hv hne hc).weightedSobolev q →ₗ[ℝ] E) =
      squareIntegrableSolutions B := by
  have := FiniteDimensional.completeSpace ℝ E
  have hB' : ContDiff ℝ ∞ fun s ↦ -B (-s) := (hB.comp contDiff_neg).neg
  obtain ⟨⟨K, hρ, hP, hBK, hPB⟩, hBsymm', hBv', hfold₁, hfold₁', he', hbot', hker', htop', hinj'⟩ :=
    reversed_ends (a := a) (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc hB.continuous hBsymm hBv
      hfold hfold' he hbot hker htop hinj
  rw [ofVelocityAtBot_def,
    map_evalCLM_zero_ker_linearizedCLM_reflect hB' hB (fun s ↦ by simp) hρ hP hBK hPB,
    ← squareIntegrableSolutions_neg_comp_neg B]
  exact map_evalCLM_ker_linearizedCLM_ofVelocity _ _ hc hB' hBsymm' hBv' hfold₁
    hfold₁' he' hbot' hker' htop' hinj' hq hq'

/-- **The dimension of the kernel of the linearized operator at a fold end at `-∞`.** Under the
hypotheses of `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityAtBot`, the kernel of
`∂_s + B : W_u → L_u` has the dimension of the space of square integrable solutions of
`x' + B x = 0` on the line. -/
theorem finrank_ker_linearizedCLM_ofVelocityAtBot (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (htop : Tendsto B atTop (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    Module.finrank ℝ ((ofVelocityAtBot v c a hv hne hc).linearizedCLM q hB).ker =
      Module.finrank ℝ (squareIntegrableSolutions B) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hB' : ContDiff ℝ ∞ fun s ↦ -B (-s) := (hB.comp contDiff_neg).neg
  obtain ⟨⟨K, hρ, hP, hBK, hPB⟩, hBsymm', hBv', hfold₁, hfold₁', he', hbot', hker', htop', hinj'⟩ :=
    reversed_ends (a := a) (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc hB.continuous hBsymm hBv
      hfold hfold' he hbot hker htop hinj
  rw [ofVelocityAtBot_def,
    finrank_ker_linearizedCLM_reflect hB' hB (fun s ↦ by simp) hρ hP hBK hPB,
    ← squareIntegrableSolutions_neg_comp_neg B]
  exact finrank_ker_linearizedCLM_ofVelocity _ _ hc hB' hBsymm' hBv' hfold₁ hfold₁' he' hbot'
    hker' htop' hinj' hq hq'

/-- **The range of the linearized operator at a fold end at `-∞`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityAtBot`, a test function `η` lies in
the range of `∂_s + B : W_u → L_u` if and only if `∫ Ψ η`, for the inverse `Ψ` of the propagator of
`x' + B x = 0`, is the sum of an initial value of a solution square integrable on `(-∞, 0)` and of
one square integrable on `(0, ∞)`. -/
theorem toWeightedLp_mem_range_linearizedCLM_ofVelocityAtBot_iff
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (htop : Tendsto B atTop (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤)
    (η : 𝓓((⊤ : Opens ℝ), E)) :
    haveI := FiniteDimensional.completeSpace ℝ E
    (ofVelocityAtBot v c a hv hne hc).toWeightedLp q η ∈
        ((ofVelocityAtBot v c a hv hne hc).linearizedCLM q hB).range ↔
      ∫ s, dysonSeries B s (η s) ∈
        squareIntegrableSolutionsOn B (Iio 0) ⊔ squareIntegrableSolutionsOn B (Ioi 0) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hB' : ContDiff ℝ ∞ fun s ↦ -B (-s) := (hB.comp contDiff_neg).neg
  obtain ⟨⟨K, hρ, hP, hBK, hPB⟩, hBsymm', hBv', hfold₁, hfold₁', he', hbot', hker', htop', hinj'⟩ :=
    reversed_ends (a := a) (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc hB.continuous hBsymm hBv
      hfold hfold' he hbot hker htop hinj
  have hIio : squareIntegrableSolutionsOn (fun s ↦ -B (-s)) (Iio 0) =
      squareIntegrableSolutionsOn B (Ioi 0) := by
    simpa using squareIntegrableSolutionsOn_Iio_eq_Ioi fun s ↦ -B (-s)
  rw [ofVelocityAtBot_def, ← LinearIsometryEquiv.apply_symm_apply (reflectWeightedLp q _)
      (toWeightedLp _ q η), reflectWeightedLp_symm_toWeightedLp,
    reflectWeightedLp_mem_range_linearizedCLM_reflect_iff hB' hB (fun s ↦ by simp) hρ hP hBK hPB,
    toWeightedLp_mem_range_linearizedCLM_ofVelocity_iff _ _ hc hB' hBsymm' hBv'
      hfold₁ hfold₁' he' hbot' hker' htop' hinj' hq hq', hIio, sup_comm,
    ← squareIntegrableSolutionsOn_Iio_eq_Ioi B, ← integral_neg_eq_self]
  simp [dysonSeries_neg_comp_neg hB.continuous]

/-- **The index of the linearized operator at a fold end at `-∞`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocityAtBot`, the index of
`∂_s + B : W_u → L_u` is the number of negative eigenvalues of the limit `B₀` at the fold end, plus
one, minus the number of negative eigenvalues of the limit `B₁` at the nondegenerate end, both
counted with multiplicity. The zero eigenvalue of `B₀` is counted as negative: this is the index of
a path of operators from `B₀ - ε` to `B₁`, for small `ε > 0`. At a fold end at `+∞` it is not
counted (`TauCeti.DegenerateEndWeight.index_linearizedCLM_ofVelocity`). -/
theorem index_linearizedCLM_ofVelocityAtBot (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atBot] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atBot (𝓝 e))
    (hbot : Tendsto B atBot (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (htop : Tendsto B atTop (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocityAtBot v c a hv hne hc).linearizedCLM q hB).index =
      (Module.finrank ℝ (Module.End.pointSpectralSubspace (B₀ : E →ₗ[ℝ] E) (Iio 0)) : ℤ) + 1 -
        Module.finrank ℝ (Module.End.pointSpectralSubspace (B₁ : E →ₗ[ℝ] E) (Iio 0)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hB' : ContDiff ℝ ∞ fun s ↦ -B (-s) := (hB.comp contDiff_neg).neg
  obtain ⟨⟨K, hρ, hP, hBK, hPB⟩, hBsymm', hBv', hfold₁, hfold₁', he', hbot', hker', htop', hinj'⟩ :=
    reversed_ends (a := a) (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc hB.continuous hBsymm hBv
      hfold hfold' he hbot hker htop hinj
  rw [ofVelocityAtBot_def,
    index_linearizedCLM_reflect hB' hB (fun s ↦ by simp) hρ hP hBK hPB,
    index_linearizedCLM_ofVelocity _ _ hc hB' hBsymm' hBv' hfold₁
      hfold₁' he' hbot' hker' htop' hinj' hq hq', ContinuousLinearMap.toLinearMap_neg,
    ContinuousLinearMap.toLinearMap_neg, Module.End.pointSpectralSubspace_neg,
    Module.End.pointSpectralSubspace_neg, Set.neg_Iio, neg_zero]
  -- the positive eigenvalues are the ones that are neither negative nor zero
  have hB₀ : (B₀ : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto hbot (.of_forall hBsymm)
  have hB₁ : (B₁ : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto htop (.of_forall hBsymm)
  have hk : Module.finrank ℝ (LinearMap.ker (B₀ : E →ₗ[ℝ] E)) = 1 := by
    rw [← LinearMap.ker_neg, ← ContinuousLinearMap.toLinearMap_neg]
    exact finrank_ker_eq_one_of_tendsto_inv_norm_smul (.of_forall fun s ↦ hne (-s))
      (.of_forall fun s ↦ by rw [hBv', neg_neg])
      ((isBigO_norm_div_norm_inv hfold₁.2 hfold₁').trans_tendsto tendsto_inv_atTop_zero) hbot' he'
      hker'
  have h₀ := hB₀.finrank_pointSpectralSubspace_add_finrank_pointSpectralSubspace_compl (Iio 0)
  rw [compl_Iio, ← insert_Ioi, Module.End.finrank_pointSpectralSubspace_insert_zero (lt_irrefl 0),
    hk] at h₀
  have h₁ := hB₁.finrank_pointSpectralSubspace_Iio_zero_add_finrank_pointSpectralSubspace_Ioi_zero
    (LinearMap.ker_eq_bot.2 hinj)
  omega

end OfVelocityAtBot

end DegenerateEndWeight

end TauCeti
