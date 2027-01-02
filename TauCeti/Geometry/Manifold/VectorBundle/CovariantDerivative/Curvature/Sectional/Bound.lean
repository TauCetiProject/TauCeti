/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound

/-!
# A curvature bound bounds the sectional curvatures

For a metric-compatible connection on the tangent bundle, a bound `‖R(u, v) w‖ ≤ Λ ‖u‖ ‖v‖ ‖w‖`
at a point bounds every sectional curvature there by `Λ`: subtracting from `u` its component
along `v` changes neither the curvature numerator `⟪R(u, v) v, u⟫` nor the Gram determinant, and
for `u ⊥ v` the numerator is at most `Λ ‖u‖² ‖v‖²`. Together with the curvature bound on compact
sets (`CovariantDerivative.exists_norm_curvatureTensor_le_of_isCompact`), this gives an upper
sectional curvature bound on every compact set
(`CovariantDerivative.exists_sectionalCurvature_le_of_isCompact`).

Adapted from Giada Franz's formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/b9607e94168ac76bbc492b94319400c8f84fddd1/ForTauCeti/Geometry/Manifold/Riemannian/Curvature/SectionalBound.lean).

## Main results

* `CovariantDerivative.sectionalCurvature_le_of_norm_curvatureTensor_le`: a curvature bound at a
  point bounds the sectional curvatures there.
* `CovariantDerivative.exists_sectionalCurvature_le_of_isCompact`: the sectional curvatures are
  bounded above on every compact set, by a nonnegative constant.
-/

public section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace CovariantDerivative

section Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **A curvature bound bounds the sectional curvatures.** For a smooth metric-compatible
connection on the tangent bundle, if `‖R(u, v) w‖ ≤ Λ ‖u‖ ‖v‖ ‖w‖` at `x`, then every sectional
curvature at `x` is at most `Λ`. -/
theorem sectionalCurvature_le_of_norm_curvatureTensor_le
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {x : M} {Λ : ℝ}
    (hR : ∀ u v w : TangentSpace I x, ‖cov.curvatureTensor x u v w‖ ≤ Λ * ‖u‖ * ‖v‖ * ‖w‖)
    (u v : TangentSpace I x) (huv : LinearIndependent ℝ ![u, v]) :
    cov.sectionalCurvature hcov x u v ≤ Λ := by
  refine (cov.forall_sectionalCurvature_le_iff hcov x Λ).2 (fun u v ↦ ?_) u v huv
  rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  by_cases hv : v = 0
  · subst hv
    simp
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set c := ⟪u, v⟫_ℝ / ‖v‖ ^ 2 with hc_def
  set u' := u - c • v with hu'_def
  have hu' : ‖u'‖ ^ 2 * ‖v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    simp only [hu'_def, hc_def, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v u]
    field_simp [real_inner_self_eq_norm_sq, hv0]
    ring
  rw [← hu', ← hcov.inner_curvatureTensor_sub_smul u v c]
  calc ⟪cov.curvatureTensor x u' v v, u'⟫_ℝ ≤ ‖cov.curvatureTensor x u' v v‖ * ‖u'‖ :=
        real_inner_le_norm _ _
    _ ≤ Λ * ‖u'‖ * ‖v‖ * ‖v‖ * ‖u'‖ := mul_le_mul_of_nonneg_right (hR u' v v) (norm_nonneg _)
    _ = Λ * (‖u'‖ ^ 2 * ‖v‖ ^ 2) := by ring

/-- **The sectional curvatures are bounded above on compact sets.** For a smooth metric-compatible
connection on the tangent bundle and a compact set `K`, there is a constant `κ ≥ 0` bounding every
sectional curvature at the points of `K`. -/
theorem exists_sectionalCurvature_le_of_isCompact
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {K : Set M} (hK : IsCompact K) :
    ∃ κ, 0 ≤ κ ∧ ∀ x ∈ K, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      cov.sectionalCurvature hcov x u v ≤ κ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 2) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C, hC, hCK⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) cov hK
  exact ⟨C, hC, fun x hx ↦ sectionalCurvature_le_of_norm_curvatureTensor_le hcov (hCK x hx)⟩

end Sectional

end CovariantDerivative
