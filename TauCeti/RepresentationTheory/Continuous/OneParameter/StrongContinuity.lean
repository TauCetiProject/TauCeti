/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Interior
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Geometry.Lie.Exponential.Product.Coordinates
import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse

/-!
# Strong continuity from differentiability along one-parameter subgroups

Let `π` be a representation of a real Lie group `G` by continuous linear operators on a barrelled
space `V`, for instance a Fréchet space. If the difference quotients `t⁻¹ (π(exp (t X)) v - v)`
converge for all `v` in `V` and all `X` in the Lie algebra, then `π` is strongly continuous: every
orbit map `g ↦ π(g) v` is continuous. No continuity in `g` has to be assumed.

Indeed `t ↦ π(exp (t X)) v` is continuous, by the Banach–Steinhaus theorem `(t, v) ↦ π(exp (t X)) v`
is jointly continuous, and so `t ↦ π(exp (t₁ X₁) ⋯ exp (tₙ Xₙ)) v` is continuous for a basis
`X₁, …, Xₙ` of the Lie algebra. The product of the exponentials is a local homeomorphism at `0`.

## Main results

* `ContRepresentation.continuous_apply_mulInvariantExp_smul`: continuity along a one-parameter
  subgroup of the orbit of a vector differentiable at `0`.
* `ContRepresentation.continuous_uncurry_mulInvariantExp_smul`: joint continuity of
  `(t, v) ↦ π(exp (t X)) v` if all vectors are differentiable along `X`.
* `ContRepresentation.continuous_apply_of_forall_exists_tendsto_slope`: strong continuity.
-/

public section

open Filter Topology TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module R V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {π : ContRepresentation R G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- If the difference quotients `t⁻¹ (π(exp (t X)) v - v)` converge, then `t ↦ π(exp (t X)) v` is
continuous. -/
theorem continuous_apply_mulInvariantExp_smul [CompleteSpace E] {X : GroupLieAlgebra I G} {v w : V}
    (h : Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w)) :
    Continuous fun t : ℝ ↦ π (mulInvariantExp (I := I) (t • X)) v := by
  have h₀ : Tendsto (fun t : ℝ ↦ π (mulInvariantExp (I := I) (t • X)) v) (𝓝 0) (𝓝 v) := by
    have := continuousAt_of_tendsto_slope (c := fun t : ℝ ↦ π (mulInvariantExp (I := I) (t • X)) v)
      (t := 0) (c' := w) (by simpa [slope_fun_def, mulInvariantExp_zero] using h)
    simpa [mulInvariantExp_zero] using this.tendsto
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  have hs : Tendsto (fun t : ℝ ↦ t - s) (𝓝 s) (𝓝 0) := by
    simpa using (continuous_sub_right s).tendsto s
  refine (((π (mulInvariantExp (I := I) (s • X))).continuous.tendsto v).comp (h₀.comp hs)).congr
    fun t ↦ ?_
  simp [← mul_apply_eq_comp, ← map_mul, ← mulInvariantExp_add_smul]

/-- If the difference quotients `t⁻¹ (π(exp (t X)) v - v)` converge for every vector `v` of a
barrelled space, then `(t, v) ↦ π(exp (t X)) v` is jointly continuous, by the Banach–Steinhaus
theorem. -/
theorem continuous_uncurry_mulInvariantExp_smul [CompleteSpace E] [BarrelledSpace ℝ V]
    [LocallyConvexSpace ℝ V] [T2Space V] {X : GroupLieAlgebra I G}
    (hX : ∀ v, ∃ w, Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v))
      (𝓝[≠] 0) (𝓝 w)) :
    Continuous fun q : ℝ × V ↦ π (mulInvariantExp (I := I) (q.1 • X)) q.2 := by
  let U (t : ℝ) : V →L[ℝ] V := (π (mulInvariantExp (I := I) (t • X)) : V →+ V).toRealLinearMap
    (π _).continuous
  have hU (t : ℝ) (v : V) : U t v = π (mulInvariantExp (I := I) (t • X)) v := by simp [U]
  have := ContinuousLinearMap.continuous_uncurry_of_barrelledSpace (T := U) fun v ↦ by
    simpa only [hU] using continuous_apply_mulInvariantExp_smul (hX v).choose_spec
  simpa only [hU] using this

/-- **Strong continuity from differentiability along one-parameter subgroups.** Let `π` be a
representation of a Lie group on a Hausdorff barrelled space by continuous linear operators. If the
difference quotients `t⁻¹ (π(exp (t X)) v - v)` converge for all vectors `v` and all `X` in the
Lie algebra, then all orbit maps are continuous. -/
theorem continuous_apply_of_forall_exists_tendsto_slope [FiniteDimensional ℝ E] [BarrelledSpace ℝ V]
    [LocallyConvexSpace ℝ V] [T2Space V]
    (hX : ∀ (v : V) (X : GroupLieAlgebra I G), ∃ w,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w))
    (v : V) : Continuous fun g ↦ π g v := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hprod {n : ℕ} (X : Fin n → GroupLieAlgebra I G) : Continuous fun t : Fin n → ℝ ↦
      π (curveProd (fun i (t : ℝ) ↦ mulInvariantExp (I := I) (t • X i)) t) v := by
    induction n with
    | zero => simpa only [curveProd_of_isEmpty] using continuous_const
    | succ n ih =>
      simp only [curveProd_succ, map_mul, mul_apply_eq_comp]
      have hs : Continuous fun (t : Fin (n + 1) → ℝ) (i : Fin n) ↦ t i.succ := by fun_prop
      exact (continuous_uncurry_mulInvariantExp_smul fun w ↦ hX w (X 0)).comp
        ((continuous_apply 0).prodMk ((ih fun i ↦ X i.succ).comp hs))
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hΘ := b.isLocalDiffeomorphAt_curveProd_mulInvariantExp_zero
  have hΘ₀ : curveProd (fun i (t : ℝ) ↦ mulInvariantExp (I := I) (t • b i)) 0 = 1 :=
    curveProd_zero fun i ↦ by simp [mulInvariantExp_zero]
  -- Near `1` the orbit map is the composite of a continuous map with the coordinates.
  have h₁ : Tendsto (fun g ↦ π g v) (𝓝 1) (𝓝 v) := by
    have h := (hprod b).tendsto 0
    rw [hΘ₀, map_one, one_apply_eq_self] at h
    rw [← hΘ₀, ← hΘ.map_nhds_eq]
    exact tendsto_map'_iff.2 h
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have hg : Tendsto (fun x ↦ g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_const_mul g⁻¹).tendsto g
  refine (((π g).continuous.tendsto v).comp (h₁.comp hg)).congr fun x ↦ ?_
  simp [← mul_apply_eq_comp, ← map_mul]

end ContRepresentation
