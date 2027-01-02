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
import TauCeti.LinearAlgebra.Basis.Span.Extend
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Strong continuity from continuity along one-parameter subgroups

Let `π` be a representation of a real Lie group `G` by continuous linear operators on a barrelled
space `V`, for instance a Fréchet space. If `t ↦ π(exp (t X)) v` is continuous for all `v` in `V`
and all `X` in a set spanning the Lie algebra, then `π` is strongly continuous: every orbit map
`g ↦ π(g) v` is continuous. The hypothesis holds if the difference quotients
`t⁻¹ (π(exp (t X)) v - v)` converge.

Indeed, by the Banach–Steinhaus theorem `(t, v) ↦ π(exp (t X)) v` is jointly continuous, and so
`t ↦ π(exp (t₁ X₁) ⋯ exp (tₙ Xₙ)) v` is continuous for a basis `X₁, …, Xₙ` of the Lie algebra. The
product of the exponentials is a local homeomorphism at `0`.

## Main results

* `ContRepresentation.continuous_apply_mulInvariantExp_smul`: continuity along a one-parameter
  subgroup of the orbit of a vector differentiable at `0`.
* `ContRepresentation.continuous_uncurry_mulInvariantExp_smul`: joint continuity of
  `(t, v) ↦ π(exp (t X)) v` from continuity in `t`.
* `ContRepresentation.continuous_apply_of_forall_continuous_mulInvariantExp_smul`: strong
  continuity.
-/

public section

open Filter Topology TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module R V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {π : ContRepresentation R G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- If the difference quotients `t⁻¹ (π(exp (t X)) v - v)` converge, then `t ↦ π(exp (t X)) v` is
continuous. -/
theorem continuous_apply_mulInvariantExp_smul [CompleteSpace E] {X : GroupLieAlgebra I G} {v w : V}
    (h : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      Tendsto (fun t : ℝ ↦ t⁻¹ • (π (mulInvariantExp (I := I) (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Continuous fun t : ℝ ↦ π (mulInvariantExp (I := I) (t • X)) v := by
  intro _
  have h₀ := continuousAt_of_tendsto_slope (c := fun t : ℝ ↦ π (mulInvariantExp (I := I) (t • X)) v)
    (t := 0) (c' := w) (by simpa [slope_fun_def, mulInvariantExp_zero] using h)
  -- Restrict `π` to the one-parameter subgroup of `X`.
  let ρ := π.restrict (mulInvariantOneParameterSubgroup X).toMonoidHom
  have hρ (t : Multiplicative ℝ) : ρ t v = π (mulInvariantExp (I := I) (t.toAdd • X)) v := by
    rw [← mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul, ofAdd_toAdd]
    exact restrict_apply_apply ..
  have hcont : Continuous fun t ↦ ρ t v := continuous_apply_of_continuousAt <| by
    simpa only [hρ, Function.comp_def] using ContinuousAt.comp (x := (1 : Multiplicative ℝ)) h₀
      continuous_toAdd.continuousAt
  simpa only [hρ, Function.comp_def, toAdd_ofAdd] using hcont.comp continuous_ofAdd

/-- If `t ↦ π(exp (t X)) v` is continuous for every vector `v` of a barrelled space, then
`(t, v) ↦ π(exp (t X)) v` is jointly continuous, by the Banach–Steinhaus theorem. -/
theorem continuous_uncurry_mulInvariantExp_smul [CompleteSpace E] [BarrelledSpace ℝ V]
    [LocallyConvexSpace ℝ V] [T2Space V] {X : GroupLieAlgebra I G}
    (hX : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      ∀ v, Continuous fun t : ℝ ↦ π (mulInvariantExp (I := I) (t • X)) v) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Continuous fun q : ℝ × V ↦ π (mulInvariantExp (I := I) (q.1 • X)) q.2 := by
  intro _
  let U (t : ℝ) : V →L[ℝ] V := (π (mulInvariantExp (I := I) (t • X)) : V →+ V).toRealLinearMap
    (π _).continuous
  have hU (t : ℝ) (v : V) : U t v = π (mulInvariantExp (I := I) (t • X)) v := by simp [U]
  have := ContinuousLinearMap.continuous_uncurry_of_barrelledSpace (T := U) fun v ↦ by
    simpa only [hU] using hX v
  simpa only [hU] using this

/-- **Strong continuity from continuity along one-parameter subgroups.** Let `π` be a
representation of a Lie group on a Hausdorff barrelled space by continuous linear operators. If
`t ↦ π(exp (t X)) v` is continuous for all vectors `v` and all `X` in a set spanning the Lie
algebra, then all orbit maps are continuous. -/
theorem continuous_apply_of_forall_continuous_mulInvariantExp_smul [FiniteDimensional ℝ E]
    [BarrelledSpace ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    {S : Set (GroupLieAlgebra I G)} (hS : Submodule.span ℝ S = ⊤)
    (hX : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      ∀ (v : V), ∀ X ∈ S, Continuous fun t : ℝ ↦ π (mulInvariantExp (I := I) (t • X)) v) (v : V) :
    Continuous fun g ↦ π g v := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := instFiniteDimensionalTangentSpace
  have hprod {n : ℕ} {X : Fin n → GroupLieAlgebra I G} (hXS : ∀ i, X i ∈ S) :
      Continuous fun t : Fin n → ℝ ↦
        π (curveProd (fun i (t : ℝ) ↦ mulInvariantExp (I := I) (t • X i)) t) v := by
    induction n with
    | zero => simpa only [curveProd_of_isEmpty] using continuous_const
    | succ n ih =>
      simp only [curveProd_succ, map_mul, mul_apply_eq_comp]
      have hs : Continuous fun (t : Fin (n + 1) → ℝ) (i : Fin n) ↦ t i.succ := by fun_prop
      exact (continuous_uncurry_mulInvariantExp_smul fun w ↦ hX w _ (hXS 0)).comp
        ((continuous_apply 0).prodMk ((ih fun i ↦ hXS i.succ).comp hs))
  obtain ⟨b, hb⟩ := (Module.finBasis ℝ (GroupLieAlgebra I G)).exists_forall_mem_of_span_eq_top hS
  have hΘ := b.isLocalDiffeomorphAt_curveProd_mulInvariantExp_zero
  have hΘ₀ : curveProd (fun i (t : ℝ) ↦ mulInvariantExp (I := I) (t • b i)) 0 = 1 :=
    curveProd_zero fun i ↦ by simp [mulInvariantExp_zero]
  -- Near `1` the orbit map is the composite of a continuous map with the coordinates.
  refine continuous_apply_of_continuousAt ?_
  have h := (hprod hb).tendsto 0
  rw [hΘ₀] at h
  rw [ContinuousAt, ← hΘ₀, ← hΘ.map_nhds_eq, hΘ₀]
  exact tendsto_map'_iff.2 h

end ContRepresentation
