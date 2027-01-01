/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete

/-!
# Parabolic equations through their elliptic inverses

For a compact form pair with inclusion `j`, a solution map `U` turns the evolution equation
tested against a subspace into an equation in the pivot space: the pivot curve `x = j ∘ u`
satisfies `T x' + x = T f`, where `T = j ∘ U`.

* `TauCeti.PDE.IsStrongSolution.apply_derivWithin_add_eq` and
  `TauCeti.PDE.IsSemidiscreteSolution.apply_derivWithin_add_eq`: the pivot equation at every
  time of the solution's time set, with the derivative within that set.
* `TauCeti.PDE.IsStrongSolution.continuousOn_and_apply_deriv_add_eq` and
  `TauCeti.PDE.IsSemidiscreteSolution.continuousOn_and_apply_deriv_add_eq`: the pivot curve is
  continuous on nonnegative times (after extension at zero by a right limit, for a strong
  solution on positive times) and satisfies the pivot equation at positive times.
* `TauCeti.CompactFormPair.IsSolutionMap.apply_inclusion_sub_eq_zero_of_isPivotProjection`: a
  solution map on a subspace annihilates the defect `j p - y` of a pivot projection `p` of `y`,
  so `Tₕ (j p) = Tₕ y`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Chapter 3, the discrete elliptic inverse `Tₕ` and the equation `Tₕ uₕ' + uₕ = Tₕ f`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.PDE

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : CompactFormPair ℝ V H} {S : Submodule ℝ V} {U : H →L[ℝ] V} {u : ℝ → V} {f : ℝ → H}

/-- The pivot curve `x = j ∘ u` of a strong solution satisfies `T x' + x = T f` at every time of
its time set, where `T` is the pivot composition of the solution map on the whole space and `x'`
is the derivative within the set. -/
theorem IsStrongSolution.apply_derivWithin_add_eq {I : Set ℝ}
    (hu : IsStrongSolution P.inclusion P.form f I u) (hU : P.IsSolutionMap ⊤ U) {s : ℝ}
    (hs : s ∈ I) :
    P.inclusion.comp U (derivWithin (P.inclusion ∘ u) I s) + P.inclusion (u s) =
      P.inclusion.comp U (f s) := by
  rw [fderivWithin_comp_derivWithin (t := univ) s
    P.inclusion.differentiableAt.differentiableWithinAt (hu.differentiableOn s hs)
    (mapsTo_univ _ _), fderivWithin_univ, P.inclusion.fderiv]
  exact hU.inclusion_comp_add_eq_of_equation Submodule.mem_top fun w _ ↦ hu.equation s hs w

/-- The pivot curve `x = j ∘ u` of a semidiscrete solution satisfies `Tₕ x' + x = Tₕ f` at every
nonnegative time, where `Tₕ` is the pivot composition of the trial-space solution map and `x'`
is the derivative within nonnegative times. -/
theorem IsSemidiscreteSolution.apply_derivWithin_add_eq
    (hu : IsSemidiscreteSolution P.inclusion P.form S f u) (hU : P.IsSolutionMap S U)
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ)) :
    P.inclusion.comp U (derivWithin (P.inclusion ∘ u) (Ici 0) s) + P.inclusion (u s) =
      P.inclusion.comp U (f s) := by
  rw [(P.inclusion.hasFDerivAt.comp_hasDerivWithinAt s
    (hu.differentiableOn s hs).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 s hs)]
  exact hU.inclusion_comp_add_eq_of_equation (hu.mem_trial s hs) fun w hw ↦ hu.equation s hs w hw

/-- The pivot curve of a strong solution on positive times with forcing `f`, extended at zero by
its given right limit, is continuous on nonnegative times and solves `T x' + x = T f` at positive
times, where `T` is the pivot composition of the solution map on the whole space. -/
theorem IsStrongSolution.continuousOn_and_apply_deriv_add_eq {v : H}
    (hu : IsStrongSolution P.inclusion P.form f (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) :
    let x := Function.update (P.inclusion ∘ u) 0 v
    ContinuousOn x (Ici 0) ∧ (∀ s > 0, DifferentiableAt ℝ x s) ∧
      ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = P.inclusion.comp U (f s) := by
  dsimp only
  have hev (s : ℝ) (hs : 0 < s) :
      Function.update (P.inclusion ∘ u) 0 v =ᶠ[𝓝 s] P.inclusion ∘ u := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact Function.update_of_ne (mem_Ioi.mp hr).ne' _ _
  have hd (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ (P.inclusion ∘ u) s :=
    P.inclusion.differentiableAt.comp s
      ((hu.differentiableOn s hs).differentiableAt (Ioi_mem_nhds hs))
  refine ⟨?_, fun s hs ↦ (hd s hs).congr_of_eventuallyEq (hev s hs), fun s hs ↦ ?_⟩
  · rw [continuousOn_update_iff, Ici_sdiff_left]
    exact ⟨P.inclusion.continuous.comp_continuousOn hu.differentiableOn.continuousOn, fun _ ↦ hv⟩
  · rw [(hev s hs).deriv_eq, Function.update_of_ne hs.ne', ← derivWithin_of_isOpen isOpen_Ioi hs]
    exact hu.apply_derivWithin_add_eq hU hs

/-- The pivot curve of a semidiscrete solution with forcing `f` is continuous on nonnegative
times and solves `Tₕ x' + x = Tₕ f` at positive times, where `Tₕ` is the pivot composition of the
trial-space solution map. -/
theorem IsSemidiscreteSolution.continuousOn_and_apply_deriv_add_eq
    (hu : IsSemidiscreteSolution P.inclusion P.form S f u) (hU : P.IsSolutionMap S U) :
    ContinuousOn (P.inclusion ∘ u) (Ici 0) ∧ (∀ s > 0, DifferentiableAt ℝ (P.inclusion ∘ u) s) ∧
      ∀ s > 0, P.inclusion.comp U (deriv (P.inclusion ∘ u) s) + P.inclusion (u s) =
        P.inclusion.comp U (f s) := by
  refine ⟨P.inclusion.continuous.comp_continuousOn hu.differentiableOn.continuousOn,
    fun s hs ↦ P.inclusion.differentiableAt.comp s
      ((hu.differentiableOn s hs.le).differentiableAt (Ici_mem_nhds hs)), fun s hs ↦ ?_⟩
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
  exact hu.apply_derivWithin_add_eq hU hs.le

end TauCeti.PDE

namespace TauCeti.CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : CompactFormPair ℝ V H} {S : Submodule ℝ V} {U : H →L[ℝ] V}

/-- A solution map on a subspace `S` annihilates the pivot projection defect `j p - y` of a pivot
projection `p` of `y` onto `S`: the defect is orthogonal to `j(S)`. Hence the pivot composition
`Tₕ` of the solution map satisfies `Tₕ (j p) = Tₕ y`. -/
theorem IsSolutionMap.apply_inclusion_sub_eq_zero_of_isPivotProjection
    (hU : P.IsSolutionMap S U) {y : H} {p : V}
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S y p) :
    U (P.inclusion p - y) = 0 := by
  refine (hU.eq_apply_of_mem S.zero_mem fun v hv ↦ ?_).symm
  have h := hπ.inner_eq hv
  rw [ContinuousLinearMap.coe_coe] at h
  rw [map_zero, inner_sub_left, h, sub_self, zero_apply]

end TauCeti.CompactFormPair
