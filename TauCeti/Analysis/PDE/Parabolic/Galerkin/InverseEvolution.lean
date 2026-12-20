/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Projection
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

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
* `TauCeti.PDE.inner_semidiscrete_eq_of_isPivotProjection`: for a form symmetric on the trial
  space, homogeneous semidiscrete solutions with pivot-projected initial data satisfy the
  reciprocity `⟪j uₕ(t), w⟫ = ⟪v, j yₕ(t)⟫`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Chapter 3, the discrete elliptic inverse `Tₕ` and the equation `Tₕ uₕ' + uₕ = Tₕ f`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace TauCeti.PDE

section SolutionMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : CompactFormPair ℝ V H} {S : Submodule ℝ V} {U : H →L[ℝ] V} {u : ℝ → V} {f : ℝ → H}

/-- On a time set with unique derivatives, the pivot curve `x = j ∘ u` of a strong solution
satisfies `T x' + x = T f` at every time of the set, where `T` is the pivot composition of the
solution map on the whole space and `x'` is the derivative within the set. -/
theorem IsStrongSolution.apply_derivWithin_add_eq {I : Set ℝ}
    (hu : IsStrongSolution P.inclusion P.form f I u) (hU : P.IsSolutionMap ⊤ U)
    (hI : UniqueDiffOn ℝ I) {s : ℝ} (hs : s ∈ I) :
    P.inclusion.comp U (derivWithin (P.inclusion ∘ u) I s) + P.inclusion (u s) =
      P.inclusion.comp U (f s) := by
  rw [(P.inclusion.hasFDerivAt.comp_hasDerivWithinAt s
    (hu.differentiableOn s hs).hasDerivWithinAt).derivWithin (hI s hs)]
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
    exact hu.apply_derivWithin_add_eq hU isOpen_Ioi.uniqueDiffOn hs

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

end SolutionMap

section Reciprocity

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V}

/-- Reciprocity for homogeneous semidiscrete solutions initialized by pivot projection, for a
form symmetric on the trial space: if `uₕ` starts at the projection of `v` and `yₕ` at the
projection of `w`, then `⟪ι uₕ(t), w⟫ = ⟪v, ι yₕ(t)⟫` for `t ≥ 0`. The proof shows that
`⟪ι uₕ(s), ι yₕ(t - s)⟫` is constant for `s ∈ [0, t]` and compares its endpoint values. -/
theorem inner_semidiscrete_eq_of_isPivotProjection (hA : ∀ u ∈ S, ∀ v ∈ S, A u v = A v u)
    {uh yh : ℝ → V} (huh : IsSemidiscreteSolution ι A S 0 uh)
    (hyh : IsSemidiscreteSolution ι A S 0 yh) {v w : H}
    (hπ : IsPivotProjection (ι : V →ₗ[ℝ] H) S v (uh 0))
    (hp : IsPivotProjection (ι : V →ₗ[ℝ] H) S w (yh 0)) {t : ℝ} (ht : 0 ≤ t) :
    ⟪ι (uh t), w⟫_ℝ = ⟪v, ι (yh t)⟫_ℝ := by
  have hu' (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun r ↦ ι (uh r))
      (ι (derivWithin uh (Ici 0) s)) (Ici s) s :=
    ι.hasFDerivAt.comp_hasDerivWithinAt s
      ((huh.differentiableOn s hs).hasDerivWithinAt.mono (Ici_subset_Ici.mpr hs))
  have hy' (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r ↦ ι (yh r))
      (ι (derivWithin yh (Ici 0) r)) r :=
    ι.hasFDerivAt.comp_hasDerivAt r
      ((hyh.differentiableOn r hr.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hr))
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (f := fun s ↦ ⟪ι (uh s), ι (yh (t - s))⟫_ℝ) ?_ ?_ t (right_mem_Icc.mpr ht)
  · simp only [sub_self, sub_zero] at hconst
    have hw : ⟪ι (yh 0), ι (uh t)⟫_ℝ = ⟪w, ι (uh t)⟫_ℝ := hp.inner_eq (huh.mem_trial t ht)
    have hv : ⟪ι (uh 0), ι (yh t)⟫_ℝ = ⟪v, ι (yh t)⟫_ℝ := hπ.inner_eq (hyh.mem_trial t ht)
    calc
      ⟪ι (uh t), w⟫_ℝ = ⟪w, ι (uh t)⟫_ℝ := real_inner_comm w (ι (uh t))
      _ = ⟪ι (yh 0), ι (uh t)⟫_ℝ := hw.symm
      _ = ⟪ι (uh t), ι (yh 0)⟫_ℝ := real_inner_comm (ι (uh t)) (ι (yh 0))
      _ = ⟪ι (uh 0), ι (yh t)⟫_ℝ := hconst
      _ = ⟪v, ι (yh t)⟫_ℝ := hv
  · have hy : ContinuousOn (fun s ↦ yh (t - s)) (Icc 0 t) :=
      hyh.differentiableOn.continuousOn.comp (by fun_prop) fun s hs ↦
        mem_Ici.mpr (sub_nonneg.mpr hs.2)
    exact ((ι.continuous.comp_continuousOn (huh.differentiableOn.continuousOn.mono
      Icc_subset_Ici_self)).inner (ι.continuous.comp_continuousOn hy))
  · intro s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hd := HasDerivWithinAt.inner ℝ (hu' s hs.1)
      ((hy' (t - s) hts).comp_const_sub t s).hasDerivWithinAt
    convert hd using 1
    have heu := huh.equation s hs.1 (yh (t - s)) (hyh.mem_trial _ hts.le)
    have hey := hyh.equation (t - s) hts.le (uh s) (huh.mem_trial s hs.1)
    have hsym := hA _ (huh.mem_trial s hs.1) _ (hyh.mem_trial _ hts.le)
    simp only [Pi.zero_apply, inner_zero_left] at heu hey
    rw [inner_neg_right,
      real_inner_comm (ι (derivWithin yh (Ici 0) (t - s))) (ι (uh s))]
    linarith only [heu, hey, hsym]

end Reciprocity

end TauCeti.PDE
