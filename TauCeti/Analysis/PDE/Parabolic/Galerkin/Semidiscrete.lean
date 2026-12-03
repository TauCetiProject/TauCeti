/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Basic
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The spatially semidiscrete parabolic problem

`TauCeti.PDE.IsSemidiscreteSolution` tests the evolution equation against the trial space
on nonnegative time. `TauCeti.PDE.exists_isSemidiscreteSolution_uniqueOn` uses
`TauCeti.PDE.existsUnique_galerkinSolution` for existence and Lipschitz ODE uniqueness
for uniqueness on the time domain.

See Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, (1.21).
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- For nonnegative time, a spatially semidiscrete solution takes values in `S`, is differentiable
within the time domain, and satisfies the evolution equation tested against `S`. This predicate
imposes no conditions on negative-time values. -/
structure IsSemidiscreteSolution (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V)
    (S : Submodule ℝ V) (f : ℝ → H) (u : ℝ → V) : Prop where
  /-- The solution stays in the trial space for nonnegative time. -/
  mem_trial : ∀ t ∈ Ici (0 : ℝ), u t ∈ S
  /-- The solution is differentiable within the time domain. -/
  differentiableOn : DifferentiableOn ℝ u (Ici 0)
  /-- The evolution equation is tested against every vector in `S`. -/
  equation : ∀ t ∈ Ici (0 : ℝ), ∀ v ∈ S,
    ⟪ι (derivWithin u (Ici 0) t), ι v⟫_ℝ + A (u t) v = ⟪f t, ι v⟫_ℝ

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V}
  {f : ℝ → H}

/-- With an injective pivot map on a finite-dimensional trial space, every spatially
semidiscrete solution satisfies the same linear ODE on nonnegative time, with no continuity
assumption on `f`. -/
theorem IsSemidiscreteSolution.exists_hasDerivWithinAt_of_injOn [FiniteDimensional ℝ S]
    (A : V →L[ℝ] StrongDual ℝ V) (f : ℝ → H) (hι : InjOn ι S) :
    ∃ (B : V →L[ℝ] V) (g : ℝ → V), ∀ {u : ℝ → V}, IsSemidiscreteSolution ι A S f u →
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (B (u t) + g t) (Ici 0) t := by
  let e : S →L[ℝ] V := S.subtypeL
  let j := ι.comp e
  have hj : Function.Injective j := fun y z hyz ↦ Subtype.ext (hι y.property z.property hyz)
  obtain ⟨Q, hQ⟩ := ContinuousLinearMap.isInvertible_of_injective
    (j.gelfandDual_comp_injective_iff.2 hj)
  -- Inverting the Gram map and including back into `V` gives a projection onto `S`.
  let R := e.comp Q.symm.toContinuousLinearMap
  let P := R.comp (j.gelfandDual.comp ι)
  have hP (y : V) (hy : y ∈ S) : P y = y := by
    have h := congrArg (fun L : S →L[ℝ] StrongDual ℝ S ↦ (Q.symm (L ⟨y, hy⟩) : V)) hQ
    simpa only [P, R, j, e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Q.symm_apply_apply, Submodule.subtypeL_apply] using h.symm
  let D := A.bilinearComp (ContinuousLinearMap.id ℝ V) e
  let B := -(R.comp D)
  let g : ℝ → V := fun t ↦ R (j.gelfandDual (f t))
  refine ⟨B, g, ?_⟩
  intro v hv t ht
  have hd := (hv.differentiableOn t ht).hasDerivWithinAt
  have hdP : HasDerivWithinAt v (P (derivWithin v (Ici 0) t)) (Ici 0) t :=
    (P.hasFDerivAt.comp_hasDerivWithinAt t hd).congr
      (fun s hs ↦ (hP (v s) (hv.mem_trial s hs)).symm) (hP (v t) (hv.mem_trial t ht)).symm
  have hmass : j.gelfandDual (ι (derivWithin v (Ici 0) t)) =
      j.gelfandDual (f t) - D (v t) := by
    ext z
    simpa only [D, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      sub_apply, ContinuousLinearMap.gelfandDual_apply, j, e,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using
      eq_sub_of_add_eq (hv.equation t ht z z.property)
  have hderiv : P (derivWithin v (Ici 0) t) = B (v t) + g t := by
    simp only [P, ContinuousLinearMap.comp_apply, hmass, B,
      neg_apply, g, sub_eq_neg_add, map_add, map_neg]
  exact hderiv ▸ hdP

/-- Two spatially semidiscrete solutions with the same initial value agree for nonnegative
time if the trial space is finite-dimensional and the pivot map is injective on it. -/
theorem IsSemidiscreteSolution.eqOn_of_initial_eq [FiniteDimensional ℝ S]
    {u w : ℝ → V} (hu : IsSemidiscreteSolution ι A S f u)
    (hw : IsSemidiscreteSolution ι A S f w) (hι : InjOn ι S) (h₀ : u 0 = w 0) :
    EqOn u w (Ici 0) := by
  obtain ⟨B, g, hODE⟩ := IsSemidiscreteSolution.exists_hasDerivWithinAt_of_injOn A f hι
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hright (v : ℝ → V) (hv : IsSemidiscreteSolution ι A S f v) :
      ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt v (B (v s) + g s) (Ici s) s :=
    fun s hs ↦ (hODE hv s hs.1).mono (Ici_subset_Ici.2 hs.1)
  exact ODE_solution_unique (v := fun s y ↦ B y + g s)
    (fun s ↦ B.lipschitzWith_add_const (g s))
    (hu.differentiableOn.continuousOn.mono hsub) (hright u hu)
    (hw.differentiableOn.continuousOn.mono hsub) (hright w hw) h₀ ⟨ht, le_rfl⟩

/-- Continuous forcing on nonnegative time and initial data in the finite-dimensional trial
space give a spatially semidiscrete solution, unique on nonnegative time, provided that
the pivot map is injective on the trial space. -/
theorem exists_isSemidiscreteSolution_uniqueOn [FiniteDimensional ℝ S]
    (A : V →L[ℝ] StrongDual ℝ V) (hι : InjOn ι S) (hf : ContinuousOn f (Ici 0))
    {x : V} (hx : x ∈ S) :
    ∃ u : ℝ → V, u 0 = x ∧ IsSemidiscreteSolution ι A S f u ∧
      ∀ w : ℝ → V, w 0 = x → IsSemidiscreteSolution ι A S f w → EqOn w u (Ici 0) := by
  let e : S →L[ℝ] V := S.subtypeL
  have he : Function.Injective (ι.comp e) := fun y z hyz ↦
    Subtype.ext (hι y.property z.property hyz)
  have hmax : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t ↦ le_max_right t 0
  -- Extend the forcing constantly to negative time to use the global Galerkin theorem.
  have hf₀ : Continuous (fun t ↦ ι.gelfandDual (f (max t 0))) :=
    ι.gelfandDual.continuous.comp (hf.comp_continuous (continuous_id.max continuous_const) hmax)
  obtain ⟨c, ⟨hc₀, hc₁, hc⟩, -⟩ :=
    existsUnique_galerkinSolution ι A e he hf₀ (⟨x, hx⟩ : S) 0
  have hu₀ : e (c 0) = x := congrArg e hc₀
  have hu : IsSemidiscreteSolution ι A S f (e ∘ c) := by
    refine ⟨fun t _ ↦ (c t).property,
      (e.differentiable.comp (hc₁.differentiable one_ne_zero)).differentiableOn, ?_⟩
    intro t ht v hv
    have hd : HasDerivWithinAt (e ∘ c) (e (deriv c t)) (Ici 0) t :=
      (e.hasFDerivAt.comp_hasDerivAt t
        (hc₁.differentiable one_ne_zero t).hasDerivAt).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Ici _ t ht)]
    simpa only [Function.comp_apply, ContinuousLinearMap.gelfandDual_apply, max_eq_left ht, e,
      Submodule.subtypeL_apply] using hc t (⟨v, hv⟩ : S)
  exact ⟨e ∘ c, hu₀, hu, fun _ hw₀ hw ↦ hw.eqOn_of_initial_eq hu hι (hw₀.trans hu₀.symm)⟩

end TauCeti.PDE
