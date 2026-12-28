/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Basic
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Projection

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall.InnerDeriv
import TauCeti.Analysis.Calculus.Deriv.Comp.Translation
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# The spatially semidiscrete parabolic problem

`TauCeti.PDE.IsSemidiscreteSolution` tests the evolution equation against the trial space
on nonnegative time. For a finite-dimensional trial space with injective pivot map,
continuous trial load on nonnegative time and initial data in the trial space,
`TauCeti.PDE.exists_isSemidiscreteSolution_uniqueOn` gives existence and uniqueness on that domain.
Existence uses `TauCeti.PDE.existsUnique_galerkinSolution_of_continuous_dual`.
Inverting the Gram map with `TauCeti.PDE.galerkin_equation_iff` turns the tested equation
into an affine ODE in trial coordinates. Uniqueness uses
`Convex.eqOn_of_hasDerivWithinAt_clm_apply`, based on Mathlib’s
`ODE_solution_unique_of_mem_Icc_right`, the interval result underlying `ODE_solution_unique`.
For a normed trial space the problem is linear in the pair of forcing and solution:
`TauCeti.PDE.IsSemidiscreteSolution.add`, `neg`, `sub` and `const_smul`.

`TauCeti.PDE.IsStrongSolution` is the exact problem on a time set, tested against every vector;
on nonnegative time it is the semidiscrete problem with the whole space as trial space
(`TauCeti.PDE.isSemidiscreteSolution_top_iff`). For a normed space it is linear in the same way:
`TauCeti.PDE.IsStrongSolution.add`, `neg`, `sub` and `const_smul`. Both conditions persist
under a restart at a later time (`TauCeti.PDE.IsSemidiscreteSolution.comp_const_add`,
`TauCeti.PDE.IsStrongSolution.comp_const_add`).

Homogeneous semidiscrete solutions initialized by the pivot projection of any pivot vector exist
on a finite-dimensional trial space with injective pivot map
(`TauCeti.PDE.exists_isSemidiscreteSolution_isPivotProjection`).
For a form symmetric on the trial space, homogeneous semidiscrete solutions initialized by
pivot projection satisfy the reciprocity `⟪ι uₕ(t), w⟫ = ⟪v, ι yₕ(t)⟫`
(`TauCeti.PDE.inner_semidiscrete_eq_of_isPivotProjection`).

If `λ ‖ι χ‖² ≤ A χ χ` on the trial space, a semidiscrete solution is stable in the pivot norm:
`‖ι (u t)‖ ≤ e^{-λt} ‖ι (u 0)‖ + ∫₀ᵗ e^{-λ(t - s)} ‖f s‖`
(`TauCeti.PDE.IsSemidiscreteSolution.enorm_le_exp_mul_add_lintegral`). The proof tests the
equation with `u t` and applies `TauCeti.enorm_le_enorm_add_lintegral_of_inner_deriv_right_le` to
`e^{λt} ι (u t)`. The bound is in `ℝ≥0∞`, so `f` need be neither measurable nor integrable.

See Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, (1.21), and the proof of
Theorem 1.2, pp. 8–10, for the stability argument.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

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

variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- A strong solution of the evolution equation on the time set `I`: it is differentiable within
`I` and satisfies the equation tested against every vector of `V`. This is the exact solution
that a semidiscrete solution approximates. -/
structure IsStrongSolution (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V) (f : ℝ → H)
    (I : Set ℝ) (u : ℝ → V) : Prop where
  /-- The solution is differentiable within the time set. -/
  differentiableOn : DifferentiableOn ℝ u I
  /-- The evolution equation is tested against every vector. -/
  equation : ∀ t ∈ I, ∀ v, ⟪ι (derivWithin u I t), ι v⟫_ℝ + A (u t) v = ⟪f t, ι v⟫_ℝ

section
variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V}
  {f g : ℝ → H} {u w : ℝ → V}

/-- A semidiscrete solution for the whole space as trial space is a strong solution on
nonnegative time, and conversely. -/
theorem isSemidiscreteSolution_top_iff :
    IsSemidiscreteSolution ι A ⊤ f u ↔ IsStrongSolution ι A f (Ici 0) u :=
  ⟨fun h ↦ ⟨h.differentiableOn, fun t ht v ↦ h.equation t ht v trivial⟩,
    fun h ↦ ⟨fun _ _ ↦ trivial, h.differentiableOn, fun t ht v _ ↦ h.equation t ht v⟩⟩

-- Not `@[simp]`: keep the solution predicate bundled rather than expanding the quantified equation.
/-- The semidiscrete solution condition is equivalent to membership, differentiability,
and the tested equation on nonnegative time. -/
theorem isSemidiscreteSolution_iff :
    IsSemidiscreteSolution ι A S f u ↔ (∀ t ∈ Ici (0 : ℝ), u t ∈ S) ∧
      DifferentiableOn ℝ u (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), ∀ v ∈ S,
        ⟪ι (derivWithin u (Ici 0) t), ι v⟫_ℝ + A (u t) v = ⟪f t, ι v⟫_ℝ :=
  ⟨fun h ↦ ⟨h.mem_trial, h.differentiableOn, h.equation⟩, fun ⟨hm, hd, he⟩ ↦ ⟨hm, hd, he⟩⟩

/-- Replacing the curve and forcing by functions that agree on nonnegative time preserves the
semidiscrete solution condition. -/
theorem IsSemidiscreteSolution.congr (hu : IsSemidiscreteSolution ι A S f u)
    (hwu : EqOn w u (Ici 0)) (hgf : EqOn g f (Ici 0)) : IsSemidiscreteSolution ι A S g w := by
  refine isSemidiscreteSolution_iff.2 ⟨fun t ht ↦ hwu ht ▸ hu.mem_trial t ht,
    hu.differentiableOn.congr hwu, ?_⟩
  intro t ht v hv
  -- Mathlib’s `derivWithin_congr` requires a normed codomain.
  have hd : derivWithin w (Ici 0) t = derivWithin u (Ici 0) t := by
    rw [derivWithin, derivWithin, fderivWithin_congr' hwu ht]
  rw [hd, hwu ht, hgf ht]
  exact hu.equation t ht v hv

-- Not `@[simp]`: keep the solution predicate bundled rather than expanding the quantified equation.
/-- The strong solution condition on `I` is equivalent to differentiability and the equation tested
against every vector on `I`. -/
theorem isStrongSolution_iff {I : Set ℝ} :
    IsStrongSolution ι A f I u ↔ DifferentiableOn ℝ u I ∧
      ∀ t ∈ I, ∀ v, ⟪ι (derivWithin u I t), ι v⟫_ℝ + A (u t) v = ⟪f t, ι v⟫_ℝ :=
  ⟨fun h ↦ ⟨h.differentiableOn, h.equation⟩, fun ⟨hd, he⟩ ↦ ⟨hd, he⟩⟩

/-- Replacing the curve and forcing by functions that agree on the time set preserves the strong
solution condition. -/
theorem IsStrongSolution.congr {I : Set ℝ} (hu : IsStrongSolution ι A f I u) (hwu : EqOn w u I)
    (hgf : EqOn g f I) : IsStrongSolution ι A g I w := by
  refine isStrongSolution_iff.2 ⟨hu.differentiableOn.congr hwu, fun t ht v ↦ ?_⟩
  -- Mathlib’s `derivWithin_congr` requires a normed codomain.
  have hd : derivWithin w I t = derivWithin u I t := by
    rw [derivWithin, derivWithin, fderivWithin_congr' hwu ht]
  rw [hd, hwu ht, hgf ht]
  exact hu.equation t ht v

/-- The nonnegative-time derivative of a semidiscrete solution lies in the trial space when
that space is closed. -/
theorem IsSemidiscreteSolution.derivWithin_mem_trial (hu : IsSemidiscreteSolution ι A S f u)
    (hS : IsClosed (S : Set V)) (t : ℝ) : derivWithin u (Ici 0) t ∈ S := by
  by_cases ht : t ∈ Ici (0 : ℝ)
  · have hnext : t + 1 ∈ Ici (0 : ℝ) :=
      le_trans ht (le_add_of_nonneg_right zero_le_one)
    have hdir : 1 ∈ tangentConeAt ℝ (Ici 0) t := by
      simpa only [add_sub_cancel_left] using
        mem_tangentConeAt_of_segment_subset ((convex_Ici (𝕜 := ℝ) 0).segment_subset ht hnext)
    exact (hu.differentiableOn t ht).hasFDerivWithinAt.apply_mem_of_eventually_sub_mem hS
      (eventually_mem_nhdsWithin.mono fun s hs ↦
        S.sub_mem (hu.mem_trial s hs) (hu.mem_trial t ht)) hdir
  · have hc : t ∉ closure (Ici (0 : ℝ)) := by rwa [isClosed_Ici.closure_eq]
    rw [derivWithin_zero_of_notMem_closure hc]
    exact S.zero_mem

end

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}

/-- An injective pivot on a finite-dimensional trial space gives a common affine ODE in trial
coordinates. The coordinate map `p` is a left inverse of the inclusion, and the operators `B`
and `G` work for all forcings, without assuming continuity of the forcing. -/
theorem exists_hasDerivWithinAt_clm_apply_add_of_injOn [FiniteDimensional ℝ S]
    (A : V →L[ℝ] StrongDual ℝ V) (hι : InjOn ι S) :
    ∃ (p : V →L[ℝ] S) (B : S →L[ℝ] S) (G : H →L[ℝ] S),
      (∀ y : S, p y = y) ∧ ∀ {f : ℝ → H} {u : ℝ → V}, IsSemidiscreteSolution ι A S f u →
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (p ∘ u) (B (p (u t)) + G (f t)) (Ici 0) t := by
  let e := S.subtypeL
  let j := ι.comp e
  have hj : Function.Injective j := hι.injective
  -- Gram inversion in finite-dimensional trial coordinates needs a norm;
  -- `ofSeparation` keeps the inherited seminorm.
  let _ := j.normedAddCommGroupOfInjective hj
  let M := j.gelfandDual.comp ι
  let Q := j.gelfandDual.comp j
  have hQ : Q.IsInvertible := j.isInvertible_gelfandDual_comp hj
  have hM : (M.comp e).IsInvertible := by
    simpa only [Q, M, j, ContinuousLinearMap.comp_assoc] using hQ
  let p := e.leftInverseAlong M
  have hp (y : S) : p (e y) = y := ContinuousLinearMap.leftInverseAlong_apply_self hM y
  let D := A.bilinearComp (ContinuousLinearMap.id ℝ V) e
  refine ⟨p, (-(Q.inverse.comp D)).comp e, Q.inverse.comp j.gelfandDual, hp, ?_⟩
  intro f u hu t ht
  have hfix (s : ℝ) (hs : s ∈ Ici 0) : e (p (u s)) = u s :=
    congrArg e (hp ⟨u s, hu.mem_trial s hs⟩)
  have hd := (hu.differentiableOn t ht).hasFDerivWithinAt
  have hpdu : HasDerivWithinAt (p ∘ u) (p (derivWithin u (Ici 0) t)) (Ici 0) t :=
    (p.comp_hasFDerivWithinAt hd).hasDerivWithinAt
  have hdu : HasDerivWithinAt u (e (p (derivWithin u (Ici 0) t))) (Ici 0) t := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
      using ((e.comp_hasFDerivWithinAt hpdu.hasFDerivWithinAt).congr
        (fun s hs ↦ (hfix s hs).symm) (hfix t ht).symm).hasDerivWithinAt
  have hvel : ι (e (p (derivWithin u (Ici 0) t))) = ι (derivWithin u (Ici 0) t) :=
    (hdu.clm_apply_derivWithin_eq ι (uniqueDiffOn_Ici _ t ht)).symm
  have heq : ∀ v : S, ⟪ι (e (p (derivWithin u (Ici 0) t))), ι (e v)⟫_ℝ +
      A (u t) (e v) = j.gelfandDual (f t) v := by
    intro v
    rw [hvel]
    simpa only [ContinuousLinearMap.gelfandDual_apply, j, ContinuousLinearMap.comp_apply,
      e, Submodule.subtypeL_apply] using hu.equation t ht v v.property
  have hv := (galerkin_equation_iff ι A e hQ (u t) _ _).1 heq
  rw [← hfix t ht] at hv
  refine hpdu.congr_deriv ?_
  simpa only [ContinuousLinearMap.comp_apply, neg_apply] using hv

/-- Two spatially semidiscrete solutions with the same initial value agree for nonnegative
time if the trial space is finite-dimensional and the pivot map is injective on it. -/
theorem IsSemidiscreteSolution.eqOn_of_initial_eq [FiniteDimensional ℝ S]
    {u w : ℝ → V} (hu : IsSemidiscreteSolution ι A S f u)
    (hw : IsSemidiscreteSolution ι A S f w) (hι : InjOn ι S) (h₀ : u 0 = w 0) :
    EqOn u w (Ici 0) := by
  let j := ι.comp S.subtypeL
  -- The finite-dimensional ODE and invertibility API needs a norm;
  -- `ofSeparation` keeps the inherited seminorm.
  let _ := j.normedAddCommGroupOfInjective hι.injective
  obtain ⟨p, B, G, hp, hODE⟩ := exists_hasDerivWithinAt_clm_apply_add_of_injOn A hι
  have hsub (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivWithinAt (fun s ↦ p (u s) - p (w s)) (B (p (u t) - p (w t))) (Ici 0) t := by
    simpa only [Pi.sub_def, Function.comp_apply, map_sub, add_sub_add_right_eq_sub] using
      (hODE hu t ht).sub (hODE hw t ht)
  have hzero (t : ℝ) (_ : t ∈ Ici 0) :
      HasDerivWithinAt (fun _ : ℝ ↦ (0 : S)) (B 0) (Ici 0) t := by
    simpa only [map_zero] using hasDerivWithinAt_const t (Ici 0) (0 : S)
  have h := (convex_Ici (0 : ℝ)).eqOn_of_hasDerivWithinAt_clm_apply
    (A := fun _ ↦ B) continuousOn_const hsub hzero (le_rfl : (0 : ℝ) ≤ 0)
    (sub_eq_zero.2 (congrArg p h₀))
  intro t ht
  have hpEq : p (u t) = p (w t) := sub_eq_zero.mp (h ht)
  exact congrArg Subtype.val
    ((hp ⟨u t, hu.mem_trial t ht⟩).symm.trans (hpEq.trans (hp ⟨w t, hw.mem_trial t ht⟩)))

/-- If the trial load is continuous for nonnegative time and the pivot is injective on the
finite-dimensional trial space, each initial value in that space gives a semidiscrete solution,
unique on nonnegative time. -/
theorem exists_isSemidiscreteSolution_uniqueOn [FiniteDimensional ℝ S] (hι : InjOn ι S)
    (hf : ContinuousOn (fun t ↦ (ι.comp S.subtypeL).gelfandDual (f t)) (Ici 0))
    {x : V} (hx : x ∈ S) :
    ∃ u : ℝ → V, u 0 = x ∧ IsSemidiscreteSolution ι A S f u ∧
      ∀ w : ℝ → V, w 0 = x → IsSemidiscreteSolution ι A S f w → EqOn w u (Ici 0) := by
  let e := S.subtypeL
  let j := ι.comp e
  have hj : Function.Injective j := hι.injective
  -- The finite-dimensional existence theorem needs a norm on the trial space;
  -- `ofSeparation` keeps the inherited seminorm.
  let _ := j.normedAddCommGroupOfInjective hj
  let ℓ := (Ici (0 : ℝ)).domRestrict (fun t ↦ j.gelfandDual (f t))
  have hℓ : Continuous (IciExtend ℓ) :=
    hf.domRestrict.comp ((continuous_const.max continuous_id).subtype_mk _)
  obtain ⟨c, ⟨hc₀, hc₁, hc⟩, -⟩ :=
    existsUnique_galerkinSolution_of_continuous_dual ι A e hj hℓ ⟨x, hx⟩ 0
  have hu₀ : (e ∘ c) 0 = x := by
    simp only [Function.comp_apply, hc₀, e, Submodule.subtypeL_apply]
  have hdiff : Differentiable ℝ (e ∘ c) :=
    e.differentiable.comp (hc₁.differentiable one_ne_zero)
  let fExt := IciExtend ((Ici (0 : ℝ)).domRestrict f)
  have hload (t : ℝ) : IciExtend ℓ t = j.gelfandDual (fExt t) := by
    simp only [ℓ, fExt, IciExtend_apply, Set.domRestrict_apply]
  have hmem (t : ℝ) : (e ∘ c) t ∈ S := by
    simpa only [Function.comp_apply, e, Submodule.subtypeL_apply] using (c t).property
  have huExt : IsSemidiscreteSolution ι A S fExt (e ∘ c) := by
    refine isSemidiscreteSolution_iff.2 ⟨fun t _ ↦ hmem t, hdiff.differentiableOn, ?_⟩
    intro t ht v hv
    have hdc : HasDerivWithinAt (e ∘ c) (e (deriv c t)) (Ici 0) t := by
      simpa only [ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv] using
        (e.comp_hasFDerivWithinAt
          (hc₁.differentiable one_ne_zero t).hasFDerivAt.hasFDerivWithinAt).hasDerivWithinAt
    have hvel : ι (derivWithin (e ∘ c) (Ici 0) t) = ι (e (deriv c t)) :=
      hdc.clm_apply_derivWithin_eq ι (uniqueDiffOn_Ici _ t ht)
    rw [hvel]
    simpa only [hload t, ContinuousLinearMap.gelfandDual_apply, j,
      ContinuousLinearMap.comp_apply, Function.comp_apply, e, Submodule.subtypeL_apply] using
      hc t (⟨v, hv⟩ : S)
  have hu : IsSemidiscreteSolution ι A S f (e ∘ c) :=
    huExt.congr (fun _ _ ↦ rfl)
      (fun _ ht ↦ (IciExtend_of_mem ((Ici (0 : ℝ)).domRestrict f) ht).symm)
  exact ⟨e ∘ c, hu₀, hu, fun _ hw₀ hw ↦ hw.eqOn_of_initial_eq hu hι (hw₀.trans hu₀.symm)⟩

end TauCeti.PDE

namespace TauCeti.PDE

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V}

/-- If the pivot map is injective on a finite-dimensional trial space, every pivot vector `g` has a
homogeneous semidiscrete evolution that starts at the pivot projection of `g`. -/
theorem exists_isSemidiscreteSolution_isPivotProjection [FiniteDimensional ℝ S]
    (A : V →L[ℝ] StrongDual ℝ V) (hι : InjOn ι S) (g : H) :
    ∃ uh : ℝ → V, IsSemidiscreteSolution ι A S 0 uh ∧
      IsPivotProjection (ι : V →ₗ[ℝ] H) S g (uh 0) := by
  obtain ⟨p, hp, -⟩ := existsUnique_isPivotProjection (ι := (ι : V →ₗ[ℝ] H)) hι g
  obtain ⟨uh, h0, huh, -⟩ := exists_isSemidiscreteSolution_uniqueOn (A := A) hι (f := 0)
    (by simpa only [Pi.zero_apply, map_zero] using continuousOn_const) hp.mem
  exact ⟨uh, huh, h0 ▸ hp⟩

/-- Reciprocity for homogeneous semidiscrete solutions initialized by pivot projection, for a
form symmetric on the trial space: if `uₕ` starts at the projection of `v` and `yₕ` at the
projection of `w`, then `⟪ι uₕ(t), w⟫ = ⟪v, ι yₕ(t)⟫` for `t ≥ 0`. -/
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

end TauCeti.PDE

/-! ### Linearity

Mathlib's derivative rules for sums and scalar multiples need a normed codomain, so the trial
space is normed in this section. -/

namespace TauCeti.PDE.IsSemidiscreteSolution

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V}
  {f g : ℝ → H} {u w : ℝ → V}

/-- The zero curve solves the semidiscrete problem with zero forcing. -/
theorem zero : IsSemidiscreteSolution ι A S 0 0 where
  mem_trial _ _ := S.zero_mem
  differentiableOn := differentiableOn_const 0
  equation _ _ _ _ := by simp

/-- The sum of two semidiscrete solutions solves the problem with the sum of the forcings. -/
theorem add (hu : IsSemidiscreteSolution ι A S f u) (hw : IsSemidiscreteSolution ι A S g w) :
    IsSemidiscreteSolution ι A S (f + g) (u + w) where
  mem_trial t ht := S.add_mem (hu.mem_trial t ht) (hw.mem_trial t ht)
  differentiableOn := hu.differentiableOn.add hw.differentiableOn
  equation t ht v hv := by
    rw [derivWithin_add (hu.differentiableOn t ht) (hw.differentiableOn t ht)]
    simp only [Pi.add_apply, map_add, add_apply, inner_add_left,
      ← hu.equation t ht v hv, ← hw.equation t ht v hv]
    ring

/-- The negation of a semidiscrete solution solves the problem with the negated forcing. -/
theorem neg (hu : IsSemidiscreteSolution ι A S f u) :
    IsSemidiscreteSolution ι A S (-f) (-u) where
  mem_trial t ht := S.neg_mem (hu.mem_trial t ht)
  differentiableOn := hu.differentiableOn.neg
  equation t ht v hv := by
    rw [derivWithin.neg]
    simp only [Pi.neg_apply, map_neg, neg_apply, inner_neg_left,
      ← hu.equation t ht v hv]
    ring

/-- The difference of two semidiscrete solutions solves the problem with the difference of the
forcings. -/
theorem sub (hu : IsSemidiscreteSolution ι A S f u) (hw : IsSemidiscreteSolution ι A S g w) :
    IsSemidiscreteSolution ι A S (f - g) (u - w) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

/-- A scalar multiple of a semidiscrete solution solves the problem with the same multiple of
the forcing. -/
theorem const_smul (hu : IsSemidiscreteSolution ι A S f u) (c : ℝ) :
    IsSemidiscreteSolution ι A S (c • f) (c • u) where
  mem_trial t ht := S.smul_mem c (hu.mem_trial t ht)
  differentiableOn := hu.differentiableOn.const_smul c
  equation t ht v hv := by
    rw [derivWithin_const_smul c (hu.differentiableOn t ht)]
    simp only [Pi.smul_apply, map_smul, smul_apply, inner_smul_left,
      ← hu.equation t ht v hv, smul_eq_mul, RCLike.conj_to_real]
    ring

/-- A semidiscrete solution restarted at a time `τ ≥ 0` solves the problem with the forcing
restarted at `τ`. -/
theorem comp_const_add (hu : IsSemidiscreteSolution ι A S f u) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsSemidiscreteSolution ι A S (fun s ↦ f (τ + s)) (fun s ↦ u (τ + s)) := by
  have hmaps : MapsTo (τ + ·) (Ici (0 : ℝ)) (Ici 0) := fun _ hs ↦ add_nonneg hτ hs
  refine ⟨fun t ht ↦ hu.mem_trial _ (hmaps ht), hu.differentiableOn.comp
    (differentiableOn_id.const_add τ) hmaps, fun t ht v hv ↦ ?_⟩
  rw [derivWithin_comp_const_add_of_mapsTo (hu.differentiableOn _ (hmaps ht))
    (uniqueDiffOn_Ici 0 t ht) hmaps]
  exact hu.equation _ (hmaps ht) v hv

end TauCeti.PDE.IsSemidiscreteSolution

namespace TauCeti.PDE.IsStrongSolution

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {I : Set ℝ}
  {f g : ℝ → H} {u w : ℝ → V}

/-- The zero curve is a strong solution with zero forcing. -/
theorem zero : IsStrongSolution ι A 0 I 0 where
  differentiableOn := differentiableOn_const 0
  equation _ _ _ := by simp

/-- The sum of two strong solutions is a strong solution with the sum of the forcings. -/
theorem add (hu : IsStrongSolution ι A f I u) (hw : IsStrongSolution ι A g I w) :
    IsStrongSolution ι A (f + g) I (u + w) where
  differentiableOn := hu.differentiableOn.add hw.differentiableOn
  equation t ht v := by
    rw [derivWithin_add (hu.differentiableOn t ht) (hw.differentiableOn t ht)]
    simp only [Pi.add_apply, map_add, add_apply, inner_add_left,
      ← hu.equation t ht v, ← hw.equation t ht v]
    ring

/-- The negation of a strong solution is a strong solution with the negated forcing. -/
theorem neg (hu : IsStrongSolution ι A f I u) : IsStrongSolution ι A (-f) I (-u) where
  differentiableOn := hu.differentiableOn.neg
  equation t ht v := by
    rw [derivWithin.neg]
    simp only [Pi.neg_apply, map_neg, neg_apply, inner_neg_left, ← hu.equation t ht v]
    ring

/-- The difference of two strong solutions is a strong solution with the difference of the
forcings. -/
theorem sub (hu : IsStrongSolution ι A f I u) (hw : IsStrongSolution ι A g I w) :
    IsStrongSolution ι A (f - g) I (u - w) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

/-- A scalar multiple of a strong solution is a strong solution with the same multiple of the
forcing. -/
theorem const_smul (hu : IsStrongSolution ι A f I u) (c : ℝ) :
    IsStrongSolution ι A (c • f) I (c • u) where
  differentiableOn := hu.differentiableOn.const_smul c
  equation t ht v := by
    rw [derivWithin_const_smul c (hu.differentiableOn t ht)]
    simp only [Pi.smul_apply, map_smul, smul_apply, inner_smul_left,
      ← hu.equation t ht v, smul_eq_mul, RCLike.conj_to_real]
    ring

/-- A strong solution on `I` translated in time by `τ` is a strong solution on every time set `J`
with unique derivatives that `s ↦ τ + s` maps into `I`, with the translated forcing. For `τ = 0`
this restricts the time set. -/
theorem comp_const_add {J : Set ℝ} (hu : IsStrongSolution ι A f I u) (τ : ℝ)
    (hJ : UniqueDiffOn ℝ J) (hmaps : MapsTo (τ + ·) J I) :
    IsStrongSolution ι A (fun s ↦ f (τ + s)) J (fun s ↦ u (τ + s)) := by
  refine ⟨hu.differentiableOn.comp (differentiableOn_id.const_add τ) hmaps, fun t ht v ↦ ?_⟩
  rw [derivWithin_comp_const_add_of_mapsTo (hu.differentiableOn _ (hmaps ht)) (hJ t ht) hmaps]
  exact hu.equation _ (hmaps ht) v

end TauCeti.PDE.IsStrongSolution

/-! ### Stability

Testing the equation with the solution itself gives the energy bound in the pivot norm. -/

namespace TauCeti.PDE.IsSemidiscreteSolution

open MeasureTheory
open scoped ENNReal

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}

/-- **Stability of the semidiscrete problem.** If `λ ‖ι χ‖² ≤ a(χ, χ)` on the trial space, a
semidiscrete solution satisfies `‖ι (uh t)‖ ≤ e^{-λt} ‖ι (uh 0)‖ + ∫₀ᵗ e^{-λ(t - s)} ‖f s‖`. -/
theorem enorm_le_exp_mul_add_lintegral {u : ℝ → V} {lam t : ℝ}
    (hu : IsSemidiscreteSolution ι A S f u) (hlam : ∀ χ ∈ S, lam * ‖ι χ‖ ^ 2 ≤ A χ χ)
    (ht : 0 ≤ t) :
    ‖ι (u t)‖ₑ ≤ ENNReal.ofReal (Real.exp (-lam * t)) * ‖ι (u 0)‖ₑ +
      ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-lam * (t - s))) * ‖f s‖ₑ := by
  -- The weighted curve `φ s = e^{λs} ι (u s)` and its derivative.
  set φ : ℝ → H := fun s ↦ Real.exp (lam * s) • ι (u s)
  set φ' : ℝ → H := fun s ↦ Real.exp (lam * s) • ι (derivWithin u (Ici 0) s) +
    (Real.exp (lam * s) * lam) • ι (u s)
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt φ (φ' s) (Ici 0) s := by
    have he : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * s) * lam) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).exp
    exact he.hasDerivWithinAt.smul
      (ι.hasFDerivAt.comp_hasDerivWithinAt s (hu.differentiableOn s hs).hasDerivWithinAt)
  -- Testing the equation with `u s` bounds the radial part of `φ'`.
  have hinner (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      ⟪φ' s, φ s⟫_ℝ ≤ Real.exp (lam * s) * ‖f s‖ * ‖φ s‖ := by
    have heq := hu.equation s hs (u s) (hu.mem_trial s hs)
    have hkey : ⟪ι (derivWithin u (Ici 0) s), ι (u s)⟫_ℝ + lam * ‖ι (u s)‖ ^ 2 ≤
        ‖f s‖ * ‖ι (u s)‖ := by
      linarith [hlam (u s) (hu.mem_trial s hs), real_inner_le_norm (f s) (ι (u s))]
    have hexp := Real.exp_pos (lam * s)
    simp only [φ, φ', inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hexp]
    nlinarith [mul_pos hexp hexp]
  have hbound := enorm_le_enorm_add_lintegral_of_inner_deriv_right_le
    (g := fun s ↦ ENNReal.ofReal (Real.exp (lam * s)) * ‖f s‖ₑ) ht
    (fun s hs ↦ (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hd s hs.1.le).mono fun _ hy ↦ hs.1.le.trans hy.le)
    (fun s hs ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hinner s hs.1.le))
  have hφt : ‖φ t‖ₑ = ENNReal.ofReal (Real.exp (lam * t)) * ‖ι (u t)‖ₑ := by
    simp only [φ, eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  have hφ0 : φ 0 = ι (u 0) := by simp [φ]
  calc ‖ι (u t)‖ₑ = ENNReal.ofReal (Real.exp (-lam * t)) * ‖φ t‖ₑ := by
        rw [hφt, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
    _ ≤ ENNReal.ofReal (Real.exp (-lam * t)) * (‖ι (u 0)‖ₑ +
          ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (lam * s)) * ‖f s‖ₑ) := by
        rw [← hφ0]
        gcongr
    _ = ENNReal.ofReal (Real.exp (-lam * t)) * ‖ι (u 0)‖ₑ +
          ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-lam * (t - s))) * ‖f s‖ₑ := by
        rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun s ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf

end TauCeti.PDE.IsSemidiscreteSolution
