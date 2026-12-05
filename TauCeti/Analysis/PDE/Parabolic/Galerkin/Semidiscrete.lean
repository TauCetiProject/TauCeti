/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Basic
public import TauCeti.NumericalAnalysis.Parabolic.Projection

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.InnerProductSpace.NormGrowth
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
The estimate `TauCeti.PDE.semidiscrete_error_le` splits the error at the Ritz projection
and uses `TauCeti.enorm_le_add_lintegral_of_inner_le` on the difference of the
semidiscrete solution and the projected exact solution.

See Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, (1.21).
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

section
variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V}
  {f g : ℝ → H} {u w : ℝ → V}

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

end TauCeti.PDE.IsSemidiscreteSolution

namespace TauCeti.PDE

open MeasureTheory

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The spatial error is bounded by the initial projected error, the Ritz defect at the
final time, and the integrated norm of the derivative Ritz defect. The form need only be
nonnegative on the trial space. See Thomée, proof of Theorem 1.2, (1.23)–(1.29). -/
theorem semidiscrete_error_le
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {S : Submodule ℝ V} {f : ℝ → H}
    {u uh : ℝ → V} (huh : IsSemidiscreteSolution ι A S f uh)
    (hu : DifferentiableOn ℝ u (Ici 0))
    (heq : ∀ s ∈ Ici (0 : ℝ), ∀ v ∈ S,
      ⟪ι (derivWithin u (Ici 0) s), ι v⟫_ℝ + A (u s) v = ⟪f s, ι v⟫_ℝ)
    {R : V →L[ℝ] V} (hR : ∀ s ∈ Ici (0 : ℝ), IsRitzProjection A S (u s) (R (u s)))
    (hpos : ∀ v ∈ S, 0 ≤ A v v) {t : ℝ} (ht : 0 ≤ t) :
    ‖ι (uh t - u t)‖ₑ ≤ ‖ι (uh 0 - R (u 0))‖ₑ + ‖ι (R (u t) - u t)‖ₑ +
      ∫⁻ s in Icc 0 t, ‖ι (R (derivWithin u (Ici 0) s) - derivWithin u (Ici 0) s)‖ₑ := by
  let x (s : ℝ) := ι (uh s - R (u s))
  let x' (s : ℝ) := ι (derivWithin uh (Ici 0) s - R (derivWithin u (Ici 0) s))
  let d (s : ℝ) := ι (R (derivWithin u (Ici 0) s) - derivWithin u (Ici 0) s)
  have hx (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt x (x' s) (Ici 0) s := by
    have hRu : HasDerivWithinAt (R ∘ u) (R (derivWithin u (Ici 0) s)) (Ici 0) s :=
      R.hasFDerivAt.comp_hasDerivWithinAt s (hu s hs).hasDerivWithinAt
    have hd := (ι.comp_hasFDerivWithinAt
      ((huh.differentiableOn s hs).hasDerivWithinAt.sub hRu).hasFDerivWithinAt).hasDerivWithinAt
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      Function.comp_def, Pi.sub_apply] using hd
  have hrad (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      ⟪x s, x' s⟫_ℝ ≤ ‖d s‖ * ‖x s‖ := by
    let v := uh s - R (u s)
    have hv : v ∈ S := S.sub_mem (huh.mem_trial s hs) (hR s hs).mem
    have hgal := huh.equation s hs v hv
    have hstrong := heq s hs v hv
    have hritz := (hR s hs).apply_eq v hv
    have hform := hpos v hv
    have henergy : ⟪x s, x' s⟫_ℝ = -⟪d s, x s⟫_ℝ - A v v := by
      rw [real_inner_comm (x' s) (x s)]
      simp only [x, x', d, v, map_sub, inner_sub_left, inner_sub_right, sub_apply]
        at hgal hstrong hritz ⊢
      linarith
    have hi : -⟪d s, x s⟫_ℝ ≤ ‖d s‖ * ‖x s‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-d s) (x s)
    linarith
  let L : V →L[ℝ] UniformSpace.Completion H :=
    UniformSpace.Completion.toComplL.comp (ι.comp (R - ContinuousLinearMap.id ℝ V))
  have hm : AEMeasurable (fun s ↦ ‖d s‖) (volume.restrict (Icc 0 t)) := by
    refine (stronglyMeasurable_derivWithin_Ici (L ∘ u)).norm.measurable.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt s (hu s hs.1).hasDerivWithinAt
    rw [(hd.mono (Ici_subset_Ici.2 hs.1)).derivWithin (uniqueDiffWithinAt_Ici s)]
    exact UniformSpace.Completion.norm_coe (d s)
  have hb : ‖x t‖ₑ ≤ ‖x 0‖ₑ + ∫⁻ s in Icc 0 t, ‖d s‖ₑ := by
    simpa only [ofReal_norm] using enorm_le_add_lintegral_of_inner_le (x := x) (x' := x') ht
      (fun s hs ↦ (hx s hs.1).hasFDerivWithinAt.continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
        ((hx s hs.1.le).hasFDerivWithinAt.mono (Ioi_subset_Ici_iff.2 hs.1.le)))
      hm (fun s _ ↦ norm_nonneg (d s)) (fun s hs ↦ hrad s hs.1.le)
  calc
    ‖ι (uh t - u t)‖ₑ = ‖x t + ι (R (u t) - u t)‖ₑ := by
      rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖x t‖ₑ + ‖ι (R (u t) - u t)‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by
      simpa only [add_right_comm] using add_le_add_left hb ‖ι (R (u t) - u t)‖ₑ

end TauCeti.PDE
