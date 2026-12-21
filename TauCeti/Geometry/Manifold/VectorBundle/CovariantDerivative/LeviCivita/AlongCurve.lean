/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

/-!
# Parallel fields and metric compatibility along a curve

This file places the general inner-product invariance of parallel fields next to the covariant
derivative API, independent of geodesic frame construction. The basic lemma
`inner_eq_of_parallel_of_isPreconnected` works for fields whose lifts are differentiable on a
preconnected parameter set and whose within-set covariant derivative vanishes there; it is the
generic tool behind the geodesic parallel-frame and holonomy arguments. The helper
`alongCurveWithin_eq_zero_of_alongCurve_eq_zero` converts global parallelism to parallelism on a
set with a unique derivative, so callers do not repeat the coordinate-level conversion.
-/

public section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- On a set with a unique derivative, a globally parallel field is parallel within the set. The
base curve and the section-coordinate reading are differentiated internally from the
differentiability of the field lift, so callers do not unfold trivialization coordinates. -/
theorem alongCurveWithin_eq_zero_of_alongCurve_eq_zero {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)}
    (hVlift : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t)
    (hpar : alongCurve (leviCivitaConnection I M) γ V t = 0) :
    alongCurveWithin (leviCivitaConnection I M) γ V s t = 0 := by
  have hproj : MDifferentiableAt (I.prod 𝓘(ℝ, E)) I
      (fun v : TotalSpace E (TangentSpace I) => v.proj)
      (TotalSpace.mk' E (γ t) (V t)) :=
    ((Bundle.contMDiff_proj (F := E) (fun x : M ↦ TangentSpace I x) (IB := I) (n := 1))
      (TotalSpace.mk' E (γ t) (V t))).mdifferentiableAt (by simp)
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ t := by
    have h := hproj.comp t hVlift
    have hfun : ((fun v : TotalSpace E (TangentSpace I) => v.proj) ∘
        (fun u ↦ TotalSpace.mk' E (γ u) (V u))) = γ := rfl
    rwa [hfun] at h
  have hVcoord : DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ (F := E) γ V (γ t)) t :=
    TauCeti.Manifold.differentiableAt_sectionCoord γ V hVlift
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  rw [alongCurveWithin_eq_alongCurve (leviCivitaConnection I M) γ V hs hγ hVcoord, hpar]

omit [I.Boundaryless] [T2Space M] in
/-- The inner product of two fields with lifts differentiable on a preconnected parameter set and
covariant derivative vanishing there is constant. -/
theorem inner_eq_of_parallel_of_isPreconnected {s : Set ℝ} (hs : IsPreconnected s)
    {γ : ℝ → M} {P Q : ∀ t, TangentSpace I (γ t)}
    (hPsmooth : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (P t)) s)
    (hQsmooth : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (Q t)) s)
    (hPpar : ∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ P s t = 0)
    (hQpar : ∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ Q s t = 0)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    inner ℝ (P a) (Q a) = inner ℝ (P b) (Q b) := by
  have hproj : MDifferentiableOn I.tangent I
      (fun v : TotalSpace E (TangentSpace I) => v.proj) univ :=
    fun v _ ↦ ((Bundle.contMDiff_proj (F := E) (fun x : M ↦ TangentSpace I x) (IB := I) (n := 1))
      v).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt
  have hγd : MDifferentiableOn 𝓘(ℝ) I γ s := by
    have h := hproj.comp hPsmooth (by intro t _; exact mem_univ _)
    have hfun : ((fun v : TotalSpace E (TangentSpace I) => v.proj) ∘
        (fun u ↦ TotalSpace.mk' E (γ u) (P u))) = γ := rfl
    rwa [hfun] at h
  have hPcoord : ∀ t ∈ s, DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ P (γ t)) s t :=
    fun t ht ↦ TauCeti.Manifold.differentiableWithinAt_sectionCoord (γ := γ) (W := P) (x := γ t)
      (hPsmooth t ht) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hQcoord : ∀ t ∈ s, DifferentiableWithinAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ Q (γ t)) s t :=
    fun t ht ↦ TauCeti.Manifold.differentiableWithinAt_sectionCoord (γ := γ) (W := Q) (x := γ t)
      (hQsmooth t ht) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  exact (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
    hs hγd hPcoord hQcoord hPpar hQpar ha hb

omit [I.Boundaryless] [T2Space M] in
/-- The inner product of two parallel fields with differentiable lifts along `γ` is constant. -/
theorem inner_eq_of_parallel {γ : ℝ → M} {P Q : ∀ t, TangentSpace I (γ t)}
    (hPsmooth : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t)
    (hQsmooth : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (Q t)) t)
    (hPpar : ∀ t, alongCurve (leviCivitaConnection I M) γ P t = 0)
    (hQpar : ∀ t, alongCurve (leviCivitaConnection I M) γ Q t = 0)
    (s t : ℝ) :
    inner ℝ (P s) (Q s) = inner ℝ (P t) (Q t) :=
  inner_eq_of_parallel_of_isPreconnected isPreconnected_univ
    (fun u _ ↦ (hPsmooth u).mdifferentiableWithinAt)
    (fun u _ ↦ (hQsmooth u).mdifferentiableWithinAt)
    (fun u _ ↦ by simpa only [alongCurveWithin_univ] using hPpar u)
    (fun u _ ↦ by simpa only [alongCurveWithin_univ] using hQpar u)
    (mem_univ s) (mem_univ t)

omit [I.Boundaryless] [T2Space M] in
/-- The inner product of two smooth parallel fields along `γ` is constant, taking the conjunction
hypotheses produced by `exists_parallel` and `contMDiffAt_curveVelocity_and_alongCurve_eq_zero`. -/
theorem inner_eq_of_parallel_of_contMDiffAt {γ : ℝ → M} {P Q : ∀ t, TangentSpace I (γ t)}
    (hP : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
      alongCurve (leviCivitaConnection I M) γ P t = 0)
    (hQ : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (Q t)) t ∧
      alongCurve (leviCivitaConnection I M) γ Q t = 0) (s t : ℝ) :
    inner ℝ (P s) (Q s) = inner ℝ (P t) (Q t) :=
  inner_eq_of_parallel (P := P) (Q := Q)
    (fun u ↦ (hP u).1.mdifferentiableAt (by simp))
    (fun u ↦ (hQ u).1.mdifferentiableAt (by simp))
    (fun u ↦ (hP u).2) (fun u ↦ (hQ u).2) s t


end TauCeti.Manifold
