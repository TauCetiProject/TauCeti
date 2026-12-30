/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod.Bijective
import TauCeti.Topology.Compactness.Injectivity

/-!
# Transverse double points of an immersion of a compact manifold

Let `f : M → N` be a `C¹` immersion of a compact manifold into a Hausdorff manifold. If at every
double point, a pair `x ≠ y` with `f x = f y`, the map `(v, w) ↦ df(x) v + df(y) w` is injective,
then `f` has finitely many double points
(`TauCeti.finite_doublePoints_of_injective_coprod_mfderiv`). When `N` has twice the dimension of
`M`, the condition says that the two tangent spaces `df(T_x M)` and `df(T_y M)` together span the
tangent space of `N`, that is, that the double point is transverse
(`TauCeti.finite_doublePoints_of_range_mfderiv_sup_eq_top`).

The double points of an immersion of a compact manifold form a compact set, because an immersion is
locally injective. The condition makes each of them isolated: in a chart of `N` at the common value,
the derivative of `(x, y) ↦ f x - f y` is injective.

The statement for maps between normed spaces, on a compact set, is
`IsCompact.finite_doublePoints_of_injective_coprod_fderiv`.

## Main results

* `TauCeti.finite_doublePoints_of_injective_coprod_mfderiv`: an immersion of a compact manifold
  whose double points have independent tangent spaces has finitely many double points.
* `TauCeti.finite_doublePoints_of_range_mfderiv_sup_eq_top`: the case of transverse double points in
  a manifold of twice the dimension.

## References

* H. Whitney, *The self-intersections of a smooth `n`-manifold in `2n`-space*, Ann. of Math. 45
  (1944), 220–246, §2.
-/

public section

open Filter Function Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] {f : M → N}

/-- **Double points with independent tangent spaces are finite in number.** Let `f` be a `C¹`
immersion of a compact manifold into a Hausdorff manifold. If at every double point `(x, y)` the map
`(v, w) ↦ df(x) v + df(y) w` is injective, there are finitely many ordered pairs of distinct points
with the same image. -/
theorem finite_doublePoints_of_injective_coprod_mfderiv (hf : ContMDiff I J 1 f)
    (himm : ∀ x, Injective (mfderiv I J f x))
    (h : ∀ x y, x ≠ y → f x = f y →
      Injective ((mfderiv I J f x : E →L[ℝ] F).coprod (mfderiv I J f y : E →L[ℝ] F))) :
    {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite := by
  set D := {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}
  have hD : IsCompact D := by
    convert isCompact_univ.isCompact_setOf_apply_eq_and_ne hf.continuous.continuousOn
      (fun x _ ↦ ?_) using 1
    · ext q
      simp [D, and_comm]
    · simpa using (hf x).exists_mem_nhds_injOn one_ne_zero (himm x)
  -- A double point `q` is isolated, as is seen in the chart `φ` of `N` at its value.
  have hiso (q : M × M) (hq : q ∈ D) : ∀ᶠ p in 𝓝[≠] q, f p.1 ≠ f p.2 := by
    obtain ⟨x, y⟩ := q
    obtain ⟨hxy, hfxy⟩ : x ≠ y ∧ f x = f y := hq
    let φ := extChartAt J (f x)
    let A : E →L[ℝ] F := mfderiv I J f x
    let B : E →L[ℝ] F := mfderiv I J f y
    have hφ : HasMFDerivAt J 𝓘(ℝ, F) φ (f x) (ContinuousLinearMap.id ℝ F) :=
      hasMFDerivAt_extChartAt_self (f x)
    have hA : HasMFDerivAt I 𝓘(ℝ, F) (φ ∘ f) x A :=
      hφ.comp x ((hf x).mdifferentiableAt one_ne_zero).hasMFDerivAt
    rw [hfxy] at hφ
    have hB : HasMFDerivAt I 𝓘(ℝ, F) (φ ∘ f) y B :=
      hφ.comp y ((hf y).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have hAB : A.coprod (-B) = A ∘L .fst ℝ E E - B ∘L .snd ℝ E E := by ext <;> simp
    have hd : HasMFDerivAt (I.prod I) 𝓘(ℝ, F) ((φ ∘ f) ∘ Prod.fst - (φ ∘ f) ∘ Prod.snd) (x, y)
        (A.coprod (-B)) := by
      rw [hAB]
      exact (HasMFDerivAt.comp (x, y) hA (hasMFDerivAt_fst (x, y))).sub
        (HasMFDerivAt.comp (x, y) hB (hasMFDerivAt_snd (x, y)))
    have hinj : Injective (mfderiv (I.prod I) 𝓘(ℝ, F)
        ((φ ∘ f) ∘ Prod.fst - (φ ∘ f) ∘ Prod.snd) (x, y)) := by
      rw [hd.mfderiv]
      exact (ContinuousLinearMap.injective_coprod_neg_iff A B).2 (h x y hxy hfxy)
    refine (eventually_ne_of_mfderiv_injective hinj).mono fun p hp hfp ↦ hp ?_
    simp [hfp, hfxy]
  have := hD.finite_sdiff_of_mem_codiscreteWithin (s := Dᶜ)
    (mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun q hq ↦
      mem_of_superset (hiso q hq) fun p hp ↦ Or.inl fun hpD ↦ hp hpD.2)
  simpa using this

/-- **Transverse double points are finite in number.** Let `f` be a `C¹` immersion of a compact
`n`-manifold into a Hausdorff `2n`-manifold. If at every double point the ranges of the two
derivatives together span the tangent space of `N`, there are finitely many ordered pairs of
distinct points with the same image. -/
theorem finite_doublePoints_of_range_mfderiv_sup_eq_top (hdim : finrank ℝ F = 2 * finrank ℝ E)
    (hf : ContMDiff I J 1 f) (himm : ∀ x, Injective (mfderiv I J f x))
    (h : ∀ x y, x ≠ y → f x = f y →
      ((mfderiv I J f x).range : Submodule ℝ F) ⊔ (mfderiv I J f y).range = ⊤) :
    {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite := by
  refine finite_doublePoints_of_injective_coprod_mfderiv hf himm fun x y hxy hfxy ↦ ?_
  let A : E →L[ℝ] F := mfderiv I J f x
  let B : E →L[ℝ] F := mfderiv I J f y
  have : FiniteDimensional ℝ F :=
    .of_surjective (A.coprod (-B)).toLinearMap
      ((ContinuousLinearMap.surjective_coprod_neg_iff A B).2 (h x y hxy hfxy))
  refine (ContinuousLinearMap.injective_coprod_neg_iff A B).1 ?_
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A.coprod (-B)).toLinearMap) (by rw [finrank_prod, hdim, two_mul])).2
      ((ContinuousLinearMap.surjective_coprod_neg_iff A B).2 (h x y hxy hfxy))

end TauCeti
