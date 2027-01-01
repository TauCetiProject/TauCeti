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
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod.Bijective
import TauCeti.Topology.Compactness.Injectivity

/-!
# Transverse double points of an immersion on a compact set

Let `f : M → N` be a map of real or complex manifolds, with `N` Hausdorff, which is `C¹` and
immersive at the points of a compact set `K`. If at every double point of `f` in `K`, a pair `x ≠ y`
of points of `K` with `f x = f y`, the map `(v, w) ↦ df(x) v + df(y) w` is injective, then `f` has
finitely many double points in `K`
(`IsCompact.finite_doublePoints_of_injective_coprod_mfderiv`). When `N` has twice the dimension of
`M`, the condition says that the two tangent spaces `df(T_x M)` and `df(T_y M)` together span the
tangent space of `N`, that is, that the double point is transverse
(`IsCompact.finite_doublePoints_of_range_mfderiv_sup_eq_top`). For a compact manifold take
`K = univ`.

The double points of an immersion in a compact set form a compact set, because an immersion is
locally injective (`IsCompact.isCompact_doublePoints_of_injective_mfderiv`). The condition makes
each of them isolated: in a chart of `N` at the common value, the derivative of
`(x, y) ↦ f x - f y` is injective.

For maps between real normed spaces this is
`IsCompact.finite_doublePoints_of_injective_coprod_fderiv`.

## Main results

* `IsCompact.isCompact_doublePoints_of_injective_mfderiv`: the double points of an immersion in a
  compact set form a compact set.
* `IsCompact.finite_doublePoints_of_injective_coprod_mfderiv`: an immersion on a compact set whose
  double points have independent tangent spaces has finitely many double points there.
* `IsCompact.finite_doublePoints_of_range_mfderiv_sup_eq_top`: the case of transverse double points
  in a manifold of twice the dimension.

## References

* H. Whitney, *The self-intersections of a smooth `n`-manifold in `2n`-space*, Ann. of Math. 45
  (1944), 220–246, §2.
-/

public section

open Filter Function Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 E F H H' M N : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 F H'} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] {f : M → N} {K : Set M}

/-- The double points in a compact set `K` of a map of real or complex manifolds with Hausdorff
target, `C¹` and immersive at the points of `K`, form a compact set. -/
theorem _root_.IsCompact.isCompact_doublePoints_of_injective_mfderiv (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContMDiffAt I J 1 f x) (himm : ∀ x ∈ K, Injective (mfderiv I J f x)) :
    IsCompact {q ∈ K.offDiag | f q.1 = f q.2} := by
  convert hK.isCompact_setOf_apply_eq_and_ne
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) using 1
  · ext q
    simp only [mem_offDiag, mem_ofPred_eq]
    tauto
  · obtain ⟨t, ht, hinj⟩ := (hf x hx).exists_mem_nhds_injOn one_ne_zero (himm x hx)
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, hinj⟩

/-- **Double points with independent tangent spaces are finite in number.** Let `f` be a map
of real or complex manifolds, with Hausdorff target, which is `C¹` and immersive at the points of a
compact set `K`. If at every double point `(x, y)` of `f` in `K` the map
`(v, w) ↦ df(x) v + df(y) w` is injective, there are finitely many ordered pairs of distinct points
of `K` with the same image. -/
theorem _root_.IsCompact.finite_doublePoints_of_injective_coprod_mfderiv (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContMDiffAt I J 1 f x) (himm : ∀ x ∈ K, Injective (mfderiv I J f x))
    (h : ∀ q ∈ K.offDiag, f q.1 = f q.2 →
      Injective ((mfderiv I J f q.1 : E →L[𝕜] F).coprod (mfderiv I J f q.2 : E →L[𝕜] F))) :
    {q ∈ K.offDiag | f q.1 = f q.2}.Finite := by
  set D := {q ∈ K.offDiag | f q.1 = f q.2}
  have hD : IsCompact D := hK.isCompact_doublePoints_of_injective_mfderiv hf himm
  -- A double point `q` is isolated, as is seen in the chart `φ` of `N` at its value.
  have hiso (q : M × M) (hq : q ∈ D) : ∀ᶠ p in 𝓝[≠] q, f p.1 ≠ f p.2 := by
    obtain ⟨x, y⟩ := q
    obtain ⟨⟨hx, hy, hxy⟩, hfxy⟩ : (x ∈ K ∧ y ∈ K ∧ x ≠ y) ∧ f x = f y := hq
    let φ := extChartAt J (f x)
    -- By definition the tangent spaces of `M` and `N` are the model spaces `E` and `F`, and that of
    -- `M × M` is `E × E`. So the derivatives of `f` at `x` and `y` are maps `A, B : E →L[𝕜] F`, to
    -- which `ContinuousLinearMap.id_comp` and the lemmas on `A.coprod (-B)` apply.
    let A : E →L[𝕜] F := mfderiv I J f x
    let B : E →L[𝕜] F := mfderiv I J f y
    have hφ : HasMFDerivAt J 𝓘(𝕜, F) φ (f x) (ContinuousLinearMap.id 𝕜 F) :=
      hasMFDerivAt_extChartAt_self (f x)
    have hA : HasMFDerivAt I 𝓘(𝕜, F) (φ ∘ f) x A :=
      (hφ.comp x ((hf x hx).mdifferentiableAt one_ne_zero).hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.id_comp A)
    rw [hfxy] at hφ
    have hB : HasMFDerivAt I 𝓘(𝕜, F) (φ ∘ f) y B :=
      (hφ.comp y ((hf y hy).mdifferentiableAt one_ne_zero).hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.id_comp B)
    have hAB : A.coprod (-B) = A ∘L .fst 𝕜 E E - B ∘L .snd 𝕜 E E := by ext <;> simp
    have hd : HasMFDerivAt (I.prod I) 𝓘(𝕜, F) ((φ ∘ f) ∘ Prod.fst - (φ ∘ f) ∘ Prod.snd) (x, y)
        (A.coprod (-B)) := by
      rw [hAB]
      exact (HasMFDerivAt.comp (x, y) hA (hasMFDerivAt_fst (x, y))).sub
        (HasMFDerivAt.comp (x, y) hB (hasMFDerivAt_snd (x, y)))
    have hinj : Injective (mfderiv (I.prod I) 𝓘(𝕜, F)
        ((φ ∘ f) ∘ Prod.fst - (φ ∘ f) ∘ Prod.snd) (x, y)) := by
      rw [hd.mfderiv]
      exact (ContinuousLinearMap.injective_coprod_neg_iff A B).2 (h (x, y) ⟨hx, hy, hxy⟩ hfxy)
    refine (eventually_ne_of_mfderiv_injective hinj).mono fun p hp hfp ↦ hp ?_
    simp [hfp, hfxy]
  have := hD.finite_sdiff_of_mem_codiscreteWithin (s := Dᶜ)
    (mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun q hq ↦
      mem_of_superset (hiso q hq) fun p hp ↦ Or.inl fun hpD ↦ hp hpD.2)
  simpa using this

/-- **Transverse double points are finite in number.** Let `f` be a map from a real or
complex `n`-manifold into a Hausdorff `2n`-manifold, `C¹` and immersive at the points of a compact
set `K`. If at every double point of `f` in `K` the ranges of the two derivatives together span the
tangent space of `N`, there are finitely many ordered pairs of distinct points of `K` with the same
image. -/
theorem _root_.IsCompact.finite_doublePoints_of_range_mfderiv_sup_eq_top (hK : IsCompact K)
    (hdim : finrank 𝕜 F = 2 * finrank 𝕜 E) (hf : ∀ x ∈ K, ContMDiffAt I J 1 f x)
    (himm : ∀ x ∈ K, Injective (mfderiv I J f x))
    (h : ∀ q ∈ K.offDiag, f q.1 = f q.2 →
      ((mfderiv I J f q.1).range : Submodule 𝕜 F) ⊔ (mfderiv I J f q.2).range = ⊤) :
    {q ∈ K.offDiag | f q.1 = f q.2}.Finite :=
  hK.finite_doublePoints_of_injective_coprod_mfderiv hf himm fun q hq hfq ↦
    ContinuousLinearMap.injective_coprod_of_range_sup_eq_top
      (hdim.trans (two_mul _)).ge (h q hq hfq)

end TauCeti
