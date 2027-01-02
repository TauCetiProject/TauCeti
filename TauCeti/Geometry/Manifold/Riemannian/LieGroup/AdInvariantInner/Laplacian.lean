/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex.Basic
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdInvariantInner.Metric
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdjointInvariant
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Laplacian

/-!
# The Laplacian of an invariant inner product is the Laplace–Beltrami operator

Let `B` be an `Ad`-invariant inner product on the Lie algebra of a finite-dimensional Lie group
`G`. Its Laplacian `Δ = ∑ᵢ R_{Xᵢ} ^ 2`, the sum of the squares of the left-invariant vector fields
of a `B`-orthonormal basis (`TauCeti.AdInvariantInner.laplacian`), is the Laplace–Beltrami operator
`div grad` of the bi-invariant Riemannian metric of `B` (`TauCeti.AdInvariantInner.metric`). For
complex functions, `-Δ` is the nonnegative Laplacian `TauCeti.Manifold.complexNegLaplacian`.

Both statements hold at every point where the function is `C²`. The group need not be compact or
connected.

## Main results

* `TauCeti.AdInvariantInner.laplacian_eq_laplaceBeltrami`: `Δ f = div grad f` for real `f`.
* `TauCeti.AdInvariantInner.complexNegLaplacian_eq_neg_laplacian`: for complex `f`, the
  nonnegative Laplacian of `f` is `-Δ f`.

## References

* M. Liao, *Lévy Processes in Lie Groups*, Cambridge Tracts in Mathematics 162, Cambridge
  University Press, 2004, Chapter 2.
-/

public section

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti.AdInvariantInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (B : AdInvariantInner I G)

/-- **The Laplacian of an invariant inner product is the Laplace–Beltrami operator** of its
bi-invariant metric: `Δ f = div grad f` at every point where `f` is `C²`. -/
theorem laplacian_eq_laplaceBeltrami {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f g) :
    letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
    B.laplacian f g = Manifold.laplaceBeltrami I f g := by
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- Replace `f` by a globally `C²` function, for which the basis formula holds.
  obtain ⟨f', h⟩ := ContMDiffAt.exists_contMDiffMap_eventuallyEq (n := 2) hf (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  have hb (i j) : B.form (b.toBasis i) (b.toBasis j) = if i = j then 1 else 0 := by
    rw [← leftInvariantMetric_inner_one (m := ∞) (n := ∞) (by simp) B.form B.symm B.pos,
      ← ContMDiffRiemannianMetric.inner_riemannianBundle, OrthonormalBasis.coe_toBasis]
    exact b.inner_eq_ite i j
  rw [B.laplacian_congr_of_eventuallyEq h.symm,
    Manifold.laplaceBeltrami_congr_of_eventuallyEq I hf h.symm,
    Manifold.laplaceBeltrami_eq_sum_frameDeriv_mulInvariantVectorField
      (inner_mulInvariantVectorField_leftInvariantMetric (by simp) B.form B.symm B.pos)
      (B.form.lieInvariant_inner_leftInvariantMetric B.symm B.pos B.ad_invariant) b
      f'.contMDiff.contMDiffAt,
    B.laplacian_eq_sum b.toBasis hb f'.contMDiff, Finset.sum_apply]
  simp only [OrthonormalBasis.coe_toBasis]

/-- For complex functions, the nonnegative Laplacian `-div grad` of the bi-invariant metric of an
invariant inner product is minus its Laplacian, at every point where the function is `C²`. -/
theorem complexNegLaplacian_eq_neg_laplacian {f : G → ℂ} {g : G}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) 2 f g) :
    letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
    Manifold.complexNegLaplacian I f g = -B.laplacian f g := by
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨f', h⟩ := ContMDiffAt.exists_contMDiffMap_eventuallyEq (n := 2) hf (by simp)
  -- The Laplacian commutes with the real linear functionals `Re` and `Im`.
  have hL (L : ℂ →L[ℝ] ℝ) :
      L (B.laplacian f g) = Manifold.laplaceBeltrami I (fun y ↦ L (f y)) g := by
    calc L (B.laplacian f g) = L (B.laplacian f' g) := by
          rw [B.laplacian_congr_of_eventuallyEq h]
      _ = B.laplacian (L ∘ f') g := (congrFun (B.laplacian_clm_comp L f'.contMDiff) g).symm
      _ = B.laplacian (fun y ↦ L (f y)) g := B.laplacian_congr_of_eventuallyEq (h.fun_comp L)
      _ = Manifold.laplaceBeltrami I (fun y ↦ L (f y)) g :=
          B.laplacian_eq_laplaceBeltrami (L.contMDiff.contMDiffAt.comp g hf)
  apply Complex.ext
  · rw [Complex.neg_re, Manifold.re_complexNegLaplacian]
    exact congrArg Neg.neg (hL Complex.reCLM).symm
  · rw [Complex.neg_im, Manifold.im_complexNegLaplacian]
    exact congrArg Neg.neg (hL Complex.imCLM).symm

end TauCeti.AdInvariantInner
