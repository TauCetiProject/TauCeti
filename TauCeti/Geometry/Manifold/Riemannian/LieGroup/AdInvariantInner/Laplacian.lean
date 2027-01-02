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
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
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
* `TauCeti.AdInvariantInner.laplacian_congr_of_eventuallyEq`: `Δ f` at a point depends only on `f`
  near that point.

## References

* M. Liao, *Lévy Processes in Lie Groups*, Cambridge Tracts in Mathematics 162, Cambridge
  University Press, 2004, Propositions 2.5 and 2.6.
-/

public section

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti.AdInvariantInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : AdInvariantInner I G)

/-- The Laplacian is a local operator: two functions that agree near a point have the same Laplacian
there. No differentiability is needed. -/
theorem laplacian_congr_of_eventuallyEq {f f' : G → F} {g : G} (h : f =ᶠ[𝓝 g] f') :
    B.laplacian f g = B.laplacian f' g := by
  have hD (X : GroupLieAlgebra I G) {u u' : G → F} (hu : u =ᶠ[𝓝 g] u') :
      frameDeriv I mulInvariantVectorField X u =ᶠ[𝓝 g]
        frameDeriv I mulInvariantVectorField X u' :=
    hu.eventuallyEq_nhds.mono fun x hx ↦ by rw [frameDeriv_apply, frameDeriv_apply, hx.mvfderiv_eq]
  simp only [laplacian_def, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (hD _ (hD _ h)).eq_of_nhds

/-- A function that is `C²` at a point agrees near that point with a `C²` function on the whole
group. -/
private theorem exists_contMDiff_eventuallyEq {f : G → F} {g : G}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f g) : ∃ f' : G → F, ContMDiff I 𝓘(ℝ, F) 2 f' ∧ f' =ᶠ[𝓝 g] f := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨U, hU, hfU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hf
  obtain ⟨f', hf'⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := 2) hfU hU
  exact ⟨f', f'.contMDiff, hf'⟩

/-- **The Laplacian of an invariant inner product is the Laplace–Beltrami operator** of its
bi-invariant metric: `Δ f = div grad f` at every point where `f` is `C²`. -/
theorem laplacian_eq_laplaceBeltrami {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f g) :
    letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
    B.laplacian f g = Manifold.laplaceBeltrami I f g := by
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
  obtain ⟨f', hf', h⟩ := exists_contMDiff_eventuallyEq hf
  let b := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  have hb (i j) : B.form (b.toBasis i) (b.toBasis j) = if i = j then 1 else 0 := by
    rw [← leftInvariantMetric_inner_one (m := ∞) (n := ∞) (by simp) B.form B.symm B.pos,
      ← ContMDiffRiemannianMetric.inner_riemannianBundle, OrthonormalBasis.coe_toBasis]
    exact b.inner_eq_ite i j
  rw [B.laplacian_congr_of_eventuallyEq h.symm,
    Manifold.laplaceBeltrami_congr_of_eventuallyEq I hf h.symm,
    Manifold.laplaceBeltrami_eq_sum_frameDeriv_mulInvariantVectorField
      (inner_mulInvariantVectorField_leftInvariantMetric (by simp) B.form B.symm B.pos)
      B.lieInvariant_inner_metric b hf'.contMDiffAt,
    B.laplacian_eq_sum b.toBasis hb hf', Finset.sum_apply]
  simp only [OrthonormalBasis.coe_toBasis]

/-- For complex functions, the nonnegative Laplacian `-div grad` of the bi-invariant metric of an
invariant inner product is minus its Laplacian, at every point where the function is `C²`. -/
theorem complexNegLaplacian_eq_neg_laplacian {f : G → ℂ} {g : G}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) 2 f g) :
    letI : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
    Manifold.complexNegLaplacian I f g = -B.laplacian f g := by
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨B.metric.toRiemannianMetric⟩
  obtain ⟨f', hf', h⟩ := exists_contMDiff_eventuallyEq hf
  -- The Laplacian commutes with the real linear functionals `Re` and `Im`.
  have hL (L : ℂ →L[ℝ] ℝ) :
      L (B.laplacian f g) = Manifold.laplaceBeltrami I (fun y ↦ L (f y)) g := by
    calc L (B.laplacian f g) = L (B.laplacian f' g) := by
          rw [B.laplacian_congr_of_eventuallyEq h]
      _ = B.laplacian (L ∘ f') g := (congrFun (B.laplacian_clm_comp L hf') g).symm
      _ = B.laplacian (fun y ↦ L (f y)) g := B.laplacian_congr_of_eventuallyEq (h.fun_comp L)
      _ = Manifold.laplaceBeltrami I (fun y ↦ L (f y)) g :=
          B.laplacian_eq_laplaceBeltrami (L.contMDiff.contMDiffAt.comp g hf)
  apply Complex.ext
  · rw [Complex.neg_re, Manifold.re_complexNegLaplacian]
    exact congrArg Neg.neg (hL Complex.reCLM).symm
  · rw [Complex.neg_im, Manifold.im_complexNegLaplacian]
    exact congrArg Neg.neg (hL Complex.imCLM).symm

end TauCeti.AdInvariantInner
