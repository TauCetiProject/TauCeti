/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.GradientFlow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Gradient
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry

/-!
# Stable sets of negative gradient flows under isometries and products

Let `f` be a `C²` function on a Hausdorff boundaryless manifold with a `C¹` Riemannian metric. The
stable set of a set `C` for the negative gradient flow of `f` (`TauCeti.negGradientStableSet`) is
the set of points whose trajectory of `-grad f` exists for all positive time and converges to a
point of `C`. It depends on the metric through the gradient, and this file records how it behaves
under the two operations that preserve all the data involved.

* **Isometries.** A Riemannian isometry `Φ : M → N` carries the gradient of `f ∘ Φ` to the gradient
  of `f`, so it conjugates the two negative gradient flows. Hence the stable set of `Φ⁻¹(C)` for
  `f ∘ Φ` is the preimage of the stable set of `C` for `f`
  (`TauCeti.negGradientStableSet_comp_riemannianIsometry`).
* **Products.** For the product metric on `M × N`, the gradient of `f(x) + g(y)` is the pair of
  gradients, so the negative gradient flow of `f(x) + g(y)` is the product of the two flows, run
  with the same time. Hence the stable set of `C × D` is the product of the stable sets of `C` and
  of `D` (`TauCeti.negGradientStableSet_comp_fst_add_comp_snd`).

For the norm square of a moment map of a Hamiltonian torus action, these are the naturality of its
stable strata under equivariant symplectic isometries and their compatibility with products of
Hamiltonian spaces.

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (the stable strata of the norm square of a moment map).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 9.13 (naturality of flows).
-/

public section

open Bundle Filter Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J 2 N]
  [BoundarylessManifold J N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **Naturality of stable sets under isometries.** For a Riemannian isometry `Φ : M → N` and a
`C²` function `f` on `N`, a point `x` lies in the stable set of `Φ⁻¹(C)` for the negative gradient
flow of `f ∘ Φ` exactly when `Φ x` lies in the stable set of `C` for the negative gradient flow of
`f`: `Φ` conjugates the two flows. -/
theorem negGradientStableSet_comp_riemannianIsometry [IsManifold I 1 M]
    (Φ : RiemannianIsometry I J M N) {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ) 2 f) (C : Set N) :
    negGradientStableSet I (f ∘ Φ) (Φ ⁻¹' C) = Φ ⁻¹' negGradientStableSet J f C := by
  -- The differential of `Φ` carries `-grad (f ∘ Φ)` to `-grad f`.
  have hXY (x : M) : mfderiv I J Φ.toDiffeomorph x ((-mgradient I (f ∘ Φ)) x) =
      (-mgradient J f) (Φ.toDiffeomorph x) := by
    rw [Pi.neg_apply, map_neg, RiemannianIsometry.coe_toDiffeomorph,
      Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp (hf.mdifferentiable two_ne_zero _),
      Pi.neg_apply]
  have hint (x : M) := Φ.toDiffeomorph.maximalIntegralCurveInterval_apply (by simp) hXY x
  have hcurve (x : M) : Φ ∘ maximalIntegralCurve (-mgradient I (f ∘ Φ)) x =
      maximalIntegralCurve (-mgradient J f) (Φ x) := funext fun t ↦ by
    simpa only [flowOf_apply, RiemannianIsometry.coe_toDiffeomorph, Function.comp_apply] using
      Φ.toDiffeomorph.apply_flowOf (by simp) (contMDiff_neg_mgradient_one hf) hXY t x
  ext x
  simp only [mem_negGradientStableSet, mem_preimage, ← hcurve x]
  rw [← RiemannianIsometry.coe_toDiffeomorph, hint x]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp, hlim⟩ ↦ ⟨Φ p, hp, ?_⟩, fun ⟨q, hq, hlim⟩ ↦ ?_⟩
  · exact (Φ.toDiffeomorph.continuous.tendsto p).comp hlim
  · -- Composing with the inverse of `Φ` recovers the trajectory in `M`.
    refine ⟨Φ.toDiffeomorph.symm q, by simpa using hq, ?_⟩
    have h := (Φ.toDiffeomorph.symm.continuous.tendsto q).comp hlim
    simpa only [Function.comp_def, Diffeomorph.symm_apply_apply] using h

section Prod

open scoped TauCeti

variable [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Stable sets of a sum on a product.** For the product metric on `M × N` and `C²` functions
`f` on `M` and `g` on `N`, the stable set of `C × D` for the negative gradient flow of
`f(x) + g(y)` is the product of the stable set of `C` for `f` and the stable set of `D` for `g`:
the flow of `-grad (f(x) + g(y))` is the product of the flows of `-grad f` and `-grad g`. -/
theorem negGradientStableSet_comp_fst_add_comp_snd {f : M → ℝ} {g : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff J 𝓘(ℝ) 2 g) (C : Set M) (D : Set N) :
    negGradientStableSet (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) (C ×ˢ D) =
      negGradientStableSet I f C ×ˢ negGradientStableSet J g D := by
  have hgrad : -mgradient (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) =
      prodVectorField (-mgradient I f) (-mgradient J g) := by
    rw [mgradient_comp_fst_add_comp_snd (hf.mdifferentiable two_ne_zero)
      (hg.mdifferentiable two_ne_zero), prodVectorField_neg]
  ext ⟨x, y⟩
  simp only [mem_negGradientStableSet, mem_prod, hgrad,
    maximalIntegralCurveInterval_prodVectorField, subset_inter_iff, Prod.exists]
  -- Once both trajectories exist for all positive time, the trajectory in `M × N` is their pair.
  have heq (h₁ : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
      (h₂ : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient J g) y) :
      maximalIntegralCurve (prodVectorField (-mgradient I f) (-mgradient J g)) (x, y) =ᶠ[atTop]
        fun t ↦ (maximalIntegralCurve (-mgradient I f) x t,
          maximalIntegralCurve (-mgradient J g) y t) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine maximalIntegralCurve_prodVectorField (contMDiff_neg_mgradient_one hf)
      (contMDiff_neg_mgradient_one hg) ?_
    rw [maximalIntegralCurveInterval_prodVectorField]
    exact ⟨h₁ ht, h₂ ht⟩
  constructor
  · rintro ⟨⟨h₁, h₂⟩, p, q, ⟨hp, hq⟩, hlim⟩
    rw [tendsto_congr' (heq h₁ h₂), nhds_prod_eq, tendsto_prod_iff'] at hlim
    exact ⟨⟨h₁, p, hp, hlim.1⟩, ⟨h₂, q, hq, hlim.2⟩⟩
  · rintro ⟨⟨h₁, p, hp, hp'⟩, ⟨h₂, q, hq, hq'⟩⟩
    refine ⟨⟨h₁, h₂⟩, p, q, ⟨hp, hq⟩, ?_⟩
    rw [tendsto_congr' (heq h₁ h₂), nhds_prod_eq]
    exact hp'.prodMk hq'

end Prod

end TauCeti
