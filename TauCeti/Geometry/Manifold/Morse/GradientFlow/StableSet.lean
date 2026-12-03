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
  (`TauCeti.negGradientStableSet_comp_riemannianIsometry`). On the way, `Φ` maps maximal
  trajectories to maximal trajectories, `Φ (γ_{f ∘ Φ, x} t) = γ_{f, Φ x} t`
  (`TauCeti.RiemannianIsometry.apply_maximalIntegralCurve_neg_mgradient_comp`), with the same
  maximal intervals (`TauCeti.RiemannianIsometry.maximalIntegralCurveInterval_neg_mgradient_comp`).
* **Products.** For the product metric on `M × N`, the gradient of `f(x) + g(y)` is the pair of
  gradients, so the negative gradient flow of `f(x) + g(y)` is the product of the two flows, run
  with the same time (`TauCeti.maximalIntegralCurve_neg_mgradient_comp_fst_add_comp_snd`), on the
  intersection of their maximal intervals
  (`TauCeti.maximalIntegralCurveInterval_neg_mgradient_comp_fst_add_comp_snd`). Hence the stable
  set of `C × D` is the product of the stable sets of `C` and of `D`
  (`TauCeti.negGradientStableSet_comp_fst_add_comp_snd`).

For the norm square of a moment map of a Hamiltonian torus action, these are the naturality of its
stable strata under equivariant symplectic isometries and their compatibility with products of
Hamiltonian spaces.

No compactness or completeness is assumed: the identities hold for trajectories that leave every
compact set as well.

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
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-! ### Riemannian isometries -/

namespace RiemannianIsometry

variable [IsManifold I 1 M] (Φ : RiemannianIsometry I J M N) {f : N → ℝ}

/-- **A Riemannian isometry preserves maximal intervals of negative gradient trajectories.** The
maximal trajectory of `-grad f` through `Φ x` is defined exactly when that of `-grad (f ∘ Φ)`
through `x` is. -/
theorem maximalIntegralCurveInterval_neg_mgradient_comp [IsManifold J 1 N]
    (hf : MDifferentiable J 𝓘(ℝ) f) (x : M) :
    maximalIntegralCurveInterval (-mgradient I (f ∘ Φ)) x =
      maximalIntegralCurveInterval (-mgradient J f) (Φ x) :=
  (Φ.toDiffeomorph.maximalIntegralCurveInterval_apply (by simp)
    (fun y ↦ Φ.isLocalRiemannianIsometry.mfderiv_neg_mgradient_comp (hf (Φ y))) x).symm

variable [T2Space N] [IsManifold J 2 N] [BoundarylessManifold J N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **A Riemannian isometry carries negative gradient trajectories to negative gradient
trajectories.** For a `C²` function `f` and a `C¹` metric, `Φ` maps the maximal trajectory of
`-grad (f ∘ Φ)` through `x` onto the maximal trajectory of `-grad f` through `Φ x`, at every time.
Outside the maximal interval both sides take the junk value `Φ x`. -/
theorem apply_maximalIntegralCurve_neg_mgradient_comp (hf : ContMDiff J 𝓘(ℝ) 2 f) (x : M)
    (t : ℝ) :
    Φ (maximalIntegralCurve (-mgradient I (f ∘ Φ)) x t) =
      maximalIntegralCurve (-mgradient J f) (Φ x) t := by
  simpa only [flowOf_apply, coe_toDiffeomorph] using
    Φ.toDiffeomorph.apply_flowOf (X := -mgradient I (f ∘ Φ)) (by simp)
      (contMDiff_neg_mgradient_one hf)
      (fun y ↦ Φ.isLocalRiemannianIsometry.mfderiv_neg_mgradient_comp
        (hf.mdifferentiable two_ne_zero (Φ y))) t x

end RiemannianIsometry

section Isometry

variable [T2Space N] [IsManifold J 2 N] [BoundarylessManifold J N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **Naturality of stable sets under isometries.** For a Riemannian isometry `Φ : M → N` and a
`C²` function `f` on `N`, a point `x` lies in the stable set of `Φ⁻¹(C)` for the negative gradient
flow of `f ∘ Φ` exactly when `Φ x` lies in the stable set of `C` for the negative gradient flow of
`f`: `Φ` conjugates the two flows. -/
theorem negGradientStableSet_comp_riemannianIsometry [IsManifold I 1 M]
    (Φ : RiemannianIsometry I J M N) {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ) 2 f) (C : Set N) :
    negGradientStableSet I (f ∘ Φ) (Φ ⁻¹' C) = Φ ⁻¹' negGradientStableSet J f C := by
  ext x
  have hcurve : maximalIntegralCurve (-mgradient J f) (Φ x) =
      Φ ∘ maximalIntegralCurve (-mgradient I (f ∘ Φ)) x :=
    funext fun t ↦ (Φ.apply_maximalIntegralCurve_neg_mgradient_comp hf x t).symm
  have hind := Φ.toDiffeomorph.toHomeomorph.isInducing
  simp only [mem_preimage, mem_negGradientStableSet,
    ← Φ.maximalIntegralCurveInterval_neg_mgradient_comp (hf.mdifferentiable two_ne_zero), hcurve]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p, hp, hxp⟩ ↦ ⟨Φ p, hp, hind.tendsto_nhds_iff.mp hxp⟩, ?_⟩
  rintro ⟨q, hq, hxq⟩
  obtain ⟨p, rfl⟩ := EquivLike.surjective Φ q
  exact ⟨p, hq, hind.tendsto_nhds_iff.mpr hxq⟩

end Isometry

/-! ### Products -/

section Prod

open scoped TauCeti

/-- **The maximal interval of a separated sum.** In the product metric, the maximal negative
gradient trajectory of `f ∘ Prod.fst + g ∘ Prod.snd` through `(x, y)` is defined exactly where
those of `f` through `x` and of `g` through `y` both are. -/
theorem maximalIntegralCurveInterval_neg_mgradient_comp_fst_add_comp_snd [IsManifold I 1 M]
    [IsManifold J 1 N] {f : M → ℝ} {g : N → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable J 𝓘(ℝ) g) (x : M) (y : N) :
    maximalIntegralCurveInterval (-mgradient (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd)) (x, y) =
      maximalIntegralCurveInterval (-mgradient I f) x ∩
        maximalIntegralCurveInterval (-mgradient J g) y := by
  rw [mgradient_comp_fst_add_comp_snd hf hg, ← prodVectorField_neg,
    maximalIntegralCurveInterval_prodVectorField]

variable [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [T2Space N] [IsManifold J 2 N] [BoundarylessManifold J N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **The negative gradient flow of a separated sum is the product of the flows.** For `C²`
functions `f` and `g` and `C¹` metrics, at every time where it is defined, the maximal negative
gradient trajectory of `f ∘ Prod.fst + g ∘ Prod.snd` through `(x, y)`, in the product metric, is
the pair of the maximal negative gradient trajectories of `f` through `x` and of `g` through `y`. -/
theorem maximalIntegralCurve_neg_mgradient_comp_fst_add_comp_snd {f : M → ℝ} {g : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff J 𝓘(ℝ) 2 g) {x : M} {y : N} {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (-mgradient I f) x ∩
      maximalIntegralCurveInterval (-mgradient J g) y) :
    maximalIntegralCurve (-mgradient (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd)) (x, y) t =
      (maximalIntegralCurve (-mgradient I f) x t, maximalIntegralCurve (-mgradient J g) y t) := by
  rw [← maximalIntegralCurveInterval_prodVectorField] at ht
  rw [mgradient_comp_fst_add_comp_snd (hf.mdifferentiable two_ne_zero)
    (hg.mdifferentiable two_ne_zero), ← prodVectorField_neg,
    maximalIntegralCurve_prodVectorField (contMDiff_neg_mgradient_one hf)
      (contMDiff_neg_mgradient_one hg) ht]

/-- **Stable sets of a sum on a product.** For the product metric on `M × N` and `C²` functions
`f` on `M` and `g` on `N`, the stable set of `C × D` for the negative gradient flow of
`f(x) + g(y)` is the product of the stable set of `C` for `f` and the stable set of `D` for `g`:
the flow of `-grad (f(x) + g(y))` is the product of the flows of `-grad f` and `-grad g`. -/
theorem negGradientStableSet_comp_fst_add_comp_snd {f : M → ℝ} {g : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff J 𝓘(ℝ) 2 g) (C : Set M) (D : Set N) :
    negGradientStableSet (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd) (C ×ˢ D) =
      negGradientStableSet I f C ×ˢ negGradientStableSet J g D := by
  ext ⟨x, y⟩
  simp only [mem_prod, mem_negGradientStableSet,
    maximalIntegralCurveInterval_neg_mgradient_comp_fst_add_comp_snd
      (hf.mdifferentiable two_ne_zero) (hg.mdifferentiable two_ne_zero), subset_inter_iff]
  -- On `[0, ∞)` the trajectory of the separated sum is the pair of trajectories of `f` and `g`.
  have hcurve (h₁ : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient I f) x)
      (h₂ : Ici 0 ⊆ maximalIntegralCurveInterval (-mgradient J g) y) :
      (fun t ↦ (maximalIntegralCurve (-mgradient I f) x t,
        maximalIntegralCurve (-mgradient J g) y t)) =ᶠ[atTop]
      maximalIntegralCurve (-mgradient (I.prod J) (f ∘ Prod.fst + g ∘ Prod.snd)) (x, y) :=
    (eventually_ge_atTop 0).mono fun t ht ↦
      (maximalIntegralCurve_neg_mgradient_comp_fst_add_comp_snd hf hg ⟨h₁ ht, h₂ ht⟩).symm
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨p, q⟩, ⟨hp, hq⟩, hconv⟩
    have hconv' := hconv.congr' (hcurve h₁ h₂).symm
    rw [nhds_prod_eq, tendsto_prod_iff'] at hconv'
    exact ⟨⟨h₁, p, hp, hconv'.1⟩, h₂, q, hq, hconv'.2⟩
  · rintro ⟨⟨h₁, p, hp, hxp⟩, h₂, q, hq, hyq⟩
    exact ⟨⟨h₁, h₂⟩, (p, q), ⟨hp, hq⟩, (hxp.prodMk_nhds hyq).congr' (hcurve h₁ h₂)⟩

end Prod

end TauCeti
