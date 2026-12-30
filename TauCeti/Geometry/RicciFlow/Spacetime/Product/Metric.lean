/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.Product.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.WarpedBilinear

/-!
# The Riemannian metric of an ordinary product spacetime

A jointly smooth family `g(t)` defines the metric `dt² + g(t)` on `ℝ × M`. Its time vector
has unit length and is orthogonal to the horizontal tangent space. Pulling the metric back
along a time slice gives the original metric of that slice.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 14.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

local notation "J" => ModelWithCorners.prod 𝓘(ℝ) I
local notation "gℝ" => ContMDiffRiemannianMetric.toRiemannianMetric (riemannianMetricVectorSpace ℝ)

private theorem contMDiff_productSpacetimeMetric_inner (hg : IsSmoothMetricFamilyOn g univ) :
    ContMDiff J ((J).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
        (E := fun q ↦ TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)
        p ((RiemannianMetric.prodTangentSpace gℝ (g p.1).toRiemannianMetric).inner p)) := by
  have hb : ContMDiff J (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).toRiemannianMetric.inner p.2)) :=
    TauCeti.isSmoothMetricFamilyOn_univ.mp hg
  have h := contMDiff_warpedProdTangentSpaceBilinear_of_family
    (b₁ := (gℝ).inner) (f := fun _ ↦ 1) (b := fun t ↦ (g t).toRiemannianMetric.inner)
    ((riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top) contMDiff_const hb
  have heq (p : ℝ × M) :
      warpedProdTangentSpaceBilinear (gℝ).inner (fun _ ↦ 1) (g p.1).toRiemannianMetric.inner p =
        (RiemannianMetric.prodTangentSpace gℝ (g p.1).toRiemannianMetric).inner p := by
    ext v w
    rw [warpedProdTangentSpaceBilinear_apply, RiemannianMetric.prodTangentSpace_inner,
      one_pow, one_mul]
  simpa only [heq] using h

/-- The metric `dt² + g(t)` on the ordinary product spacetime. -/
def productSpacetimeMetric (hg : IsSmoothMetricFamilyOn g univ) :
    ContMDiffRiemannianMetric J ∞ (ℝ × E) (TangentSpace J : ℝ × M → Type _) where
  inner p := (RiemannianMetric.prodTangentSpace gℝ (g p.1).toRiemannianMetric).inner p
  symm p := (RiemannianMetric.prodTangentSpace gℝ (g p.1).toRiemannianMetric).symm p
  pos p := (RiemannianMetric.prodTangentSpace gℝ (g p.1).toRiemannianMetric).pos p
  isVonNBounded p :=
    (RiemannianMetric.prodTangentSpace gℝ (g p.1).toRiemannianMetric).isVonNBounded p
  contMDiff := contMDiff_productSpacetimeMetric_inner hg

/-- The Riemannian bundle on the ordinary product spacetime. -/
abbrev productSpacetimeMetric.riemannianBundle (hg : IsSmoothMetricFamilyOn g univ) :
    RiemannianBundle (TangentSpace J : ℝ × M → Type _) :=
  ⟨(productSpacetimeMetric hg).toRiemannianMetric⟩

/-- The spacetime Riemannian bundle has the regularity needed for the Levi-Civita connection. -/
theorem productSpacetimeMetric.isContMDiffRiemannianBundle_one
    (hg : IsSmoothMetricFamilyOn g univ) :
    letI := productSpacetimeMetric.riemannianBundle hg
    IsContMDiffRiemannianBundle J 1 (ℝ × E) (TangentSpace J : ℝ × M → Type _) := by
  let := productSpacetimeMetric.riemannianBundle hg
  exact (Bundle.instIsContMDiffRiemannianBundle (productSpacetimeMetric hg)).of_le (by simp)

/-- The time components multiply and the spatial components pair with the slice metric. -/
@[simp]
theorem productSpacetimeMetric_inner (hg : IsSmoothMetricFamilyOn g univ)
    (p : ℝ × M) (v w : TangentSpace J p) :
    (productSpacetimeMetric hg).inner p v w =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1 +
        (g p.1).inner p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [productSpacetimeMetric, RiemannianMetric.prodTangentSpace_inner]
  exact congrArg (· + _) (Real.inner_apply _ _)

/-- The metric restricts to the slice metric on the horizontal tangent subspace. -/
theorem productSpacetimeMetric_inner_horizontal (hg : IsSmoothMetricFamilyOn g univ)
    (p : ℝ × M) (u v : productHorizontal I p) :
    (productSpacetimeMetric hg).inner p u.val v.val = productHorizontalInner g p u v := by
  rw [productSpacetimeMetric_inner, productHorizontalInner_def,
    mem_productHorizontal_iff.mp u.property]
  simp only [map_zero, zero_mul, zero_add, productHorizontalEquiv_apply,
    tangentSpaceProdEquiv_apply, TauCeti.mfderiv_snd_apply]

/-- Pairing with the time vector recovers the time component. -/
-- Use the time-vector formula before expanding the general spacetime inner product.
@[simp↓]
theorem productSpacetimeMetric_inner_productTimeVector (hg : IsSmoothMetricFamilyOn g univ)
    (p : ℝ × M) (v : TangentSpace J p) :
    (productSpacetimeMetric hg).inner p (productTimeVector I p) v =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 := by
  rw [productSpacetimeMetric_inner, tangentSpaceProdEquiv_productTimeVector]
  simp only [map_zero, zero_apply, add_zero]
  exact one_mul _

/-- The metric pulled back to a time slice is the given spatial metric at that time. -/
@[simp]
theorem productSpacetimeMetric_pullback [FiniteDimensional ℝ E]
    (hg : IsSmoothMetricFamilyOn g univ) (t : ℝ) :
    (productSpacetimeMetric hg).pullback (fun x : M ↦ (t, x))
      (contMDiff_const.prodMk contMDiff_id)
      (fun x ↦ by rw [mfderiv_prod_right]; exact LinearMap.inr_injective) = g t := by
  ext x v w
  have h (a : TangentSpace I x) :
      tangentSpaceProdEquiv (t, x)
        (mfderiv I J (fun y : M ↦ (t, y)) x a) = (0, a) := by
    rw [tangentSpaceProdEquiv_apply, mfderiv_prod_right]
    exact ContinuousLinearMap.inr_apply a
  rw [ContMDiffRiemannianMetric.pullback_inner, productSpacetimeMetric_inner, h v, h w]
  simp only [map_zero, zero_mul, zero_add]

end TauCeti.Manifold
