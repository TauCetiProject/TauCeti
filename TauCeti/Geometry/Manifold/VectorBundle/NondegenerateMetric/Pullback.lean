/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Pulling back nondegenerate metrics

Let `g` be a symmetric nondegenerate metric of class `C^k` on `N`, of any signature, and let
`f : M → N` be a map of class `C^(k+1)` whose differential is invertible at every point, for
instance a local diffeomorphism. The pullback
`(f^* g)_x(v, w) = g_{f x}(df_x v, df_x w)`
is a symmetric nondegenerate metric of class `C^k` on `M`, with the signature of `g` at the image
point. For smooth `g` and `f` it is the metric for which `f` is a local isometry.

An indefinite metric does not pull back to a nondegenerate metric along an immersion in general,
which is why the differential is assumed invertible here; the pullback of a Riemannian metric along
an immersion is `Bundle.ContMDiffRiemannianMetric.pullback`.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `pullback`: the pullback of a nondegenerate metric, with `pullback_apply`.
* `pullback_id` and `pullback_comp`: pulling back is functorial.
* `signature_pullback`: the pullback has the signature of the metric at the image point.
* `isLocalIsometry_pullback`: a smooth map with invertible differentials is a local isometry from
  the pullback of a smooth metric to that metric, and `IsLocalIsometry.eq_pullback`: the pullback
  is the only such metric.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3.
* `TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic`: the pullback of a Riemannian metric, whose
  smoothness statement for bilinear forms is used here.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {k : ℕ∞ω} {f : M → N}

/-- The pullback of a nondegenerate metric `g` of class `C^k` along a map `f` of class `C^(k+1)`
with invertible differentials: at `x` it pairs `v` and `w` as `g` pairs `df_x v` and `df_x w`. -/
def pullback (g : ContMDiffNondegenerateMetric (I := J) (M := N) k)
    (hf : ContMDiff I J (k + 1) f) (hdf : ∀ x, (mfderiv I J f x).IsInvertible) :
    ContMDiffNondegenerateMetric (I := I) (M := M) k where
  toContMDiffSection :=
    ⟨fun x ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((g (f x)).comp (mfderiv I J f x)),
      fun x ↦ contMDiffAt_bilinearForm_pullback (g.contMDiff (f x)) (hf x)⟩
  -- The section above coerces to the family of pulled-back forms by definition, so the fibrewise
  -- laws are proved for that family and then supplied with `exact`.
  symm x := by
    have key : ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
        ((g (f x)).comp (mfderiv I J f x))).toBilinForm.IsSymm :=
      ⟨fun v w ↦ g.apply_comm (f x) _ _⟩
    exact key
  nondegenerate x := by
    -- The pulled-back form is the congruence of the target form by the inverse differential.
    have key : ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
        ((g (f x)).comp (mfderiv I J f x))).toBilinForm.Nondegenerate := by
      obtain ⟨D, hD⟩ := hdf x
      convert (g.nondegenerate (f x)).congr D.symm.toLinearEquiv using 1
      ext v w
      simp only [← hD, ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe,
        LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.toLinearEquiv_symm,
        LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact key

variable (g : ContMDiffNondegenerateMetric (I := J) (M := N) k)
  (hf : ContMDiff I J (k + 1) f) (hdf : ∀ x, (mfderiv I J f x).IsInvertible)

/-- The pullback metric pairs two tangent vectors as `g` pairs their images under the
differential. -/
@[simp]
theorem pullback_apply (x : M) (v w : TangentSpace I x) :
    g.pullback hf hdf x v w = g (f x) (mfderiv I J f x v) (mfderiv I J f x w) :=
  (rfl)

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem pullback_id (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (hf : ContMDiff I I (k + 1) (id : M → M))
    (hdf : ∀ x, (mfderiv I I (id : M → M) x).IsInvertible) : g.pullback hf hdf = g :=
  ext fun x v w ↦ by
    simp only [pullback_apply, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

/-- Pulling back along a composite is pulling back successively. -/
theorem pullback_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    (g : ContMDiffNondegenerateMetric (I := K) (M := P) k) {f' : N → P}
    (hf' : ContMDiff J K (k + 1) f') (hdf' : ∀ y, (mfderiv J K f' y).IsInvertible) :
    (g.pullback hf' hdf').pullback hf hdf =
      g.pullback (hf'.comp hf) fun x ↦ isInvertible_mfderiv_comp (hdf' (f x)) (hdf x) :=
  ext fun x v w ↦ by
    simp only [pullback_apply, Function.comp_apply,
      mfderiv_comp_apply x (mdifferentiableAt_of_isInvertible_mfderiv (hdf' (f x)))
        (mdifferentiableAt_of_isInvertible_mfderiv (hdf x))]

/-- The signature of the pullback metric at `x` is the signature of `g` at `f x`. -/
@[simp]
theorem signature_pullback (x : M) :
    (g.pullback hf hdf).signature x = g.signature (f x) := by
  obtain ⟨D, hD⟩ := hdf x
  have hequiv : QuadraticMap.Equivalent (g.pullback hf hdf x).toBilinForm.toQuadraticMap
      (g (f x)).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := D.toLinearEquiv
       map_app' := fun v ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          pullback_apply, ← hD, LinearEquiv.toFun_eq_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
          ContinuousLinearEquiv.coe_coe] }⟩
  exact Prod.ext (by rw [signature_fst, signature_fst, hequiv.sigPos_eq])
    (by rw [signature_snd, signature_snd, hequiv.sigNeg_eq])

/-- A smooth map with invertible differentials is a local isometry from the pullback of a smooth
nondegenerate metric to that metric. -/
theorem isLocalIsometry_pullback (g : ContMDiffNondegenerateMetric (I := J) (M := N))
    (hf : ContMDiff I J ∞ f) (hdf : ∀ x, (mfderiv I J f x).IsInvertible) :
    (g.pullback (hf.of_le (by simp)) hdf).IsLocalIsometry g f where
  contMDiff := hf
  isInvertible_mfderiv := hdf
  apply_mfderiv _ _ _ := (pullback_apply ..).symm

/-- If `f` is a local isometry from `g` to `g'`, then `g` is the pullback of `g'` along `f`. -/
theorem IsLocalIsometry.eq_pullback {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} (h : g.IsLocalIsometry g' f) :
    g = g'.pullback (h.contMDiff.of_le (by simp)) h.isInvertible_mfderiv :=
  ext fun x v w ↦ (h.apply_mfderiv x v w).symm

end TauCeti.Manifold.ContMDiffNondegenerateMetric
