/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.Pullback
import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic

/-!
# Naturality of the curvature of nondegenerate metrics under local isometries

Let `f : M → N` be a local isometry from a nondegenerate metric `g` to a nondegenerate metric `g'`,
of any signature, with Levi-Civita connections `∇` and `∇'`. Then

`df_x (R(u, v) w) = R'(df_x u, df_x v) (df_x w)`,

the Ricci tensor and the Einstein tensor pull back in the same way, and the scalar curvatures agree.
In particular a metric locally isometric to a flat one is flat, and constant curvature is preserved.
The Riemannian case, for the metrics of Riemannian bundle instances, is deduced from this in
`TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLocalIsometry.mfderiv_curvatureTensor` and `IsLocalIsometry.ricciTensor_mfderiv`: naturality of
  the curvature tensor and of the Ricci tensor.
* `IsLocalIsometry.curvatureTensor_eq_zero_iff` and
  `IsLocalIsometry.curvatureTensor_eq_smul_apply_sub_iff`: flatness and constant curvature at a
  point are preserved and reflected.
* `IsLocalIsometry.scalarCurvature_map` and `IsLocalIsometry.einsteinTensor_mfderiv`: naturality of
  the scalar curvature and of the Einstein tensor.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3 (local isometries and curvature).
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}

namespace IsLocalIsometry

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}

/-- **Naturality of the curvature operator under local isometries**: for smooth vector fields `X`,
`Y`, `Z` on the target, `df_x (R(f^* X, f^* Y) (f^* Z)) = R'(X, Y) Z` at `f x`. -/
theorem mfderiv_curvatureOperator_mpullback (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov')
    {X Y Z : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mfderiv I J f x (cov.curvatureOperator
        (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x) =
      cov'.curvatureOperator X Y Z (f x) := by
  have : ContMDiffCovariantDerivative cov' ∞ :=
    h'.contMDiffCovariantDerivative le_rfl (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hd {W : Π y : N, TangentSpace J y} (hW : CMDiff ∞ (T% W)) (y : N) : MDiffAt (T% W) y :=
    hW.mdifferentiable (by simp) y
  have hpull {W : Π y : N, TangentSpace J y} :
      (fun y ↦ cov (mpullback I J f Z) y (mpullback I J f W y)) =
        mpullback I J f (fun y ↦ cov' Z y (W y)) :=
    funext fun y ↦ hf.mpullback_apply_mpullback_of_isLeviCivitaConnection h h' (hd hZ (f y))
  have hbracket : mlieBracket I (mpullback I J f X) (mpullback I J f Y) x =
      mpullback I J f (mlieBracket J X Y) x :=
    (mpullback_mlieBracket (hd hX (f x)) (hd hY (f x)) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [curvatureOperator_apply, curvatureOperator_apply, hpull, hpull, hbracket, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h h' (hd (cov'.contMDiff_apply hY hZ) _),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h h' (hd (cov'.contMDiff_apply hX hZ) _),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h h' (hd hZ _),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

variable [T2Space M] [T2Space N] [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative cov' ∞]

/-- **Naturality of the curvature tensor under local isometries** of nondegenerate metrics:
`df_x (R(u, v) w) = R'(df_x u, df_x v) (df_x w)`. -/
theorem mfderiv_curvatureTensor (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov') (x : M)
    (u v w : TangentSpace I x) :
    mfderiv I J f x (cov.curvatureTensor x u v w) =
      cov'.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w) := by
  obtain ⟨X, hX, hXu, hXf⟩ :=
    VectorField.exists_contMDiff_mpullback_apply_eq (hf.isInvertible_mfderiv x) u
  obtain ⟨Y, hY, hYv, hYf⟩ :=
    VectorField.exists_contMDiff_mpullback_apply_eq (hf.isInvertible_mfderiv x) v
  obtain ⟨Z, hZ, hZw, hZf⟩ :=
    VectorField.exists_contMDiff_mpullback_apply_eq (hf.isInvertible_mfderiv x) w
  rw [← hXf, ← hYf, ← hZf, curvatureTensor_apply _ _ hX hY hZ, ← hXu, ← hYv, ← hZw,
    curvatureTensor_apply _ _ (hf.contMDiff_mpullback hX) (hf.contMDiff_mpullback hY)
      (hf.contMDiff_mpullback hZ)]
  exact hf.mfderiv_curvatureOperator_mpullback h h' hX hY hZ x

/-- Vanishing of the curvature tensor is preserved and reflected by a local isometry of
nondegenerate metrics. -/
theorem curvatureTensor_eq_zero_iff (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov') (x : M) :
    cov'.curvatureTensor (f x) = 0 ↔ cov.curvatureTensor x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> ext u v w
  · apply (hf.isInvertible_mfderiv x).injective
    simp [hf.mfderiv_curvatureTensor h h', hx]
  · obtain ⟨u, rfl⟩ := (hf.isInvertible_mfderiv x).surjective u
    obtain ⟨v, rfl⟩ := (hf.isInvertible_mfderiv x).surjective v
    obtain ⟨w, rfl⟩ := (hf.isInvertible_mfderiv x).surjective w
    simp [← hf.mfderiv_curvatureTensor h h', hx]

/-- Constant curvature `κ` at a point, in the form `R(u, v) w = κ (g(v, w) u - g(u, w) v)`, is
preserved and reflected by a local isometry of nondegenerate metrics. -/
theorem curvatureTensor_eq_smul_apply_sub_iff (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov') (x : M) (κ : ℝ) :
    (∀ u v w : TangentSpace J (f x),
      cov'.curvatureTensor (f x) u v w = κ • (g' (f x) v w • u - g' (f x) u w • v)) ↔
    ∀ u v w : TangentSpace I x,
      cov.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) := by
  have hsurj := (hf.isInvertible_mfderiv x).surjective
  simp only [hsurj.forall, ← hf.mfderiv_curvatureTensor h h', hf.apply_mfderiv, ← map_smul,
    ← map_sub, (hf.isInvertible_mfderiv x).injective.eq_iff]

/-- **Naturality of the Ricci tensor under local isometries** of nondegenerate metrics:
`Ric'(df_x u, df_x v) = Ric(u, v)`. -/
theorem ricciTensor_mfderiv (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov') (x : M)
    (u v : TangentSpace I x) :
    cov'.ricciTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) = cov.ricciTensor x u v := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  have he' (z : TangentSpace I x) : mfderiv I J f x z = e z := by
    rw [← he, ContinuousLinearEquiv.coe_coe]
  rw [ricciTensor_apply, ricciTensor_apply, ← LinearMap.trace_conj' _ e.toLinearEquiv]
  congr 1
  ext z
  obtain ⟨z, rfl⟩ := e.surjective z
  have := hf.mfderiv_curvatureTensor h h' x z u v
  simp only [he'] at this
  simp [LinearEquiv.conj_apply, he', this]

/-- A local isometry of nondegenerate metrics preserves the scalar curvature. -/
theorem scalarCurvature_map (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov') (x : M) :
    g'.scalarCurvature cov' (f x) = g.scalarCurvature cov x := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  have he' (z : TangentSpace I x) : mfderiv I J f x z = e z := by
    rw [← he, ContinuousLinearEquiv.coe_coe]
  rw [scalarCurvature_def, scalarCurvature_def]
  refine LinearMap.BilinForm.traceOf_eq_of_linearEquiv _ e.toLinearEquiv _ _ (fun v w ↦ ?_)
    fun v w ↦ ?_
  · simpa only [he', ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv] using hf.apply_mfderiv x v w
  · simpa only [he', ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv] using hf.ricciTensor_mfderiv h h' x v w

/-- **Naturality of the Einstein tensor under local isometries** of nondegenerate metrics:
`G'(df_x u, df_x v) = G(u, v)`. -/
theorem einsteinTensor_mfderiv (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov') (x : M)
    (u v : TangentSpace I x) :
    g'.einsteinTensor cov' (f x) (mfderiv I J f x u) (mfderiv I J f x v) =
      g.einsteinTensor cov x u v := by
  rw [einsteinTensor_apply, einsteinTensor_apply, hf.ricciTensor_mfderiv h h',
    hf.scalarCurvature_map h h', hf.apply_mfderiv]

end IsLocalIsometry

end TauCeti.Manifold.ContMDiffNondegenerateMetric
