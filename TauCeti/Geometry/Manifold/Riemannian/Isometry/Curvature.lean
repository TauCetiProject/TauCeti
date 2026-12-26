/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.LocalIsometry

/-!
# Curvature under Riemannian isometries

A local Riemannian isometry `f : M → N`, and in particular a smooth Riemannian isometry, carries
the Riemann curvature tensor of `M` to that of `N`:

`df_x (R(u, v) w) = R(df_x u, df_x v) (df_x w)`

for all tangent vectors `u, v, w` at `x`. Consequently it preserves every curvature quantity built
from the curvature tensor and the metric: the sectional curvature of each tangent two-plane, the
Ricci tensor and the scalar curvature. Since `f` need not be injective or surjective, this applies
to the inclusion of an open submanifold with the restricted metric, so these curvatures are local
invariants of the metric.

These invariants are what constrain an isometry of a homogeneous space that is not a space form.
For example, on `S² × ℝ` the tangent planes of the sphere factor are exactly the planes of
sectional curvature `1`, and the line field tangent to the `ℝ` factor is the kernel of the Ricci
tensor, so the differential of an isometry preserves the product splitting of each tangent space.
Combined with the determination of isometries by their first-order data, this is the input for
identifying the full isometry groups of such model spaces.

For the curvature operator, the curvature tensor and the Ricci tensor this is a case of the
statements for nondegenerate metrics of any signature in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.LocalIsometry`.

## Main results

In the namespace `TauCeti.IsLocalRiemannianIsometry`:

* `mfderiv_curvatureOperator_mpullback`: the curvature operator of pulled-back smooth vector fields
  is the pullback of the curvature operator; `curvatureOperator_mpullback` is its vector-field
  form.
* `mfderiv_curvatureTensor`: **naturality of the Riemann curvature tensor**, and
  `curvatureTensor_eq_zero_iff`: vanishing of the curvature tensor is preserved and reflected.
  Surjective local isometries preserve and reflect the constant-curvature equation by
  `isConstantCurvatureTensor_iff_of_surjective`.
* `inner_curvatureTensor_mfderiv` and `sectionalCurvature_mfderiv`: preservation of the curvature
  tensor paired with the metric, and of sectional curvature.
* `ricciTensor_mfderiv` and `scalarCurvature_map`: preservation of the Ricci tensor and of the
  scalar curvature.
* `riemannCurvatureNorm_map`: preservation of the full curvature norm.

These apply to a Riemannian isometry `Φ`, which is a local Riemannian isometry
(`Φ.isLocalRiemannianIsometry`). In the namespace `TauCeti.RiemannianIsometry`,
`hasSectionalCurvatureAt_map_iff` and `hasConstantSectionalCurvature_iff` use surjectivity:
isometries preserve pointwise and constant sectional curvature.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., GTM 176, 2018, Proposition 7.6
  (naturality of the curvature tensor).
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 4, §3.
-/

public section

open Bundle FiberBundle Manifold VectorField CovariantDerivative
  TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

namespace IsLocalRiemannianIsometry

variable {f : M → N}

/-- **Naturality of the curvature operator under local Riemannian isometries.** For smooth
vector fields `X`, `Y`, `Z` on `N`, the curvature operator of `M` applied to their pullbacks along
`f` is the pullback of the curvature operator of `N`:
`df_x (R(f^* X, f^* Y) (f^* Z) x) = R(X, Y) Z (f x)`. -/
theorem mfderiv_curvatureOperator_mpullback (hf : IsLocalRiemannianIsometry I J f)
    {X Y Z : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mfderiv I J f x ((leviCivitaConnection I M).curvatureOperator
        (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x) =
      (leviCivitaConnection J N).curvatureOperator X Y Z (f x) :=
  (isLocalIsometry_ofRiemannianBundle_iff.mpr hf).mfderiv_curvatureOperator_mpullback
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) hX hY hZ x

/-- The vector-field form of the naturality of the curvature operator: for smooth vector fields
`X`, `Y`, `Z` on `N`, `R(f^* X, f^* Y) (f^* Z) = f^* (R(X, Y) Z)`. -/
theorem curvatureOperator_mpullback (hf : IsLocalRiemannianIsometry I J f)
    {X Y Z : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) :
    (leviCivitaConnection I M).curvatureOperator
        (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) =
      mpullback I J f ((leviCivitaConnection J N).curvatureOperator X Y Z) :=
  funext fun x ↦ ((hf.mpullback_apply_eq_iff _ _).2
    (hf.mfderiv_curvatureOperator_mpullback hX hY hZ x).symm).symm

variable [T2Space M] [T2Space N]

/-- **Naturality of the Riemann curvature tensor under local Riemannian isometries:**
`df_x (R(u, v) w) = R(df_x u, df_x v) (df_x w)`. -/
@[simp]
theorem mfderiv_curvatureTensor (hf : IsLocalRiemannianIsometry I J f) (x : M)
    (u v w : TangentSpace I x) :
    mfderiv I J f x ((leviCivitaConnection I M).curvatureTensor x u v w) =
      (leviCivitaConnection J N).curvatureTensor (f x) (mfderiv I J f x u)
        (mfderiv I J f x v) (mfderiv I J f x w) :=
  (isLocalIsometry_ofRiemannianBundle_iff.mpr hf).mfderiv_curvatureTensor
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) x u v w

/-- Vanishing of the Riemann curvature tensor is preserved and reflected by a local Riemannian
isometry. -/
theorem curvatureTensor_eq_zero_iff (hf : IsLocalRiemannianIsometry I J f) (x : M) :
    (leviCivitaConnection J N).curvatureTensor (f x) = 0 ↔
      (leviCivitaConnection I M).curvatureTensor x = 0 :=
  (isLocalIsometry_ofRiemannianBundle_iff.mpr hf).curvatureTensor_eq_zero_iff
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) x

/-- A surjective local Riemannian isometry preserves and reflects the constant-curvature
equation for the installed metrics. -/
theorem isConstantCurvatureTensor_iff_of_surjective (hf : IsLocalRiemannianIsometry I J f)
    (hsurj : Function.Surjective f) (κ : ℝ) :
    (∀ (y : N) (w u v : TangentSpace J y),
      (leviCivitaConnection J N).curvatureTensor y w u v =
        κ • (inner ℝ u v • w - inner ℝ w v • u)) ↔
    (∀ (x : M) (w u v : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x w u v =
        κ • (inner ℝ u v • w - inner ℝ w v • u)) := by
  have hpoint (x : M) (w u v : TangentSpace I x) :
      (leviCivitaConnection J N).curvatureTensor (f x)
        (mfderiv I J f x w) (mfderiv I J f x u) (mfderiv I J f x v) =
          κ • (inner ℝ (mfderiv I J f x u) (mfderiv I J f x v) • mfderiv I J f x w -
            inner ℝ (mfderiv I J f x w) (mfderiv I J f x v) • mfderiv I J f x u) ↔
      (leviCivitaConnection I M).curvatureTensor x w u v =
        κ • (inner ℝ u v • w - inner ℝ w v • u) := by
    rw [← (hf.mfderiv_injective x).eq_iff, hf.mfderiv_curvatureTensor]
    simp only [map_sub, map_smul, hf.inner_mfderiv]
  constructor
  · intro h x w u v
    exact (hpoint x w u v).1 (h (f x) _ _ _)
  · intro h y w u v
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨w, rfl⟩ := hf.mfderiv_surjective x w
    obtain ⟨u, rfl⟩ := hf.mfderiv_surjective x u
    obtain ⟨v, rfl⟩ := hf.mfderiv_surjective x v
    exact (hpoint x w u v).2 (h x w u v)

/-- A local Riemannian isometry preserves the curvature tensor paired with the metric:
`⟪R(df_x u, df_x v) (df_x w), df_x z⟫ = ⟪R(u, v) w, z⟫`. -/
@[simp]
theorem inner_curvatureTensor_mfderiv (hf : IsLocalRiemannianIsometry I J f) (x : M)
    (u v w z : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (f x) (mfderiv I J f x u)
        (mfderiv I J f x v) (mfderiv I J f x w)) (mfderiv I J f x z) =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) z := by
  rw [← hf.mfderiv_curvatureTensor, hf.inner_mfderiv]

/-- A local Riemannian isometry preserves sectional curvature: the plane spanned by `df_x u` and
`df_x v` has the same sectional curvature as the plane spanned by `u` and `v`. -/
theorem sectionalCurvature_mfderiv (hf : IsLocalRiemannianIsometry I J f) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection J N).sectionalCurvature (isMetricCompatible_leviCivitaConnection J)
        (f x) (mfderiv I J f x u) (mfderiv I J f x v) =
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v := by
  rw [sectionalCurvature_apply, sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    Matrix.real_det_gram_fin_two, hf.inner_curvatureTensor_mfderiv, hf.inner_mfderiv,
    hf.inner_mfderiv, hf.inner_mfderiv]

/-- A local Riemannian isometry preserves the Ricci tensor:
`Ric(df_x u, df_x v) = Ric(u, v)`. -/
theorem ricciTensor_mfderiv (hf : IsLocalRiemannianIsometry I J f) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection J N).ricciTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) =
      (leviCivitaConnection I M).ricciTensor x u v :=
  (isLocalIsometry_ofRiemannianBundle_iff.mpr hf).ricciTensor_mfderiv
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection I M)
    (isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N) x u v

/-- A local Riemannian isometry preserves scalar curvature. -/
theorem scalarCurvature_map (hf : IsLocalRiemannianIsometry I J f) (x : M) :
    (leviCivitaConnection J N).scalarCurvature (f x) =
      (leviCivitaConnection I M).scalarCurvature x := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [scalarCurvature_eq_sum _ x b, scalarCurvature_eq_sum _ (f x) (b.map e)]
  simp only [OrthonormalBasis.map_apply, he, hf.ricciTensor_mfderiv]

/-- A local Riemannian isometry preserves the full Riemann curvature norm. -/
theorem riemannCurvatureNorm_map (hf : IsLocalRiemannianIsometry I J f) (x : M) :
    (leviCivitaConnection J N).riemannCurvatureNorm (f x) =
      (leviCivitaConnection I M).riemannCurvatureNorm x := by
  apply (sq_eq_sq₀ (riemannCurvatureNorm_nonneg _ _) (riemannCurvatureNorm_nonneg _ _)).1
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [riemannCurvatureNorm_sq_eq_sum _ (f x) (b.map e), riemannCurvatureNorm_sq_eq_sum _ x b]
  simp only [OrthonormalBasis.map_apply, he, riemannCurvatureTensor_apply,
    hf.inner_curvatureTensor_mfderiv]

end IsLocalRiemannianIsometry

namespace RiemannianIsometry

variable [T2Space M] [T2Space N]

/-- A Riemannian isometry `Φ` preserves pointwise sectional curvature: `N` has sectional
curvature `k` at `Φ x` exactly when `M` has sectional curvature `k` at `x`. -/
@[simp]
theorem hasSectionalCurvatureAt_map_iff (Φ : RiemannianIsometry I J M N) (x : M) (k : ℝ) :
    (leviCivitaConnection J N).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection J) (Φ x) k ↔
      (leviCivitaConnection I M).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection I) x k := by
  let e := Φ.mfderivToLinearIsometryEquiv x
  have he : ∀ u, e.toLinearIsometry u = mfderiv I J Φ x u := fun u ↦ by simp [e]
  rw [CovariantDerivative.hasSectionalCurvatureAt_iff,
    CovariantDerivative.hasSectionalCurvatureAt_iff]
  constructor
  · intro h u v huv
    rw [← Φ.isLocalRiemannianIsometry.sectionalCurvature_mfderiv, ← he, ← he]
    exact h _ _ (e.toLinearIsometry.linearIndependent_pair_iff.2 huv)
  · intro h u' v' huv
    obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    simp only [← LinearIsometryEquiv.coe_toLinearIsometry] at huv ⊢
    rw [he, he, Φ.isLocalRiemannianIsometry.sectionalCurvature_mfderiv]
    exact h u v (e.toLinearIsometry.linearIndependent_pair_iff.1 huv)

/-- Riemannian isometric manifolds have the same constant sectional curvatures. -/
theorem hasConstantSectionalCurvature_iff (Φ : RiemannianIsometry I J M N) (k : ℝ) :
    (leviCivitaConnection J N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) k ↔
      (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) k := by
  simp only [CovariantDerivative.hasConstantSectionalCurvature_iff]
  refine ⟨fun h x ↦ (Φ.hasSectionalCurvatureAt_map_iff x k).1 (h (Φ x)), fun h y ↦ ?_⟩
  rw [← Φ.apply_symm_apply y]
  exact (Φ.hasSectionalCurvatureAt_map_iff (Φ.symm y) k).2 (h (Φ.symm y))

end RiemannianIsometry

end TauCeti

end
