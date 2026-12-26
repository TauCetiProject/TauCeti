/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature of a product metric

Give `M × N` the product of smooth Riemannian metrics on `M` and `N`. Its Riemann curvature tensor
is the product of the curvature tensors of the factors:

`R((u₁, u₂), (v₁, v₂)) (w₁, w₂) = (R(u₁, v₁) w₁, R(u₂, v₂) w₂)`,

its Ricci tensor is the sum of the Ricci tensors of the factors:

`Ric((u₁, u₂), (v₁, v₂)) = Ric(u₁, v₁) + Ric(u₂, v₂)`,

and its scalar curvature is the sum of the scalar curvatures of the factors:

`Scal(x, y) = Scal(x) + Scal(y)`.

So mixed curvature terms vanish, and a flat factor contributes nothing to the Ricci tensor. This
reduces the Ricci tensor of the product geometries `S² × ℝ` and `ℍ² × ℝ` to that of their surface
factor. Since every isometry preserves the Ricci tensor
(`TauCeti.IsLocalRiemannianIsometry.ricciTensor_mfderiv`), it is the curvature input for showing
that the isometries of these geometries preserve the line factor. The scalar curvature formula is
the input for constructing metrics of positive scalar curvature on products.

The curvature tensor is evaluated on smooth product fields, on which the Levi-Civita connection
of the product acts factor by factor (`TauCeti.Manifold.leviCivitaConnection_prodVectorField`) and
whose Lie brackets are computed factor by factor
(`TauCeti.Manifold.mlieBracket_prodVectorField`).

## Main results

* `TauCeti.Manifold.curvatureOperator_leviCivitaConnection_prodVectorField`: the curvature operator
  of the product metric on smooth product fields.
* `TauCeti.Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod`: the curvature
  tensor of the product metric is the product of the curvature tensors.
* `TauCeti.Manifold.riemannCurvatureTensor_leviCivitaConnection_prod`: the metric-lowered
  curvature tensor is the sum of the factor tensors on their components.
* `TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod`: the Ricci tensor of the product metric
  is the sum of the Ricci tensors.
* `TauCeti.Manifold.scalarCurvature_leviCivitaConnection_prod`: the scalar curvature of the product
  metric is the sum of the scalar curvatures.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_prodTangentSpace`: the same for the product
  `Bundle.ContMDiffRiemannianMetric.prodTangentSpace` of two smooth metrics.
* `Bundle.ContMDiffRiemannianMetric.ricciTensor_prodTangentSpace`: its Ricci tensor is the sum
  of the factor Ricci tensors, with each metric installed locally.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 7
  (the curvature tensor, the Ricci tensor and the scalar curvature).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open scoped TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {X₁ Y₁ Z₁ : Π x : M, TangentSpace I x} {X₂ Y₂ Z₂ : Π y : N, TangentSpace J y}

/-- The curvature operator of the product metric on smooth product fields is the product of the
curvature operators of the factors. -/
theorem curvatureOperator_leviCivitaConnection_prodVectorField (hX₁ : CMDiff ∞ (T% X₁))
    (hY₁ : CMDiff ∞ (T% Y₁)) (hZ₁ : CMDiff ∞ (T% Z₁)) (hX₂ : CMDiff ∞ (T% X₂))
    (hY₂ : CMDiff ∞ (T% Y₂)) (hZ₂ : CMDiff ∞ (T% Z₂)) :
    (leviCivitaConnection (I.prod J) (M × N)).curvatureOperator (prodVectorField X₁ X₂)
        (prodVectorField Y₁ Y₂) (prodVectorField Z₁ Z₂) =
      prodVectorField ((leviCivitaConnection I M).curvatureOperator X₁ Y₁ Z₁)
        ((leviCivitaConnection J N).curvatureOperator X₂ Y₂ Z₂) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  have hd {W₁ : Π x : M, TangentSpace I x} {W₂ : Π y : N, TangentSpace J y}
      (h₁ : CMDiff ∞ (T% W₁)) (h₂ : CMDiff ∞ (T% W₂)) (p : M × N) :
      MDiffAt (T% W₁) p.1 ∧ MDiffAt (T% W₂) p.2 :=
    ⟨(h₁ p.1).mdifferentiableAt (by simp), (h₂ p.2).mdifferentiableAt (by simp)⟩
  -- The first covariant derivatives of `Z` along `X` and `Y` are again product fields.
  have hcov (W₁ : Π x : M, TangentSpace I x) (W₂ : Π y : N, TangentSpace J y) :
      (fun q ↦ leviCivitaConnection (I.prod J) (M × N) (prodVectorField Z₁ Z₂) q
          (prodVectorField W₁ W₂ q)) =
        prodVectorField (fun x ↦ leviCivitaConnection I M Z₁ x (W₁ x))
          (fun y ↦ leviCivitaConnection J N Z₂ y (W₂ y)) :=
    funext fun q ↦ leviCivitaConnection_prodVectorField (hd hZ₁ hZ₂ q).1 (hd hZ₁ hZ₂ q).2
  have hYZ₁ := (leviCivitaConnection I M).contMDiff_apply hY₁ hZ₁
  have hYZ₂ := (leviCivitaConnection J N).contMDiff_apply hY₂ hZ₂
  have hXZ₁ := (leviCivitaConnection I M).contMDiff_apply hX₁ hZ₁
  have hXZ₂ := (leviCivitaConnection J N).contMDiff_apply hX₂ hZ₂
  funext p
  apply (tangentSpaceProdEquiv p).injective
  rw [curvatureOperator_apply, hcov, hcov,
    leviCivitaConnection_prodVectorField (hd hYZ₁ hYZ₂ p).1 (hd hYZ₁ hYZ₂ p).2,
    leviCivitaConnection_prodVectorField (hd hXZ₁ hXZ₂ p).1 (hd hXZ₁ hXZ₂ p).2,
    mlieBracket_prodVectorField (hd hX₁ hX₂ p).1 (hd hY₁ hY₂ p).1 (hd hX₁ hX₂ p).2
      (hd hY₁ hY₂ p).2,
    leviCivitaConnection_prodVectorField (hd hZ₁ hZ₂ p).1 (hd hZ₁ hZ₂ p).2, map_sub, map_sub]
  simp only [tangentSpaceProdEquiv_prodVectorField, curvatureOperator_apply, Prod.mk_sub_mk]

variable [T2Space M] [T2Space N]

/-- **The curvature tensor of a product metric** is the product of the curvature tensors of the
factors: `R((u₁, u₂), (v₁, v₂)) (w₁, w₂) = (R(u₁, v₁) w₁, R(u₂, v₂) w₂)`. -/
theorem tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod (p : M × N)
    (u v w : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p ((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p u v w) =
      ((leviCivitaConnection I M).curvatureTensor p.1 (tangentSpaceProdEquiv p u).1
          (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1,
        (leviCivitaConnection J N).curvatureTensor p.2 (tangentSpaceProdEquiv p u).2
          (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2) := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p
  -- Extend the components of `u`, `v` and `w` to smooth vector fields on the factors.
  obtain ⟨X₁, hX₁, hX₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e u).1
  obtain ⟨X₂, hX₂, hX₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e u).2
  obtain ⟨Y₁, hY₁, hY₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e v).1
  obtain ⟨Y₂, hY₂, hY₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e v).2
  obtain ⟨Z₁, hZ₁, hZ₁p⟩ := exists_contMDiff_section_eq I E ∞ (V := TangentSpace I) (e w).1
  obtain ⟨Z₂, hZ₂, hZ₂p⟩ := exists_contMDiff_section_eq J F ∞ (V := TangentSpace J) (e w).2
  have hvalue {W₁ : Π x : M, TangentSpace I x} {W₂ : Π y : N, TangentSpace J y}
      {t : TangentSpace (I.prod J) p} (h₁ : W₁ p.1 = (e t).1) (h₂ : W₂ p.2 = (e t).2) :
      prodVectorField W₁ W₂ p = t := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, h₁, h₂]
  rw [← hvalue hX₁p hX₂p, ← hvalue hY₁p hY₂p, ← hvalue hZ₁p hZ₂p,
    curvatureTensor_apply _ p (contMDiff_prodVectorField hX₁ hX₂)
      (contMDiff_prodVectorField hY₁ hY₂) (contMDiff_prodVectorField hZ₁ hZ₂),
    curvatureOperator_leviCivitaConnection_prodVectorField hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂]
  simp only [e, tangentSpaceProdEquiv_prodVectorField, curvatureTensor_apply _ _ hX₁ hY₁ hZ₁,
    curvatureTensor_apply _ _ hX₂ hY₂ hZ₂]

/-- The metric-lowered curvature tensor of a product is the sum of the tensors applied
componentwise. -/
theorem riemannCurvatureTensor_leviCivitaConnection_prod (p : M × N)
    (u v w z : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).riemannCurvatureTensor p u v w z =
      (leviCivitaConnection I M).riemannCurvatureTensor p.1 (tangentSpaceProdEquiv p u).1
        (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1
        (tangentSpaceProdEquiv p z).1 +
      (leviCivitaConnection J N).riemannCurvatureTensor p.2 (tangentSpaceProdEquiv p u).2
        (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2
        (tangentSpaceProdEquiv p z).2 := by
  simp only [riemannCurvatureTensor_apply]
  rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod]

/-- **The Ricci tensor of a product metric** is the sum of the Ricci tensors of the factors:
`Ric((u₁, u₂), (v₁, v₂)) = Ric(u₁, v₁) + Ric(u₂, v₂)`. -/
theorem ricciTensor_leviCivitaConnection_prod (p : M × N) (u v : TangentSpace (I.prod J) p) :
    (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p u v =
      (leviCivitaConnection I M).ricciTensor p.1 (tangentSpaceProdEquiv p u).1
          (tangentSpaceProdEquiv p v).1 +
        (leviCivitaConnection J N).ricciTensor p.2 (tangentSpaceProdEquiv p u).2
          (tangentSpaceProdEquiv p v).2 := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p
  -- Read in the product decomposition, `w ↦ R(w, u) v` is block diagonal.
  have hconj : e.toLinearEquiv.conj
      ((((leviCivitaConnection (I.prod J) (M × N)).curvatureTensor p).flip u).flip v) =
      ((((leviCivitaConnection I M).curvatureTensor p.1).flip (e u).1).flip (e v).1).prodMap
        ((((leviCivitaConnection J N).curvatureTensor p.2).flip (e u).2).flip (e v).2) := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearEquiv.conj_apply_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
      tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod, e.apply_symm_apply,
      LinearMap.prodMap_apply, LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      LinearMap.flip_apply]
  rw [ricciTensor_apply, ricciTensor_apply, ricciTensor_apply,
    ← LinearMap.trace_conj' _ e.toLinearEquiv, hconj, LinearMap.trace_prodMap']

/-- **The scalar curvature of a product metric** is the sum of the scalar curvatures of the
factors: `Scal(x, y) = Scal(x) + Scal(y)`. -/
theorem scalarCurvature_leviCivitaConnection_prod (p : M × N) :
    (leviCivitaConnection (I.prod J) (M × N)).scalarCurvature p =
      (leviCivitaConnection I M).scalarCurvature p.1 +
        (leviCivitaConnection J N).scalarCurvature p.2 := by
  -- Orthonormal bases of the factors combine into an orthonormal basis of the product, whose
  -- vectors lie in one factor each, so only that factor's Ricci tensor contributes.
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace I p.1)
  let b₂ := stdOrthonormalBasis ℝ (TangentSpace J p.2)
  rw [scalarCurvature_eq_sum _ p ((b₁.prod b₂).map (tangentSpaceProdLinearIsometryEquiv p).symm),
    scalarCurvature_eq_sum _ p.1 b₁, scalarCurvature_eq_sum _ p.2 b₂, Fintype.sum_sum_type]
  simp only [ricciTensor_leviCivitaConnection_prod, OrthonormalBasis.map_apply,
    tangentSpaceProdLinearIsometryEquiv_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    OrthonormalBasis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, map_zero, add_zero, zero_add]

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold (tangentSpaceProdEquiv)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **The scalar curvature of a product metric** `g₁ × g₂` is the sum of the scalar curvatures of
the factors: `Scal(x, y) = Scal_{g₁}(x) + Scal_{g₂}(y)`. -/
@[simp]
theorem scalarCurvature_prodTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) (p : M × N) :
    (g₁.prodTangentSpace g₂).scalarCurvature p =
      g₁.scalarCurvature p.1 + g₂.scalarCurvature p.2 := by
  rw [scalarCurvature_def, scalarCurvature_def, scalarCurvature_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := I) (J := J) (M := M) (N := N)
  -- With the factor metrics installed, the product metric `g₁ × g₂` is the installed product
  -- metric `TauCeti.Manifold.instRiemannianBundleProd`.
  have hg : (⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩ :
      RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)) =
      TauCeti.Manifold.instRiemannianBundleProd := by
    rw [prodTangentSpace_toRiemannianMetric]
    exact congrArg RiemannianBundle.mk TauCeti.Manifold.riemannianBundleProd_g.symm
  -- `convert` identifies the two product-metric instances through `hg`.
  convert TauCeti.Manifold.scalarCurvature_leviCivitaConnection_prod (I := I) (J := J) p using 3

/-- The lowered curvature tensor of the product of supplied metrics is the sum of the factor
tensors evaluated on the tangent projections. -/
theorem riemannCurvatureTensor_prodTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (p : M × N) (u v w z : TangentSpace (I.prod J) p) :
    (letI : RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
      ⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)).riemannCurvatureTensor
        p u v w z) =
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor p.1
        (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1
        (tangentSpaceProdEquiv p w).1 (tangentSpaceProdEquiv p z).1) +
    (letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection J N).riemannCurvatureTensor p.2
        (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2
        (tangentSpaceProdEquiv p w).2 (tangentSpaceProdEquiv p z).2) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := I) (J := J) (M := M) (N := N)
  let _ := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd
    (I := I) (J := J) (M := M) (N := N) (n := ∞)
  have hg : RiemannianBundle.g = (g₁.prodTangentSpace g₂).toRiemannianMetric := by
    rw [prodTangentSpace_toRiemannianMetric, TauCeti.Manifold.riemannianBundleProd_g]
    rfl
  exact (congrArg (fun R ↦ R u v w z)
    (riemannCurvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq hg p)).trans
    (TauCeti.Manifold.riemannCurvatureTensor_leviCivitaConnection_prod p u v w z)

/-- The Ricci tensor of the product of two supplied smooth metrics is the sum of the factor
Ricci tensors. Each metric is installed only in its own curvature expression. -/
theorem ricciTensor_prodTangentSpace
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    (letI : RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
      ⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)).ricciTensor p u v) =
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor p.1
        (TauCeti.Manifold.tangentSpaceProdEquiv p u).1
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) +
    (letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection J N).ricciTensor p.2
        (TauCeti.Manifold.tangentSpaceProdEquiv p u).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p v).2) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  let _ := TauCeti.Manifold.instRiemannianBundleProd (I := I) (J := J) (M := M) (N := N)
  have hg : (⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩ :
      RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)) =
      TauCeti.Manifold.instRiemannianBundleProd := by
    rw [prodTangentSpace_toRiemannianMetric]
    exact congrArg RiemannianBundle.mk TauCeti.Manifold.riemannianBundleProd_g.symm
  let _ := TauCeti.Manifold.instIsContMDiffRiemannianBundleProd
    (I := I) (J := J) (M := M) (N := N) (n := ∞)
  let S := {g : RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p) //
    letI := g
    IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F)
      (fun p : M × N ↦ TangentSpace (I.prod J) p)}
  let A : S := ⟨⟨(g₁.prodTangentSpace g₂).toRiemannianMetric⟩, inferInstance⟩
  let B : S := ⟨TauCeti.Manifold.instRiemannianBundleProd, inferInstance⟩
  let χ : S → ℝ := fun g ↦
    letI := g.val
    letI := g.property
    (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)).ricciTensor p u v
  have heq : A = B := Subtype.ext hg
  exact (congrArg χ heq).trans
    (TauCeti.Manifold.ricciTensor_leviCivitaConnection_prod (I := I) (J := J) p u v)

end Bundle.ContMDiffRiemannianMetric
