/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Immersion.SourceIsometry
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Immersions into a Euclidean space: affine maps and the round sphere

Let `F` be a finite-dimensional real inner product space with its flat Levi-Civita connection.
For a map `f : M → F`, a field `V` along `f` is an `F`-valued map, and its covariant derivative
along `f` is its ordinary derivative
(`TauCeti.Manifold.alongMap_leviCivitaConnection_model_space`), since the Christoffel map of the
flat metric vanishes. So the second fundamental form of `f` is the
normal part of the derivative of `y ↦ df_y (Y y)`
(`TauCeti.immersionSecondFundamentalForm_model_space`), and the normal connection of a field `ν`
along `f` is the normal part of the derivative of `ν`
(`TauCeti.immersionNormalConnection_model_space`).

This computes the second fundamental form, shape operator, principal curvatures and mean curvature
vector of two basic examples:

* An affine map `y ↦ p + L y` from a normed space `E` (for instance an affine hyperplane or plane)
  has vanishing second fundamental form. So every shape operator vanishes, every principal
  curvature is `0`, and the mean curvature vector is `0`: affine maps are minimal.
* For the inclusion of the unit sphere `Sⁿ ⊆ E`, `dim E = n + 1`, with its round metric, the
  second fundamental form is `B_x(v, w) = -⟪v, w⟫ x`. Hence the shape operator in the direction `ν`
  is `S_ν = -⟪x, ν⟫ id`: in the outward direction `ν = x` every principal curvature is `-1`, and in
  the inward direction `-x` every principal curvature is `1`. The trace of `B` is `-n x`, and for
  `n > 0` the mean curvature vector is `H = -x`. For the unit two-sphere `tr B = -2ν` and `H = -ν`
  for the outward normal `ν = x`.

## Main results

* `TauCeti.orthogonalNormalSpace_model_space`: the normal space is `(fderiv ℝ f x).rangeᗮ`.
* `TauCeti.immersionSecondFundamentalFormAt_eq_secondFundamentalForm`: on model spaces the
  connection-based second fundamental form agrees with the Fréchet second fundamental form.
* `TauCeti.immersionSecondFundamentalForm_model_space`: `B(X, Y) = (D_X (df Y))^⊥`.
* `TauCeti.immersionSecondFundamentalFormAt_model_space`: the same formula for the form at a point.
* `TauCeti.immersionSecondFundamentalFormAt_model_space_eq_sub`: for an isometric immersion,
  `B(v, w) = D_v (df W) - df (∇_v W)`.
* `TauCeti.immersionNormalConnection_model_space`: `∇^⊥_X ν = (D_X ν)^⊥`.
* `TauCeti.immersionSecondFundamentalFormAt_affine`, `TauCeti.immersionShapeOperatorAt_affine`,
  `TauCeti.immersionPrincipalCurvatures_affine`, `TauCeti.immersionMeanCurvatureVector_affine`:
  affine maps have `B = 0`, `S_ν = 0`, principal curvatures `0` and `H = 0`.
* `TauCeti.immersionSecondFundamentalFormAt_continuousLinearMap` and
  `TauCeti.immersionSecondFundamentalFormAt_linearIsometry`: linear maps have `B = 0`, and so do
  their restrictions to open sets
  (`TauCeti.immersionSecondFundamentalFormAt_continuousLinearMap_comp_subtypeVal`,
  `TauCeti.immersionSecondFundamentalFormAt_linearIsometry_comp_subtypeVal`).
* `TauCeti.orthogonalNormalSpace_subtypeVal_sphere`: the normal space of `Sⁿ` at `x` is `ℝ x`.
* `TauCeti.immersionSecondFundamentalFormAt_subtypeVal_sphere`: `B_x(v, w) = -⟪v, w⟫ x`.
* `TauCeti.immersionShapeOperatorAt_subtypeVal_sphere`: `S_ν = -⟪x, ν⟫ id`, and
  `TauCeti.immersionShapeOperatorAt_subtypeVal_sphere_self`: `S_x = -id`.
* `TauCeti.det_immersionShapeOperatorAt_subtypeVal_sphere_self`,
  `TauCeti.det_immersionShapeOperatorAt_subtypeVal_sphere_neg`: `det S_x = (-1)ⁿ` and
  `det S_{-x} = 1`; on `S²` the outward value is `(-1) · (-1) = 1`.
* `TauCeti.immersionPrincipalCurvatures_subtypeVal_sphere_self` and
  `TauCeti.immersionPrincipalCurvatures_subtypeVal_sphere_neg`: the outward principal curvatures
  are all `-1` and the inward ones are all `1`.
* `TauCeti.metricTrace_immersionSecondFundamentalFormAt_subtypeVal_sphere`: `tr B = -n x`.
* `TauCeti.immersionMeanCurvatureVector_subtypeVal_sphere`: `H = -x` for `n > 0`.

The model-space comparison with the Fréchet second fundamental form is adapted from Otis
Chodosh's formalization in [ColdingMinicozziTheory][model-space-source].

[model-space-source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/34944ff7b687eca3dd8b661c8f0859613c639d1e/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/EuclideanModel.lean

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the second fundamental form, the shape operator and the mean curvature of hypersurfaces).
-/

public section

noncomputable section

open Bundle Manifold Module Metric
open scoped InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

open TauCeti.Manifold CovariantDerivative

section Flat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The second fundamental form of a map into a Euclidean space**: `B(X, Y)` is the normal part
of the derivative, in the direction `X`, of the `F`-valued map `y ↦ df_y (Y y)`. -/
theorem immersionSecondFundamentalForm_model_space {f : M → F} {X Y : Π y : M, TangentSpace I y}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hY : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (Y y) : F)) x) :
    immersionSecondFundamentalForm (leviCivitaConnection 𝓘(ℝ, F) F) f X Y x =
      (orthogonalNormalSpace I 𝓘(ℝ, F) f x).starProjection
        (mfderiv I 𝓘(ℝ, F) (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (Y y) : F)) x (X x)) := by
  rw [immersionSecondFundamentalForm_def, alongMap_leviCivitaConnection_model_space hf hY]

/-- **The normal connection of a map into a Euclidean space**: `∇^⊥_X ν` is the normal part of the
derivative, in the direction `X`, of the `F`-valued map `ν`. -/
theorem immersionNormalConnection_model_space {f : M → F}
    {ν : Π y : M, TangentSpace 𝓘(ℝ, F) (f y)} {X : Π y : M, TangentSpace I y} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hν : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (ν y : F)) x) :
    immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, F) F) f ν X x =
      (orthogonalNormalSpace I 𝓘(ℝ, F) f x).starProjection
        (mfderiv I 𝓘(ℝ, F) (fun y ↦ (ν y : F)) x (X x)) := by
  rw [immersionNormalConnection_def, alongMap_leviCivitaConnection_model_space hf hν]

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- **The second fundamental form of a map into a Euclidean space at a point**: for `f` of class
`C²` at `x` and vector fields `V`, `W` differentiable at `x`, `B_x(V x, W x)` is the normal part of
the derivative at `x`, in the direction `V x`, of the `F`-valued map `y ↦ df_y (W y)`. -/
theorem immersionSecondFundamentalFormAt_model_space {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) {V W : Π y : M, TangentSpace I y}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x (V x) (W x) =
      (orthogonalNormalSpace I 𝓘(ℝ, F) f x).starProjection
        (mfderiv I 𝓘(ℝ, F) (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (W y) : F)) x (V x)) := by
  have hdW : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (W y) : F)) x := by
    simpa only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply] using mdifferentiableAt_mvfderiv_apply hf le_rfl hW
  rw [immersionSecondFundamentalFormAt_apply hf hV hW,
    immersionSecondFundamentalForm_model_space (hf.mdifferentiableAt two_ne_zero) hdW]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The second fundamental form of an isometric immersion into a Euclidean space** is the
ambient derivative of `df W` minus its tangential part:
`B(v, w) = D_v (df W) - df (∇_v W)` for vector fields `V`, `W` through `v`, `w`, with `∇` the
Levi-Civita connection of `M`. -/
theorem immersionSecondFundamentalFormAt_model_space_eq_sub {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      ⟪v, w⟫_ℝ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫_ℝ)
    {V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) f x (V x) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x) -
        mvfderiv I f x (leviCivitaConnection I M W x (V x)) := by
  -- `immersionSecondFundamentalFormAt_model_space` is stated with `mfderiv`; `hD` restates its
  -- ambient derivative `D_v (df W)` with `mvfderiv`. After rewriting the outer `mvfderiv`, the
  -- two maps `y ↦ df_y (W y)` agree up to the identification of `TangentSpace 𝓘(ℝ, F) _` with
  -- `F`, which `congr` closes.
  have hD : (mfderiv I 𝓘(ℝ, F) (fun y ↦ (mfderiv I 𝓘(ℝ, F) f y (W y) : F)) x (V x) : F) =
      mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x) := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    congr 2
  rw [immersionSecondFundamentalFormAt_model_space hf hV hW, hD]
  set D := mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x)
  set T := mvfderiv I f x (leviCivitaConnection I M W x (V x)) with hT
  -- `D` and `T` are `F`-valued, while the goals below use the inner product and subtraction of
  -- `TangentSpace 𝓘(ℝ, F) (f x)`, which is `F`. So each goal is proved over `F` as `h`, and
  -- `rwa` closes it through this identification.
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun z hz ↦ ?_
  · -- `D_v (df W) - df (∇_v W)` is orthogonal to the image of `df`, by the Gauss formula.
    refine mem_orthogonalNormalSpace_iff.2 fun u ↦ ?_
    have hG := (isLeviCivitaConnection_leviCivitaConnection I).inner_apply_eq_inner_mvfderiv
      hf hg hV hW u
    have h : ⟪mvfderiv I f x u, D - T⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_comm, ← hG, ← hg.self_of_nhds, real_inner_comm, sub_self]
    rwa [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at h
  · -- `df (∇_v W)` is tangent, so orthogonal to the normal space.
    have h := mem_orthogonalNormalSpace_iff.1 hz (leviCivitaConnection I M W x (V x))
    rwa [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply, ← hT, ← sub_sub_cancel D T] at h

end Flat

/-! ### Model-space comparison -/

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On normed model spaces, the normal space is the orthogonal complement of the range of the
Fréchet derivative. -/
theorem orthogonalNormalSpace_model_space (f : E → F) (x : E) :
    orthogonalNormalSpace 𝓘(ℝ, E) 𝓘(ℝ, F) f x = (fderiv ℝ f x).rangeᗮ := by
  rw [orthogonalNormalSpace_def]
  congr 1
  exact congrArg LinearMap.range (LinearMap.ext fun v ↦
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f x v).trans
      (NormedSpace.fromTangentSpace_apply _ _)).symm.trans (mvfderiv_eq_fderiv_apply f x v))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- On normed model spaces, the second fundamental form for the flat ambient connection agrees
with the second fundamental form defined using the Fréchet derivative. -/
theorem immersionSecondFundamentalFormAt_eq_secondFundamentalForm {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F) f x v w =
      secondFundamentalForm ℝ f x v w := by
  have hw := hf.hasFDerivAt_fderiv_apply le_rfl w
  have h := immersionSecondFundamentalFormAt_model_space
    (V := constVectorField v) (W := constVectorField w) hf.contMDiffAt
    ((contMDiff_constVectorField (n := ∞) v).mdifferentiable (by simp) x)
    ((contMDiff_constVectorField (n := ∞) w).mdifferentiable (by simp) x)
  simp only [constVectorField_eq, orthogonalNormalSpace_model_space] at h
  have hm (g : E → F) (z a : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g z a : F) = fderiv ℝ g z a :=
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply g z a).trans
      (NormedSpace.fromTangentSpace_apply _ _)).symm.trans (mvfderiv_eq_fderiv_apply g z a)
  refine h.trans ?_
  have heq : (fun y ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y (constVectorField w y) : F)) =
      fun y ↦ fderiv ℝ f y w := funext fun z ↦ by rw [constVectorField_eq]; exact hm f z w
  rw [secondFundamentalForm_apply]
  refine congrArg (fderiv ℝ f x).rangeᗮ.starProjection ?_
  rw [heq]
  exact (hm (fun y ↦ fderiv ℝ f y w) x v).trans (congrArg (fun L : E →L[ℝ] F ↦ L v) hw.fderiv)

end ModelSpace

/-! ### Affine maps -/

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **An affine map into a Euclidean space has vanishing second fundamental form.** This includes
affine hyperplanes and affine planes. -/
@[simp]
theorem immersionSecondFundamentalFormAt_affine (p : F) (L : E →L[ℝ] F) (x : E) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun y ↦ p + L y) x = 0 := by
  have hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 2 (fun y ↦ p + L y) x := by
    rw [contMDiffAt_iff_contDiffAt]; fun_prop
  have hd (y w : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y ↦ p + L y) y w = L w :=
    DFunLike.congr_fun ((L.hasFDerivAt.const_add p).hasMFDerivAt).mfderiv w
  ext v w
  have hc (u : E) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ (⟨z, u⟩ : TangentBundle 𝓘(ℝ, E) E)) x :=
    ((contMDiff_tangentBundle_mk_const u (n := 1)).mdifferentiable one_ne_zero) x
  rw [zero_apply, zero_apply,
    immersionSecondFundamentalFormAt_model_space (V := fun _ ↦ v) (W := fun _ ↦ w) hf (hc v) (hc w)]
  have hY : (fun y ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y ↦ p + L y) y w : F)) = fun _ ↦ L w :=
    funext fun y ↦ hd y w
  rw [hY, mfderiv_const]
  exact map_zero _

/-- A continuous linear map into a Euclidean space has vanishing second fundamental form. -/
@[simp]
theorem immersionSecondFundamentalFormAt_continuousLinearMap (L : E →L[ℝ] F) (x : E) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F) L x = 0 := by
  -- Write `L` as an affine map, for an arbitrary map in the place of `L`.
  have key (f : E → F) (hf : f = fun y ↦ 0 + L y) :
      immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F) f x = 0 := by
    subst hf
    exact immersionSecondFundamentalFormAt_affine 0 L x
  exact key L (funext fun y ↦ (zero_add _).symm)

/-- The restriction of a continuous linear map into a Euclidean space to an open set has vanishing
second fundamental form. -/
@[simp]
theorem immersionSecondFundamentalFormAt_continuousLinearMap_comp_subtypeVal (L : E →L[ℝ] F)
    (U : TopologicalSpace.Opens E) (x : U) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F)
      (L ∘ (Subtype.val : U → E)) x = 0 := by
  ext v w
  rw [immersionSecondFundamentalFormAt_comp_subtypeVal U,
    immersionSecondFundamentalFormAt_continuousLinearMap]
  -- The tangent spaces of `U` and of `E` at `x` are both `E`, and both sides are the zero form.
  rfl

/-- A linear isometric embedding into a Euclidean space has vanishing second fundamental form. -/
@[simp]
theorem immersionSecondFundamentalFormAt_linearIsometry (L : E →ₗᵢ[ℝ] F) (x : E) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F) L x = 0 :=
  immersionSecondFundamentalFormAt_continuousLinearMap L.toContinuousLinearMap x

/-- The restriction of a linear isometric embedding into a Euclidean space to an open set has
vanishing second fundamental form. -/
@[simp]
theorem immersionSecondFundamentalFormAt_linearIsometry_comp_subtypeVal (L : E →ₗᵢ[ℝ] F)
    (U : TopologicalSpace.Opens E) (x : U) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F)
      (L ∘ (Subtype.val : U → E)) x = 0 :=
  immersionSecondFundamentalFormAt_continuousLinearMap_comp_subtypeVal L.toContinuousLinearMap U x

variable [RiemannianBundle (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y)]

/-- Every shape operator of an affine map into a Euclidean space vanishes. -/
@[simp]
theorem immersionShapeOperatorAt_affine (p : F) (L : E →L[ℝ] F) (x : E)
    (ν : TangentSpace 𝓘(ℝ, F) (p + L x)) :
    immersionShapeOperatorAt (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun y ↦ p + L y) x ν = 0 := by
  refine ((eq_immersionShapeOperatorAt_iff (I := 𝓘(ℝ, E))
    (cov := leviCivitaConnection 𝓘(ℝ, F) F) (f := fun y ↦ p + L y) ν
    (0 : Module.End ℝ (TangentSpace 𝓘(ℝ, E) x))).mpr fun v w ↦ ?_).symm
  rw [immersionSecondFundamentalFormAt_affine, LinearMap.zero_apply,
    zero_apply, zero_apply, inner_zero_left, inner_zero_left]

/-- **Every principal curvature of an affine map vanishes**, in every normal direction. In
particular an affine hyperplane in a Euclidean space has all principal curvatures `0`. -/
@[simp]
theorem immersionPrincipalCurvatures_affine (p : F) (L : E →L[ℝ] F) (x : E)
    (ht : (leviCivitaConnection 𝓘(ℝ, F) F).IsTorsionFree) {m : ℕ} (hm : finrank ℝ E = m)
    (ν : TangentSpace 𝓘(ℝ, F) (p + L x)) (i : Fin m) :
    immersionPrincipalCurvatures 𝓘(ℝ, E) (fun y ↦ p + L y) x ht hm ν i = 0 :=
  immersionPrincipalCurvatures_eq_of_immersionShapeOperatorAt_eq_smul (I := 𝓘(ℝ, E))
    (cov := leviCivitaConnection 𝓘(ℝ, F) F) (f := fun y ↦ p + L y) (x := x) ht hm ν (c := 0)
    ((immersionShapeOperatorAt_affine p L x ν).trans (zero_smul ℝ _).symm) i

/-- **Affine maps are minimal**: the mean curvature vector of an affine map into a Euclidean space
vanishes. In particular an affine plane has `H = 0`. -/
@[simp]
theorem immersionMeanCurvatureVector_affine (p : F) (L : E →L[ℝ] F) (x : E) :
    immersionMeanCurvatureVector (I := 𝓘(ℝ, E)) (leviCivitaConnection 𝓘(ℝ, F) F)
      (fun y ↦ p + L y) x = 0 :=
  immersionMeanCurvatureVector_eq_zero_of_immersionSecondFundamentalFormAt_eq_zero
    (immersionSecondFundamentalFormAt_affine p L x)

end Affine

/-! ### The round sphere -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] in
/-- The normal space of the unit sphere at `x` is the line through `x`. -/
@[simp]
theorem orthogonalNormalSpace_subtypeVal_sphere (x : sphere (0 : E) 1) :
    orthogonalNormalSpace (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x = ℝ ∙ (x : E) := by
  -- Transfer the tangent image of the sphere, computed for `mvfderiv`, to `mfderiv`: the two
  -- derivatives differ only by the identification of the tangent space of `E` with `E`.
  rw [orthogonalNormalSpace_def]
  have h := range_mvfderiv_subtypeVal (n := n) x
  rw [range_mvfderiv] at h
  have h2 : (LinearMap.range (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x).toLinearMap).map
      (NormedSpace.fromTangentSpace (x : E)).toLinearMap =
        LinearMap.range (mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x).toLinearMap :=
    Submodule.map_id _
  rw [← h2, h]
  exact (ℝ ∙ (x : E)).orthogonal_orthogonal

/-- The Weingarten pairing of the sphere with the outward position field `ν y = y`: its shape
operator is `-df`, so `⟪B(X, Y), x⟫ = -⟪X x, Y x⟫`. -/
private theorem inner_immersionSecondFundamentalForm_subtypeVal_sphere (x : sphere (0 : E) 1)
    {X Y : Π y : sphere (0 : E) 1, TangentSpace (𝓡 n) y}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1))) x) :
    ⟪immersionSecondFundamentalForm (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) X Y x, (x : E)⟫_ℝ = -⟪X x, Y x⟫_ℝ := by
  set ι : sphere (0 : E) 1 → E := (↑)
  have hι : MDifferentiable (𝓡 n) 𝓘(ℝ, E) ι :=
    (contMDiff_coe_sphere (n := n) (m := 1)).mdifferentiable one_ne_zero
  let ν : Π y : sphere (0 : E) 1, TangentSpace 𝓘(ℝ, E) (ι y) := fun y ↦ (y : E)
  have hν : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (sectionCoord ℝ (F := E) ι ν (ι x)) x := by
    rw [sectionCoord_model_space]; exact hι x
  have hνn : ∀ᶠ y in nhds x, ν y ∈ orthogonalNormalSpace (𝓡 n) 𝓘(ℝ, E) ι y :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [orthogonalNormalSpace_subtypeVal_sphere]; exact Submodule.mem_span_singleton_self (y : E)
  have hdY : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
      (sectionCoord ℝ (F := E) ι (fun y ↦ mfderiv (𝓡 n) 𝓘(ℝ, E) ι y (Y y)) (ι x)) x := by
    rw [sectionCoord_model_space]
    refine ((contMDiff_coe_sphereTangentEquiv (E := E) (n := n) (m := 1)).mdifferentiable
      one_ne_zero _).comp x hY |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact (coe_sphereTangentEquiv_apply y (Y y)).symm
  have hW := inner_immersionShapeOperator_mfderiv (isMetricCompatible_leviCivitaConnection _)
    (hι x) hν hνn X hdY
  rw [← hW, immersionShapeOperator_def,
    alongMap_leviCivitaConnection_model_space (hι x) (hι x)]
  have hmem : mfderiv (𝓡 n) 𝓘(ℝ, E) ι x (X x) ∈
      LinearMap.range (mfderiv (𝓡 n) 𝓘(ℝ, E) ι x).toLinearMap := LinearMap.mem_range_self _ _
  rw [Submodule.starProjection_eq_self_iff.mpr hmem, inner_neg_left, inner_tangentSpace_sphere,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  -- The two sides differ only by unfolding the local name `ι` for the inclusion.
  rfl

/-- The second fundamental form of the unit sphere paired with the outward normal `x`:
`⟪B_x(v, w), x⟫ = -⟪v, w⟫`. -/
theorem inner_immersionSecondFundamentalFormAt_subtypeVal_sphere (x : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) x) :
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x v w, (x : E)⟫_ℝ = -⟪v, w⟫_ℝ := by
  have hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) 2 ((↑) : sphere (0 : E) 1 → E) x :=
    contMDiff_coe_sphere x
  have h := immersionSecondFundamentalFormAt_apply (cov := leviCivitaConnection 𝓘(ℝ, E) E) hf
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) w)
  simp only [FiberBundle.extend_apply_self] at h
  rw [h, inner_immersionSecondFundamentalForm_subtypeVal_sphere x
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) w),
    FiberBundle.extend_apply_self, FiberBundle.extend_apply_self]

/-- **The second fundamental form of the unit sphere** in a Euclidean space, with its round metric:
`B_x(v, w) = -⟪v, w⟫ x`. -/
@[simp]
theorem immersionSecondFundamentalFormAt_subtypeVal_sphere (x : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) x) :
    (immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x v w : E) = -⟪v, w⟫_ℝ • (x : E) := by
  have hmem := immersionSecondFundamentalFormAt_mem (cov := leviCivitaConnection 𝓘(ℝ, E) E)
    (f := ((↑) : sphere (0 : E) 1 → E)) v w
  rw [orthogonalNormalSpace_subtypeVal_sphere] at hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton (R := ℝ) (M := E)).mp hmem
  have h := inner_immersionSecondFundamentalFormAt_subtypeVal_sphere x v w
  rw [← hc] at h
  -- `h` pairs vectors of `TangentSpace 𝓘(ℝ, E) x`; restate it in `E`, which is that space by
  -- definition, so that the inner product lemmas of `E` apply.
  change ⟪c • (x : E), (x : E)⟫_ℝ = _ at h
  rw [real_inner_smul_left, inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x),
    mul_one] at h
  rw [← hc, h]

/-- **The shape operator of the unit sphere** in the direction of a vector `ν` at `x` is
`S_ν = -⟪x, ν⟫ id`. -/
@[simp]
theorem immersionShapeOperatorAt_subtypeVal_sphere (x : sphere (0 : E) 1)
    (ν : TangentSpace 𝓘(ℝ, E) (x : E)) :
    immersionShapeOperatorAt (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x ν = -⟪(x : E), ν⟫_ℝ • 1 := by
  refine ((eq_immersionShapeOperatorAt_iff (I := 𝓡 n) (cov := leviCivitaConnection 𝓘(ℝ, E) E)
    (f := ((↑) : sphere (0 : E) 1 → E)) (x := x) ν _).mpr fun v w ↦ ?_).symm
  have hB := immersionSecondFundamentalFormAt_subtypeVal_sphere x v w
  have key : ⟪immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x v w, ν⟫_ℝ = -⟪v, w⟫_ℝ * ⟪(x : E), ν⟫_ℝ := by
    rw [hB]; exact real_inner_smul_left _ _ _
  rw [LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_left, key]
  ring

/-- In the outward direction `x`, the shape operator of the unit sphere is `-id`. -/
theorem immersionShapeOperatorAt_subtypeVal_sphere_self (x : sphere (0 : E) 1) :
    immersionShapeOperatorAt (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x (x : E) = -1 := by
  rw [immersionShapeOperatorAt_subtypeVal_sphere x (x : E),
    inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x), neg_smul, one_smul]

/-- The determinant of the shape operator of the unit sphere `Sⁿ` in the direction `ν` is
`(-⟪x, ν⟫)ⁿ`. -/
theorem det_immersionShapeOperatorAt_subtypeVal_sphere (x : sphere (0 : E) 1)
    (ν : TangentSpace 𝓘(ℝ, E) (x : E)) :
    LinearMap.det (immersionShapeOperatorAt (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x ν) = (-⟪(x : E), ν⟫_ℝ) ^ n := by
  rw [immersionShapeOperatorAt_subtypeVal_sphere, LinearMap.det_smul, Module.End.one_eq_id,
    LinearMap.det_id, mul_one]
  exact congrArg _ (finrank_euclideanSpace_fin (𝕜 := ℝ))

/-- **The outward Gauss–Kronecker curvature of the unit sphere `Sⁿ` is `(-1)ⁿ`**: the
determinant of `S_x = -id`. For the two-sphere it is `(-1) · (-1) = 1`. -/
theorem det_immersionShapeOperatorAt_subtypeVal_sphere_self (x : sphere (0 : E) 1) :
    LinearMap.det (immersionShapeOperatorAt (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x (x : E)) = (-1) ^ n := by
  rw [det_immersionShapeOperatorAt_subtypeVal_sphere x (x : E),
    inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x)]

/-- **The inward Gauss–Kronecker curvature of the unit sphere is `1`**: the determinant of
`S_{-x} = id`. -/
theorem det_immersionShapeOperatorAt_subtypeVal_sphere_neg (x : sphere (0 : E) 1) :
    LinearMap.det (immersionShapeOperatorAt (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x (-(x : E))) = 1 := by
  rw [det_immersionShapeOperatorAt_subtypeVal_sphere x (-(x : E)), inner_neg_right,
    inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x), neg_neg, one_pow]

/-- **The principal curvatures of the unit sphere** in the direction `ν` all equal `-⟪x, ν⟫`. -/
@[simp]
theorem immersionPrincipalCurvatures_subtypeVal_sphere (x : sphere (0 : E) 1)
    (ht : (leviCivitaConnection 𝓘(ℝ, E) E).IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ (EuclideanSpace ℝ (Fin n)) = m) (ν : TangentSpace 𝓘(ℝ, E) (x : E))
    (i : Fin m) :
    immersionPrincipalCurvatures (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x ht hm ν i =
      -⟪(x : E), ν⟫_ℝ :=
  immersionPrincipalCurvatures_eq_of_immersionShapeOperatorAt_eq_smul (I := 𝓡 n)
    (cov := leviCivitaConnection 𝓘(ℝ, E) E) (f := ((↑) : sphere (0 : E) 1 → E)) (x := x) ht hm
    ν (immersionShapeOperatorAt_subtypeVal_sphere x ν) i

/-- **The outward principal curvatures of the unit sphere are all `-1`.** -/
theorem immersionPrincipalCurvatures_subtypeVal_sphere_self (x : sphere (0 : E) 1)
    (ht : (leviCivitaConnection 𝓘(ℝ, E) E).IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ (EuclideanSpace ℝ (Fin n)) = m) (i : Fin m) :
    immersionPrincipalCurvatures (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x ht hm (x : E) i = -1 := by
  rw [immersionPrincipalCurvatures_subtypeVal_sphere x ht hm (x : E) i,
    inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x)]

/-- **The inward principal curvatures of the unit sphere are all `1`**: in the direction `-x`
opposite to the outward normal `x`. -/
theorem immersionPrincipalCurvatures_subtypeVal_sphere_neg (x : sphere (0 : E) 1)
    (ht : (leviCivitaConnection 𝓘(ℝ, E) E).IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ (EuclideanSpace ℝ (Fin n)) = m) (i : Fin m) :
    immersionPrincipalCurvatures (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x ht hm (-(x : E)) i = 1 := by
  refine (immersionPrincipalCurvatures_subtypeVal_sphere x ht hm _ i).trans ?_
  rw [inner_neg_right, inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere x), neg_neg]

/-- In the standard orthonormal basis of `T_xSⁿ`, `∑ᵢ B_x(eᵢ, eᵢ) = -n x`. -/
private theorem sum_immersionSecondFundamentalFormAt_subtypeVal_sphere (x : sphere (0 : E) 1) :
    (∑ i, immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((↑) : sphere (0 : E) 1 → E) x (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) i)
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) i) : E) = -(n : ℝ) • (x : E) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  have hterm (i) : (immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x (b i) (b i) : E) = (-1 : ℝ) • (x : E) := by
    rw [immersionSecondFundamentalFormAt_subtypeVal_sphere, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow]
  have hcard : Fintype.card (Fin (finrank ℝ (TangentSpace (𝓡 n) x))) = n :=
    (Fintype.card_fin _).trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  calc (∑ i, immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((↑) : sphere (0 : E) 1 → E) x (b i) (b i) : E)
      = ∑ _i : Fin (finrank ℝ (TangentSpace (𝓡 n) x)), (-1 : ℝ) • (x : E) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = -(n : ℝ) • (x : E) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          mul_neg_one]

/-- **The trace of the second fundamental form of the unit sphere** `Sⁿ` is `tr B = -n x`; for
the unit two-sphere it is `-2ν` for the outward normal `ν = x`. -/
theorem metricTrace_immersionSecondFundamentalFormAt_subtypeVal_sphere (x : sphere (0 : E) 1) :
    LinearMap.BilinMap.metricTrace (W := TangentSpace (𝓡 n) x)
      (immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((↑) : sphere (0 : E) 1 → E) x).toLinearMap₁₂ = -(n : ℝ) • (x : E) := by
  rw [LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x))]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  exact sum_immersionSecondFundamentalFormAt_subtypeVal_sphere x

/-- **The mean curvature vector of the unit sphere** `Sⁿ`, `n > 0`, is `H = -x`, minus the
outward normal. -/
theorem immersionMeanCurvatureVector_subtypeVal_sphere (hn : n ≠ 0) (x : sphere (0 : E) 1) :
    (immersionMeanCurvatureVector (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
      ((↑) : sphere (0 : E) 1 → E) x : E) = -(x : E) := by
  rw [immersionMeanCurvatureVector_eq_sum (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)),
    finrank_euclideanSpace_fin]
  exact (congrArg ((n : ℝ)⁻¹ • ·) (sum_immersionSecondFundamentalFormAt_subtypeVal_sphere x)).trans
    ((smul_smul (n : ℝ)⁻¹ (-(n : ℝ)) (x : E)).trans (by
      rw [mul_neg, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), neg_one_smul]))

end Sphere

end TauCeti
