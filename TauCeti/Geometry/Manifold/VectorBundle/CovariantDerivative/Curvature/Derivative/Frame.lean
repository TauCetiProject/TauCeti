/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.DifferentiatedSymmetries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The covariant derivative of curvature in moving frames

For a vector bundle connection, take one local frame of the tangent bundle and one
of the vector bundle. The components of the covariant derivative of curvature are
the directional derivatives of the curvature components with four connection
corrections. The connection forms on the vector bundle act on the output and the
bundle input, and the connection forms on the tangent bundle act on the two
curvature directions. This applies to smooth moving frames such as orthonormal
frames, including when the tangent frame is nonholonomic.

The signs follow the induced connection on tensor products and duals in
J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 4.
The component formula uses `CovariantDerivative.derivCurvatureTensor` and
`IsLocalFrameOn.coeff_covariantDerivative_eq_add_sum`.
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold Matrix Topology

namespace IsLocalFrameOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section Components

variable
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι κ : Type*} {s : κ → Π x, V x} {X : ι → Π x : M, TangentSpace I x} {U : Set M}
  (hs : IsLocalFrameOn I F ∞ s U)
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-- Curvature components in a smooth local frame are smooth on its open domain when the
two direction fields are smooth there. -/
theorem contMDiffOn_coeff_curvatureTensor (hU : IsOpen U)
    {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) (j l : κ) :
    CMDiff[U] ∞ fun x ↦ hs.coeff l x (cov.curvatureTensor x (Y x) (Z x) (s j x)) :=
  hs.contMDiffOn_coeff hU le_rfl
    (cov.contMDiffOn_curvatureTensor (f := id) le_rfl hY hZ (hs.contMDiffOn j)) l

variable (hX : IsLocalFrameOn I E ∞ X U)
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))

local notation "R" => fun i j k l y ↦
  hs.coeff l y (cov.curvatureTensor y (X i y) (X j y) (s k y))

/-- The coefficient of `∇_v R` in smooth local frames. The connection correction for the
output has a positive sign, and the corrections for the three inputs have negative signs.
The differentiation direction `v` is arbitrary at the point. -/
theorem coeff_derivCurvatureTensor [Fintype ι] [Fintype κ] (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) (i j : ι) (k l : κ) :
    hs.coeff l x (cov.derivCurvatureTensor covT x v (X i x) (X j x) (s k x)) =
      mvfderiv I (R i j k l) x v +
        ∑ m, R i j k m x * hs.connectionForm cov m l x ![v] -
        ∑ m, hX.connectionForm covT i m x ![v] * R m j k l x -
        ∑ m, hX.connectionForm covT j m x ![v] * R i m k l x -
        ∑ m, hs.connectionForm cov k m x ![v] * R i j m l x := by
  let σ : Π y, V y := fun y ↦ cov.curvatureTensor y (X i y) (X j y) (s k y)
  have hσ : CMDiff[U] ∞ (T% σ) :=
    cov.contMDiffOn_curvatureTensor (f := id) le_rfl
      (hX.contMDiffOn i) (hX.contMDiffOn j) (hs.contMDiffOn k)
  have heq : ∀ᶠ y in 𝓝 x, cov.curvatureOperator (X i) (X j) (s k) y = σ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (cov.curvatureTensor_apply_of_contMDiffOn y hU hy
      (hX.contMDiffOn i) (hX.contMDiffOn j) (hs.contMDiffOn k)).symm
  have hdσ := (hσ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdR : MDiffAt (T% (cov.curvatureOperator (X i) (X j) (s k))) x :=
    hdσ.congr_of_eventuallyEq (heq.mono fun y hy ↦ congrArg (TotalSpace.mk' F y) hy)
  have hcoeff (m : κ) : MDiffAt (fun y ↦ hs.coeff m y (σ y)) x :=
    ((hs.contMDiffOn_coeff hU le_rfl hσ m).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [cov.derivCurvatureTensor_apply_of_contMDiffOn covT x hU hx v
    (hX.contMDiffOn i) (hX.contMDiffOn j) (hs.contMDiffOn k),
    cov.isCovariantDerivativeOn.congr_of_eventuallyEq hdR hdσ Filter.univ_mem heq]
  simp only [map_sub]
  rw [hs.coeff_covariantDerivative_eq_add_sum cov (by simp) (hU.mem_nhds hx)
    hcoeff l v]
  -- Expand each correction in the frame for its own input.
  have hT (a : ι) := hX.coeff_sum_eq (fun y ↦ covT (X a) y (FiberBundle.extend E v y)) hx
  have hV := hs.coeff_sum_eq (fun y ↦ cov (s k) y (FiberBundle.extend E v y)) hx
  simp only [FiberBundle.extend_apply_self] at hT hV
  conv_lhs =>
    rw [hT i, hT j, hV]
  simp only [connectionForm_apply, Matrix.cons_val_zero, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, σ]

/-- The coefficients of the covariant curvature derivative on smooth local fields and
in a smooth local frame are smooth on the open frame domain. -/
theorem contMDiffOn_coeff_derivCurvatureTensor [ContMDiffCovariantDerivative covT ∞]
    (hU : IsOpen U) {D Y Z : Π x : M, TangentSpace I x}
    (hD : CMDiff[U] ∞ (T% D)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (k l : κ) :
    CMDiff[U] ∞ fun x ↦ hs.coeff l x
      (cov.derivCurvatureTensor covT x (D x) (Y x) (Z x) (s k x)) := by
  -- Cache the model instances at each level of the iterated Hom bundle.
  let _ : NormedAddCommGroup (F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F →L[ℝ] F) := inferInstance
  let _ : ∀ x : M, AddCommGroup (V x →L[ℝ] V x) := fun _ ↦ inferInstance
  let _ : ∀ x : M, Module ℝ (V x →L[ℝ] V x) := fun _ ↦ inferInstance
  let _ : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    fun _ ↦ inferInstance
  let _ : ∀ x : M, Module ℝ (TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    fun _ ↦ inferInstance
  let _ : ∀ x : M, AddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    fun _ ↦ inferInstance
  let _ : ∀ x : M, Module ℝ
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x) :=
    fun _ ↦ inferInstance
  apply hs.contMDiffOn_coeff hU le_rfl
  have hR := (cov.contMDiff_derivCurvatureTensorCLM covT).contMDiffOn (s := U)
  simpa only [derivCurvatureTensorCLM_apply] using
    (((hR.clm_bundle_apply hD).clm_bundle_apply hY).clm_bundle_apply hZ).clm_bundle_apply
      (hs.contMDiffOn k)

end Components

section Metric

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 2 F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {κ : Type*} {n : ℕ∞ω} {s : κ → Π x, V x} {U : Set M}

/-- The matrix of the covariant curvature derivative for a metric connection is
skew-symmetric in a frame orthonormal at the point of evaluation. -/
theorem coeff_derivCurvatureTensor_swap (hs : IsLocalFrameOn I F n s U)
    (hcov : cov.IsMetricCompatible)
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    {x : M} (hx : x ∈ U) (ho : Orthonormal ℝ (fun k ↦ s k x))
    (d u v : TangentSpace I x) (k l : κ) :
    hs.coeff l x (cov.derivCurvatureTensor covT x d u v (s k x)) =
      -hs.coeff k x (cov.derivCurvatureTensor covT x d u v (s l x)) := by
  let : Fintype κ := hs.fintypeOfFiniteDimensional hx
  rw [hs.coeff_eq_inner hx ho, hs.coeff_eq_inner hx ho,
    real_inner_comm _ (s l x)]
  exact hcov.inner_derivCurvatureTensor_eq_neg covT x d u v (s k x) (s l x)

end Metric

end IsLocalFrameOn
