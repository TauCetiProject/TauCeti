/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pointwise curvature tensors

The curvature of a `C¹` connection on a finite-rank real vector bundle is a trilinear
map on each fibre. `CovariantDerivative.curvatureTensor` bundles this map, with two
tangent-vector arguments and one bundle-vector argument. On the tangent bundle it is
the pointwise `(1,3)` curvature tensor, ready for contraction or pairing with a metric.

The construction uses globally smooth extensions of fibre vectors and the pointwise
independence theorem `CovariantDerivative.curvatureOperator_congr`. Its characteristic
equation `curvatureTensor_apply` computes it on any smooth fields and section, so callers
do not depend on the chosen extensions; `curvatureTensor_apply_of_contMDiff` does so for `C¹`
fields and a `C²` section, and `curvatureTensor_apply_of_contMDiffOn` for inputs which are only
of this class near the point, such as local frames. No metric or torsion assumption is needed.

The connection is only assumed to be of class `C¹`, as the Levi-Civita connection of a `C²` metric
is. Smooth connections are included through the instance
`CovariantDerivative.instContMDiffCovariantDerivativeOneOfInfty`.

The sign convention is that of J. M. Lee, *Introduction to Riemannian Manifolds*,
2nd ed., Springer GTM 176 (2018), Chapter 7, pp. 196–198:
`R(X,Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X,Y] σ`.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]

private def curvatureValue (x : M) (u v : TangentSpace I x) (w : V x) : V x :=
  cov.curvatureOperator
    (contMDiffExtend I E u)
    (contMDiffExtend I E v)
    (contMDiffExtend I F w) x

private theorem curvatureValue_eq (x : M)
    {X Y : Π y : M, TangentSpace I y} {σ : Π y : M, V y}
    (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y)) (hσ : CMDiff (1 + 1) (T% σ)) :
    curvatureValue cov x (X x) (Y x) (σ x) = cov.curvatureOperator X Y σ x := by
  exact curvatureOperator_congr le_rfl
    (contMDiff_contMDiffExtend I E (X x)) hX
    (contMDiff_contMDiffExtend I E (Y x)) hY
    ((contMDiff_contMDiffExtend (n := ∞) I F (σ x)).of_le (by simp)) hσ
    (contMDiffExtend_apply_self I E (X x))
    (contMDiffExtend_apply_self I E (Y x))
    (contMDiffExtend_apply_self I F (σ x))

private theorem curvatureValue_add_first (x : M) (u u' v : TangentSpace I x) (w : V x) :
    curvatureValue cov x (u + u') v w =
      curvatureValue cov x u v w + curvatureValue cov x u' v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E 1 u
  obtain ⟨X', hX', rfl⟩ := exists_contMDiff_section_eq I E 1 u'
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E 1 v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F 2 w
  rw [← one_add_one_eq_two] at hσ
  have h := congrFun (curvatureOperator_add_first (cov := cov) le_rfl hX hX' hσ (Y := Y)) x
  simp only [Pi.add_apply] at h
  rw [← curvatureValue_eq cov x (hX.add_section hX') hY hσ,
    ← curvatureValue_eq cov x hX hY hσ, ← curvatureValue_eq cov x hX' hY hσ] at h
  exact h

private theorem curvatureValue_smul_first (x : M) (c : ℝ) (u v : TangentSpace I x)
    (w : V x) :
    curvatureValue cov x (c • u) v w = c • curvatureValue cov x u v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E 1 u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E 1 v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F 2 w
  rw [← one_add_one_eq_two] at hσ
  have h := congrFun (curvatureOperator_smul_first (cov := cov) le_rfl
    (f := fun _ ↦ c) contMDiff_const hX hσ (Y := Y)) x
  simp only [Pi.smul_apply'] at h
  rw [← curvatureValue_eq cov x (contMDiff_const.smul_section hX) hY hσ,
    ← curvatureValue_eq cov x hX hY hσ] at h
  exact h

private theorem curvatureValue_add_second (x : M) (u v v' : TangentSpace I x) (w : V x) :
    curvatureValue cov x u (v + v') w =
      curvatureValue cov x u v w + curvatureValue cov x u v' w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E 1 u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E 1 v
  obtain ⟨Y', hY', rfl⟩ := exists_contMDiff_section_eq I E 1 v'
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F 2 w
  rw [← one_add_one_eq_two] at hσ
  have h := congrFun (curvatureOperator_add_second (cov := cov) le_rfl hY hY' hσ (X := X)) x
  simp only [Pi.add_apply] at h
  rw [← curvatureValue_eq cov x hX (hY.add_section hY') hσ,
    ← curvatureValue_eq cov x hX hY hσ, ← curvatureValue_eq cov x hX hY' hσ] at h
  exact h

private theorem curvatureValue_smul_second (x : M) (c : ℝ) (u v : TangentSpace I x)
    (w : V x) :
    curvatureValue cov x u (c • v) w = c • curvatureValue cov x u v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E 1 u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E 1 v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F 2 w
  rw [← one_add_one_eq_two] at hσ
  have h := congrFun (curvatureOperator_smul_second (cov := cov) le_rfl
    (f := fun _ ↦ c) contMDiff_const hY hσ (X := X)) x
  simp only [Pi.smul_apply'] at h
  rw [← curvatureValue_eq cov x hX (contMDiff_const.smul_section hY) hσ,
    ← curvatureValue_eq cov x hX hY hσ] at h
  exact h

private theorem curvatureValue_add_section (x : M) (u v : TangentSpace I x) (w w' : V x) :
    curvatureValue cov x u v (w + w') =
      curvatureValue cov x u v w + curvatureValue cov x u v w' := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E 1 u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E 1 v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F 2 w
  rw [← one_add_one_eq_two] at hσ
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F 2 w'
  rw [← one_add_one_eq_two] at hτ
  have h := congrFun (curvatureOperator_add_section (cov := cov) le_rfl hX hY hσ hτ) x
  simp only [Pi.add_apply] at h
  rw [← curvatureValue_eq cov x hX hY (hσ.add_section hτ),
    ← curvatureValue_eq cov x hX hY hσ, ← curvatureValue_eq cov x hX hY hτ] at h
  exact h

private theorem curvatureValue_smul_section (x : M) (c : ℝ) (u v : TangentSpace I x)
    (w : V x) :
    curvatureValue cov x u v (c • w) = c • curvatureValue cov x u v w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E 1 u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E 1 v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F 2 w
  rw [← one_add_one_eq_two] at hσ
  have h := congrFun (curvatureOperator_smul_section (cov := cov) le_rfl
    (f := fun _ ↦ c) contMDiff_const hX hY hσ) x
  simp only [Pi.smul_apply'] at h
  rw [← curvatureValue_eq cov x hX hY (contMDiff_const.smul_section hσ),
    ← curvatureValue_eq cov x hX hY hσ] at h
  exact h

/-- The pointwise curvature tensor of a `C¹` connection, linear in two tangent vectors
and one bundle vector. On the tangent bundle this is the `(1,3)` curvature tensor. -/
def curvatureTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] V x →ₗ[ℝ] V x :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      { toFun := curvatureValue cov x u v
        map_add' := curvatureValue_add_section cov x u v
        map_smul' := fun c w ↦ curvatureValue_smul_section cov x c u v w })
    (fun u u' v ↦ LinearMap.ext fun w ↦ curvatureValue_add_first cov x u u' v w)
    (fun c u v ↦ LinearMap.ext fun w ↦ curvatureValue_smul_first cov x c u v w)
    (fun u v v' ↦ LinearMap.ext fun w ↦ curvatureValue_add_second cov x u v v' w)
    (fun c u v ↦ LinearMap.ext fun w ↦ curvatureValue_smul_second cov x c u v w)

/-- The pointwise tensor agrees with the curvature operator on any globally `C¹` vector fields and
`C²` bundle section. -/
theorem curvatureTensor_apply_of_contMDiff (x : M)
    {X Y : Π y : M, TangentSpace I y} {σ : Π y : M, V y}
    (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y)) (hσ : CMDiff 2 (T% σ)) :
    cov.curvatureTensor x (X x) (Y x) (σ x) = cov.curvatureOperator X Y σ x :=
  curvatureValue_eq cov x hX hY (by rwa [one_add_one_eq_two])

/-- The pointwise tensor agrees with the curvature operator on any globally smooth
vector fields and bundle section. -/
theorem curvatureTensor_apply (x : M)
    {X Y : Π y : M, TangentSpace I y} {σ : Π y : M, V y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hσ : CMDiff ∞ (T% σ)) :
    cov.curvatureTensor x (X x) (Y x) (σ x) = cov.curvatureOperator X Y σ x :=
  cov.curvatureTensor_apply_of_contMDiff x (hX.of_le (by simp)) (hY.of_le (by simp))
    (hσ.of_le (by simp))

/-- The pointwise tensor agrees with the curvature operator on vector fields and a bundle section
which are of class `C¹` and `C²` respectively on a neighbourhood of the point, such as the members
of a local frame. -/
theorem curvatureTensor_apply_of_contMDiffOn (x : M) {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {X Y : Π y : M, TangentSpace I y} {σ : Π y : M, V y}
    (hX : CMDiff[U] 1 (T% X)) (hY : CMDiff[U] 1 (T% Y)) (hσ : CMDiff[U] 2 (T% σ)) :
    cov.curvatureTensor x (X x) (Y x) (σ x) = cov.curvatureOperator X Y σ x := by
  -- Cut the inputs off by a bump function equal to one near `x` and supported in `U`.
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hU.mem_nhds hx)).mem_iff.mp (hU.mem_nhds hx)
  have hX' : CMDiff 1 (T% ((ρ : M → ℝ) • X)) :=
    (ρ.contMDiff.of_le (by simp)).contMDiffOn.smul_section_of_tsupport hU hρ hX
  have hY' : CMDiff 1 (T% ((ρ : M → ℝ) • Y)) :=
    (ρ.contMDiff.of_le (by simp)).contMDiffOn.smul_section_of_tsupport hU hρ hY
  have hσ' : CMDiff 2 (T% ((ρ : M → ℝ) • σ)) :=
    (ρ.contMDiff.of_le (by simp)).contMDiffOn.smul_section_of_tsupport hU hρ hσ
  have hρx : (ρ : M → ℝ) x = 1 := ρ.eventuallyEq_one.self_of_nhds
  -- The cut-off fields agree with the inputs near `x`. The tangent fields are compared at the
  -- type `TangentSpace I y`, which is `E` by definition, so `rfl` closes the comparison.
  rw [curvatureOperator_congr_of_eventuallyEq (n := 1) le_rfl hX' hY'
    (by rwa [one_add_one_eq_two])
    (ρ.eventuallyEq_one.mono fun y hy ↦ by
      simp only [Pi.smul_apply', hy, Pi.one_apply, one_smul]; rfl)
    (ρ.eventuallyEq_one.mono fun y hy ↦ by
      simp only [Pi.smul_apply', hy, Pi.one_apply, one_smul]; rfl)
    (ρ.eventuallyEq_one.mono fun y hy ↦ by simp only [Pi.smul_apply', hy, Pi.one_apply, one_smul]),
    ← curvatureTensor_apply_of_contMDiff cov x hX' hY' hσ']
  simp only [Pi.smul_apply', hρx, one_smul]

/-- Evaluation on smooth sections uniquely characterizes the pointwise curvature tensor. -/
theorem eq_curvatureTensor_iff (x : M)
    (R : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] V x →ₗ[ℝ] V x) :
    R = cov.curvatureTensor x ↔
      ∀ (X Y : Π y : M, TangentSpace I y) (σ : Π y : M, V y),
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% σ) →
          R (X x) (Y x) (σ x) = cov.curvatureOperator X Y σ x := by
  constructor
  · rintro rfl X Y σ hX hY hσ
    exact curvatureTensor_apply cov x hX hY hσ
  · intro h
    ext u v w
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
    rw [curvatureTensor_apply cov x hX hY hσ]
    exact h X Y σ hX hY hσ

/-- Two `C¹` connections which agree on every smooth section have the same curvature tensor.
A connection is unconstrained on sections which are not differentiable, so this is the form in
which two connections determined by the same data, such as two Levi-Civita connections of one
metric, are compared. -/
theorem curvatureTensor_congr {cov' : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov' 1]
    (h : ∀ σ : Π y : M, V y, CMDiff ∞ (T% σ) → ∀ y, cov σ y = cov' σ y) (x : M) :
    cov.curvatureTensor x = cov'.curvatureTensor x := by
  -- The two connections agree on differentiable sections, since their difference is a tensor.
  have h' ⦃σ : Π y : M, V y⦄ ⦃y : M⦄ (hσ : MDiffAt (T% σ) y) : cov σ y = cov' σ y := by
    obtain ⟨τ, hτ, hτy⟩ := exists_contMDiff_section_eq I F ∞ (σ y)
    have hdiff := cov.difference_apply cov' (hτ.mdifferentiable (by simp) y)
    rw [h τ hτ y, sub_self, hτy, cov.difference_apply cov' hσ] at hdiff
    exact sub_eq_zero.1 hdiff
  refine (eq_curvatureTensor_iff cov' x _).2 fun X Y σ hX hY hσ ↦ ?_
  have hd {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
      MDiffAt (T% (fun y ↦ cov' σ y (Z y))) x :=
    cov'.mdifferentiable_apply (hZ.of_le (by simp)) (hσ.of_le (by simp)) x
  rw [curvatureTensor_apply cov x hX hY hσ]
  exact cov.curvatureOperator_congr_covariantDerivative h'
    (.of_forall (hσ.mdifferentiable (by simp))) (hd hX) (hd hY)

/-- Swapping the two tangent-vector arguments negates the curvature endomorphism. -/
theorem curvatureTensor_antisymm (x : M) (u v : TangentSpace I x) :
    cov.curvatureTensor x u v = -cov.curvatureTensor x v u := by
  ext w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  simp only [LinearMap.neg_apply, curvatureTensor_apply cov x hX hY hσ,
    curvatureTensor_apply cov x hY hX hσ]
  exact congrFun (curvatureOperator_antisymm cov X Y σ) x

/-- The curvature endomorphism vanishes when its tangent-vector arguments coincide. -/
@[simp]
theorem curvatureTensor_self (x : M) (u : TangentSpace I x) :
    cov.curvatureTensor x u u = 0 := by
  ext w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  simp [curvatureTensor_apply cov x hX hX hσ]

/-- On a base of tangent dimension at most one, every `C¹` connection has zero
curvature: the alternating pair of tangent arguments is necessarily dependent. -/
theorem curvatureTensor_eq_zero_of_finrank_le_one (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) ≤ 1) : cov.curvatureTensor x = 0 := by
  obtain ⟨z, hz⟩ := finrank_le_one_iff.mp hdim
  ext u v w
  obtain ⟨a, rfl⟩ := hz u
  obtain ⟨b, rfl⟩ := hz v
  simp

end CovariantDerivative
