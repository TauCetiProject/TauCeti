/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The connection induced on covariant bilinear forms

The iterated Hom connection on covariant bilinear forms agrees with the native bilinear
tensor derivative. Its right contraction is a smooth bilinear-form section for smooth data.
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

section HomFibreInstances

-- The Hom connection needs continuous addition on its target fibres. For the generic fibres
-- below, use the continuous-linear-map topology on the dual and then on the outer Hom space
-- so that the additive instances for the iterated Hom connection use these same topologies.
variable {M : Type*} {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]

private abbrev homFibreTopology : ∀ x : M, TopologicalSpace (V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.topologicalSpace

private abbrev bilinearFibreTopology : ∀ x : M, TopologicalSpace (V x →L[ℝ] V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.topologicalSpace

attribute [local instance] homFibreTopology bilinearFibreTopology

private theorem homFibreIsTopologicalAddGroup : ∀ x : M, IsTopologicalAddGroup (V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.isTopologicalAddGroup

private theorem bilinearFibreIsTopologicalAddGroup :
    ∀ x : M, IsTopologicalAddGroup (V x →L[ℝ] V x →L[ℝ] ℝ) :=
  fun _ ↦ ContinuousLinearMap.isTopologicalAddGroup

end HomFibreInstances

attribute [local instance] homFibreTopology bilinearFibreTopology
  homFibreIsTopologicalAddGroup bilinearFibreIsTopologicalAddGroup

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V)

/-- The connection induced on covariant bilinear forms by the native iterated Hom connection.
The value bundle has its ordinary flat connection. -/
def bilinear : CovariantDerivative I (F →L[ℝ] F →L[ℝ] ℝ)
    (fun x : M ↦ V x →L[ℝ] V x →L[ℝ] ℝ) :=
  cov.hom (cov.hom (trivial ℝ))

/-- The bilinear connection is the iterated Hom connection with flat scalar values. -/
theorem bilinear_def : cov.bilinear = cov.hom (cov.hom (trivial ℝ)) :=
  (rfl)

/-- At a nondifferentiable bilinear-form section the induced connection is zero. -/
@[simp]
theorem bilinear_eq_zero_of_not_mdifferentiableAt
    {b : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ} {x : M}
    (hb : ¬ MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun z : M ↦ V z →L[ℝ] V z →L[ℝ] ℝ) y (b y)) x) :
    cov.bilinear b x = 0 := by
  rw [bilinear_def, hom_eq_zero_of_not_mdifferentiableAt _ _ hb]

/-- On a differentiable bilinear-form section, the induced Hom derivative agrees with the
bilinear-tensor derivative. The derivative direction is first on the left and last on the right.
-/
theorem bilinear_apply
    {b : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ} {x : M}
    (hb : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun z : M ↦ V z →L[ℝ] V z →L[ℝ] ℝ) y (b y)) x)
    (a : TangentSpace I x) (u v : V x) :
    cov.bilinear b x a u v = cov.derivBilinearTensor b x u v a := by
  let U := extend F u
  let W := extend F v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I F u
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I F v
  have hpair ⦃σ τ : Π y : M, V y⦄ (hσ : MDiffAt (T% σ) x)
      (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ b y (σ y) (τ y)) x :=
    hb.clm_bundle_apply₂_trivial hσ hτ
  have h := hom_hom_apply cov cov (trivial ℝ) hb hU hW a
  rw [trivial_apply] at h
  rw [cov.derivBilinearTensor_apply_eq_extend hpair]
  simpa only [bilinear, U, W, extend_apply_self] using h

section Smooth

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative cov ∞]

/-- The connection on covariant bilinear forms induced by a smooth connection is smooth. -/
instance : ContMDiffCovariantDerivative cov.bilinear ∞ := by
  rw [bilinear_def]
  infer_instance

/-- Evaluating the derivative of a bilinear form that is `C²` at `x` on three sections
differentiable at `x` gives a scalar function differentiable at `x`. -/
theorem mdifferentiableAt_bilinear_apply
    {b : Π y : M, V y →L[ℝ] V y →L[ℝ] ℝ} {x : M}
    (hb : ContMDiffAt I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 2
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z : M ↦ V z →L[ℝ] V z →L[ℝ] ℝ) y (b y)) x)
    {Y : Π y : M, TangentSpace I y} {U W : Π y : M, V y}
    (hY : MDiffAt (T% Y) x) (hU : MDiffAt (T% U) x) (hW : MDiffAt (T% W) x) :
    MDiffAt (fun y ↦ cov.bilinear b y (Y y) (U y) (W y)) x := by
  let _ : ContMDiffCovariantDerivative cov.bilinear 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov.bilinear ∞).one_of_contMDiff
  obtain ⟨s, hs, hb⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hb
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
  have hD := (cov.bilinear.contMDiffCovariantDerivativeOn_of_isOpen (n := 1) hu).contMDiff
    (σ := b) (by simpa only [show (1 : ℕ∞ω) + 1 = 2 by norm_num] using hb.mono hus)
  have hDx := ((hD x hxu).contMDiffAt (hu.mem_nhds hxu)).mdifferentiableAt (by simp)
  exact (hDx.clm_bundle_apply hY).clm_bundle_apply₂_trivial hU hW

/-- The curvature of the induced bilinear connection is the negative sum of the curvature
actions on the two arguments. -/
@[simp]
theorem curvatureTensor_bilinear_apply (x : M) (u v : TangentSpace I x)
    (B : V x →L[ℝ] V x →L[ℝ] ℝ) (s t : V x) :
    cov.bilinear.curvatureTensor x u v B s t =
      -(B (cov.curvatureTensor x u v s) t + B s (cov.curvatureTensor x u v t)) := by
  -- The smoothness instance in curvatureTensor depends on the connection, so
  -- rewriting the connection by bilinear_def would give an ill-typed motive.
  change (cov.hom (cov.hom (trivial ℝ))).curvatureTensor x u v B s t = _
  simp only [curvatureTensor_hom_apply, sub_apply, curvatureTensor_trivial,
    LinearMap.zero_apply, zero_sub]
  abel

end Smooth

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Contracting the last input of the covariant derivative of a bilinear form with a vector
field gives another bilinear-form section. -/
def bilinearDerivativeApplyRight
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (W : Π y : M, TangentSpace I y) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  letI := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) y).isNormableSpace
  (ContinuousLinearMap.compL ℝ (TangentSpace I y) (TangentSpace I y →L[ℝ] ℝ) ℝ
    (ContinuousLinearMap.apply ℝ ℝ (W y))) ∘L cov.bilinear B y

omit [T2Space M] in
/-- The right contraction evaluates the last input of the bilinear derivative. -/
@[simp]
theorem bilinearDerivativeApplyRight_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (W : Π y : M, TangentSpace I y) (y : M) (u v : TangentSpace I y) :
    cov.bilinearDerivativeApplyRight B W y u v = cov.bilinear B y u v (W y) :=
  (rfl)

/-- Right contraction with a smooth field preserves smoothness of the bilinear derivative. -/
theorem contMDiff_bilinearDerivativeApplyRight
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)))
    {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
        y (cov.bilinearDerivativeApplyRight B W y)) := by
  have hK := cov.bilinear.contMDiff_covariantDerivative (n := ∞) (by simpa using hB)
  refine (TauCeti.Manifold.contMDiff_hom_iff (cov.bilinearDerivativeApplyRight B W)).2 fun U hU ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun y ↦ cov.bilinearDerivativeApplyRight B W y (U y))).2
    fun V hV ↦ ?_
  have hKU := hK.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] E →L[ℝ] ℝ)
    (E₁ := TangentSpace I) (E₂ := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) hU
  have hKUV := hKU.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₁ := TangentSpace I) (E₂ := fun y ↦ TangentSpace I y →L[ℝ] ℝ) hV
  simpa only [bilinearDerivativeApplyRight_apply] using
    hKUV.clm_bundle_apply (F₁ := E) (F₂ := ℝ)
      (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) hW

/-- The scalar evaluation of the right contraction of the derivative of a bilinear form
that is `C²` at `x` is differentiable at `x` when the contracted field and both input
sections are differentiable there. -/
theorem mdifferentiableAt_bilinearDerivativeApplyRight_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) x)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x)
    {σ τ : Π y : M, TangentSpace I y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ cov.bilinearDerivativeApplyRight B W y (σ y) (τ y)) x := by
  simpa only [bilinearDerivativeApplyRight_apply] using
    cov.mdifferentiableAt_bilinear_apply hB hσ hτ hW

end CovariantDerivative
