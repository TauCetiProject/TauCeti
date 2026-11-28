/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.RealSmooth
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Cauchy–Riemann differentiation under a positive point twist

In a chart of a positive point twist, multiplication by its canonical section is multiplication
by a holomorphic scalar. The same scalar multiplies the Cauchy–Riemann derivative in that chart.
On native forms the multiplication is postcomposition by the fibre map and preserves type
`(0,1)`.
-/

public noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : X → Type*) [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

variable [IsManifold 𝓘(ℂ) ∞ X] in
/-- In a chart of a positive point twist, the Cauchy–Riemann derivative of the section obtained by
canonical multiplication equals the derivative of the original coordinate function multiplied by
the same holomorphic scalar. -/
theorem dbarFunction_pointTwistMul_localTriv {x z : X} {i : X × Bool} {s : ∀ y, E y}
    (hz : z ∈ (pointTwistCore F E x).baseSet i)
    (hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F)
      (fun y ↦ (trivializationAt F E i.1 ⟨y, s y⟩).2) z) :
    (ofComplexManifold ℂ X).dbarFunction
        (fun y ↦ ((pointTwistCore F E x).localTriv i ⟨y, pointTwistMul F E x y (s y)⟩).2) z =
      pointTwistFactor x false i.2 z •
        (ofComplexManifold ℂ X).dbarFunction
          (fun y ↦ (trivializationAt F E i.1 ⟨y, s y⟩).2) z := by
  let j := ofComplexManifold ℂ X
  let f := pointTwistFactor x false i.2
  let u (y : X) := (trivializationAt F E i.1 ⟨y, s y⟩).2
  have hfC : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z :=
    (contMDiffOn_pointTwistFactor_false x i.2).contMDiffAt
      ((isOpen_pointTwistBaseSet x i.2).mem_nhds (mem_signedPointTwistCore_baseSet.1 hz).2)
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (hfC.restrictScalars ℝ).mdifferentiableAt (by simp)
  have hf0 : j.dbarFunction f z = 0 :=
    (dbarFunction_ofComplexManifold_eq_zero_iff hf).2 (hfC.mdifferentiableAt (by simp))
  have hEq : (fun y ↦
      ((pointTwistCore F E x).localTriv i ⟨y, pointTwistMul F E x y (s y)⟩).2) =ᶠ[𝓝 z] f • u := by
    filter_upwards [((pointTwistCore F E x).isOpen_baseSet i).mem_nhds hz] with y hy
    exact pointTwistCore_localTriv_pointTwistMul hy (s y)
  have hSmul : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, F →L[ℝ] F) ∞
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F) :=
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).contMDiff
  have hSmooth : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (f • u) z :=
    ((hSmul.mdifferentiableAt (by simp)).comp z hf).clm_apply hs
  have hProduct := (j.isRealCauchyRiemannOperator_dbarFunction (F := F)).apply_eq_of_eventuallyEq
    (Trivial.mdifferentiableAt_section_iff.2 hSmooth) hEq
  rw [hProduct, j.dbarFunction_smul hf hs, hf0]
  simp [f, j]

variable [∀ z, Module ℝ (E z)] [∀ z, IsScalarTower ℝ ℂ (E z)]

/-- Multiplication by the canonical section of the positive point twist on bundle-valued
one-forms. -/
def pointTwistMulForm (x : X) {z : X} (η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z :=
  ((pointTwistMul F E x z).restrictScalars ℝ).comp η

@[simp]
theorem pointTwistMulForm_apply (x : X) {z : X} (η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    pointTwistMulForm F E x η v = pointTwistMul F E x z (η v) := by
  unfold pointTwistMulForm
  rfl

variable [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- Canonical multiplication preserves the `(0,1)` condition. -/
theorem isZeroOneForm_pointTwistMulForm {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) X}
    {x z : X} {η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z} (hη : j.IsZeroOneForm η) :
    j.IsZeroOneForm (pointTwistMulForm F E x η) := by
  refine isZeroOneForm_iff.2 fun v ↦ ?_
  rw [pointTwistMulForm_apply, isZeroOneForm_iff.1 hη v, pointTwistMulForm_apply, map_neg, map_smul]
  rfl

/-- In a chart of the twist, a multiplied form is obtained by multiplying its original
fibre coordinates by the scalar of the canonical section. -/
theorem pointTwistMulForm_localTriv_apply {x z : X} {i : X × Bool}
    (hz : z ∈ (pointTwistCore F E x).baseSet i)
    (η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    ((pointTwistCore F E x).localTriv i ⟨z, pointTwistMulForm F E x η v⟩).2 =
      pointTwistFactor x false i.2 z • (trivializationAt F E i.1 ⟨z, η v⟩).2 := by
  rw [pointTwistMulForm_apply, pointTwistCore_localTriv_pointTwistMul hz]

variable [IsManifold 𝓘(ℂ) ∞ X] in
/-- For bundle operators read as coefficientwise `∂bar` in the corresponding holomorphic charts,
the derivative after canonical multiplication is the canonical multiplication of the original
derivative. The conclusion is an equality of forms in the native twist fibre. -/
theorem eq_pointTwistMulForm_of_localTriv_dbarFunction {x z : X} {i : X × Bool} {s : ∀ y, E y}
    (hz : z ∈ (pointTwistCore F E x).baseSet i)
    (hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F)
      (fun y ↦ (trivializationAt F E i.1 ⟨y, s y⟩).2) z)
    {η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z}
    {η' : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z}
    (hη : ∀ v, (trivializationAt F E i.1 ⟨z, η v⟩).2 =
      (ofComplexManifold ℂ X).dbarFunction
        (fun y ↦ (trivializationAt F E i.1 ⟨y, s y⟩).2) z v)
    (hTwisted : ∀ v, ((pointTwistCore F E x).localTriv i ⟨z, η' v⟩).2 =
      (ofComplexManifold ℂ X).dbarFunction
        (fun y ↦ ((pointTwistCore F E x).localTriv i ⟨y, pointTwistMul F E x y (s y)⟩).2) z v) :
    η' = pointTwistMulForm F E x η := by
  let e := (pointTwistCore F E x).localTriv i
  have hz' : z ∈ e.baseSet := by
    change z ∈ ((pointTwistCore F E x).localTriv i).baseSet
    rwa [← VectorBundleCore.baseSet_at]
  apply ContinuousLinearMap.ext
  intro v
  have h : (e ⟨z, η' v⟩).2 = (e ⟨z, pointTwistMulForm F E x η v⟩).2 := by
    rw [hTwisted v, dbarFunction_pointTwistMul_localTriv F E hz hs,
      pointTwistMulForm_localTriv_apply F E hz, smul_apply, hη v]
  simpa only [e.symm_apply_apply_mk hz'] using congrArg (e.symm z) h

section SmoothForms

variable [IsManifold 𝓘(ℂ) ∞ X] [∀ z, IsTopologicalAddGroup (E z)]
  [∀ z, ContinuousSMul ℝ (E z)]

local instance instVectorBundleRealPointTwistDbar : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

local instance instVectorBundleRealPointTwistDbarTarget (x : X) :
    VectorBundle ℝ F (pointTwistCore F E x).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ F _

local instance instTopologicalAddGroupPointTwistDbarTarget (x : X) :
    ∀ z, IsTopologicalAddGroup ((pointTwistCore F E x).Fiber z) :=
  VectorBundle.isTopologicalAddGroup ℝ F _

local instance instContinuousSMulPointTwistDbarTarget (x : X) :
    ∀ z, ContinuousSMul ℝ ((pointTwistCore F E x).Fiber z) :=
  VectorBundle.continuousSMul ℝ F _

variable [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, ℂ)]

/-- Multiplication by the canonical section of a positive point twist preserves smoothness of
bundle-valued one-forms. -/
theorem contMDiff_pointTwistMulForm {x : X} {η : Π z : X, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z}
    (hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞
      (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] F) z (η z))) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞
      (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] F) z (pointTwistMulForm F E x (η z))) := by
  classical
  intro z₀
  let i : X × Bool := (z₀, decide (z₀ = x))
  let e := trivializationAt (ℂ →L[ℝ] F) (fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z) z₀
  let e' := trivializationAt (ℂ →L[ℝ] F)
    (fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z) z₀
  have hi : z₀ ∈ (pointTwistCore F E x).baseSet i := by
    simpa only [i, signedPointTwistCore_indexAt] using (pointTwistCore F E x).mem_baseSet_at z₀
  have hz₀ : z₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ z₀
  have hz₀' : z₀ ∈ e'.baseSet := mem_baseSet_trivializationAt _ _ z₀
  have hcoord := (e.contMDiffAt_section_iff (s := η) hz₀).1 (hη z₀)
  refine (e'.contMDiffAt_section_iff (s := fun z ↦ pointTwistMulForm F E x (η z)) hz₀').2 ?_
  have hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pointTwistFactor x false i.2) z₀ := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((contMDiffOn_pointTwistFactor_false (n := ∞) x i.2).contMDiffAt
        ((isOpen_pointTwistBaseSet x i.2).mem_nhds
          (mem_signedPointTwistCore_baseSet.1 hi).2)).restrictScalars ℝ
  let : NormedAddCommGroup (ℂ →L[ℝ] F) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  have hScale : ContDiff ℝ ∞ (fun p : ℂ × (ℂ →L[ℝ] F) ↦ p.1 • p.2) := contDiff_smul
  have hm := hScale.contMDiff.contMDiffAt.comp z₀ (hf.prodMk_space hcoord)
  refine hm.congr_of_eventuallyEq ?_
  filter_upwards [((pointTwistCore F E x).isOpen_baseSet i).mem_nhds hi] with z hz
  have hz₁ := (mem_signedPointTwistCore_baseSet.1 hz).1
  have hz₂ : z ∈ (trivializationAt F (pointTwistCore F E x).Fiber z₀).baseSet := by
    rw [signedPointTwistCore_trivializationAt, ← VectorBundleCore.baseSet_at]
    exact hz
  rw [Function.comp_apply]
  dsimp only [e, e']
  rw [hom_trivializationAt_apply, hom_trivializationAt_apply]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    smul_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hz₁,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hz₂,
    signedPointTwistCore_trivializationAt]
  exact pointTwistMulForm_localTriv_apply F E hz _ _

/-- Canonical multiplication as a real linear map on smooth sections. -/
def pointTwistMulSmoothₗ (x : X) :
    Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℂ); F, (pointTwistCore F E x).Fiber⟯ where
  toFun s := ⟨fun z ↦ pointTwistMul F E x z (s z),
    contMDiff_pointTwistMul_section_real s.contMDiff⟩
  map_add' s t := ContMDiffSection.ext fun z ↦ map_add (pointTwistMul F E x z) (s z) (t z)
  map_smul' c s := ContMDiffSection.ext fun z ↦
    map_smul ((pointTwistMul F E x z).restrictScalars ℝ) c (s z)

omit [∀ z, IsTopologicalAddGroup (E z)] [∀ z, ContinuousSMul ℝ (E z)] in
@[simp]
theorem pointTwistMulSmoothₗ_apply (x : X) (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, E⟯) (z : X) :
    pointTwistMulSmoothₗ F E x s z = pointTwistMul F E x z (s z) := by
  unfold pointTwistMulSmoothₗ
  rfl

/-- Canonical multiplication as a real linear map on smooth bundle-valued one-forms. -/
def pointTwistMulFormₗ (x : X) :
    Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z⟯ where
  toFun η := ⟨fun z ↦ pointTwistMulForm F E x (η z), contMDiff_pointTwistMulForm F E η.contMDiff⟩
  map_add' η θ := ContMDiffSection.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ by
    simp
    rfl
  map_smul' c η := ContMDiffSection.ext fun z ↦ ContinuousLinearMap.ext fun v ↦ by
    change pointTwistMul F E x z (c • η z v) = c • pointTwistMul F E x z (η z v)
    exact map_smul ((pointTwistMul F E x z).restrictScalars ℝ) c (η z v)

@[simp]
theorem pointTwistMulFormₗ_apply (x : X)
    (η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z⟯)
    (z : X) : pointTwistMulFormₗ F E x η z = pointTwistMulForm F E x (η z) := by
  unfold pointTwistMulFormₗ
  rfl

end SmoothForms

end TauCeti
