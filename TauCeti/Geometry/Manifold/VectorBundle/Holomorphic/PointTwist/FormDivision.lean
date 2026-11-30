/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.RealSmooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Constructions
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Dividing forms that vanish near a positive point twist

On the complement of the twisting point the canonical section of the positive point twist
identifies the twisted and original coefficient fibres. A `C^n` twisted form that vanishes
near the point can be divided by that canonical section, extending the quotient by zero.
The unique `C^n` quotient preserves type `(0,1)` and has the same closed support.
-/

public noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : X → Type*) [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [∀ z, Module ℝ (E z)]
  [∀ z, IsScalarTower ℝ ℂ (E z)] [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- Divide a twisted tangent-Hom value by the canonical section, extended by zero at the twisting
point. -/
def pointTwistDivForm (x : X) {z : X}
    (η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z :=
  ((pointTwistDiv F E x z).restrictScalars ℝ).comp η

@[simp]
theorem pointTwistDivForm_apply (x : X) {z : X}
    (η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    pointTwistDivForm F E x η v = pointTwistDiv F E x z (η v) :=
  (rfl)

@[simp]
theorem pointTwistDivForm_zero (x z : X) :
    pointTwistDivForm F E x (z := z) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [pointTwistDivForm_apply, zero_apply]
  exact (pointTwistDiv F E x z).map_zero

@[simp]
theorem pointTwistDivForm_self (x : X)
    (η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (pointTwistCore F E x).Fiber x) :
    pointTwistDivForm F E x η = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [pointTwistDivForm_apply, pointTwistDiv_self, zero_apply]
  -- The complex-linear division and real-linear form use the same zero in the fibre `E x`.
  exact Eq.refl (0 : E x)

/-- Canonical multiplication recovers a twisted form whose value is zero if the point is the
centre of the twist. -/
@[simp↓]
theorem pointTwistMul_pointTwistDivForm_apply {x z : X}
    {η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z}
    (hη : z = x → η = 0) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    pointTwistMul F E x z (pointTwistDivForm F E x η v) = η v := by
  by_cases hz : z = x
  · subst z
    simp only [pointTwistMul_self, zero_apply, hη rfl]
    -- Both maps take their zero value in the model fibre of the twist core at `x`.
    exact Eq.refl (0 : (pointTwistCore F E x).Fiber x)
  · rw [pointTwistDivForm_apply]
    exact pointTwistMul_pointTwistDiv (F := F) (E := E) hz (η v)

/-- For a form that vanishes at the twisting point, its quotient vanishes exactly when the form
does. -/
theorem pointTwistDivForm_eq_zero_iff {x z : X}
    {η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z}
    (hη : z = x → η = 0) : pointTwistDivForm F E x η = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ by rw [h, pointTwistDivForm_zero]⟩
  rw [← pointTwistMul_pointTwistDivForm_apply F E hη v, h, zero_apply, map_zero, zero_apply]
  -- Both zeros live in the model fibre of the twist core, read through different instances.
  rfl

variable [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- Fibrewise division preserves type `(0,1)`. -/
theorem isZeroOneForm_pointTwistDivForm {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) X}
    {x z : X} {η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z}
    (hη : j.IsZeroOneForm η) : j.IsZeroOneForm (pointTwistDivForm F E x η) := by
  unfold pointTwistDivForm
  exact hη.restrictScalars_comp (W := E) (pointTwistDiv F E x z)

section SmoothForms

variable [IsManifold 𝓘(ℂ) ∞ X] [∀ z, IsTopologicalAddGroup (E z)]
  [∀ z, ContinuousSMul ℝ (E z)]

local instance instVectorBundleRealPointTwistFormDivision : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

local instance instVectorBundleRealPointTwistFormDivisionTwisted (x : X) :
    VectorBundle ℝ F (pointTwistCore F E x).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ F _

local instance instTopologicalAddGroupPointTwistFormDivision (x : X) :
    ∀ z, IsTopologicalAddGroup ((pointTwistCore F E x).Fiber z) :=
  VectorBundle.isTopologicalAddGroup ℝ F _

local instance instContinuousSMulPointTwistFormDivision (x : X) :
    ∀ z, ContinuousSMul ℝ ((pointTwistCore F E x).Fiber z) :=
  VectorBundle.continuousSMul ℝ F _

variable {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F E 𝓘(ℝ, ℂ)]

private theorem contMDiffAt_pointTwistDivForm_of_ne {x y : X} (hy : y ≠ x)
    (η : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z⟯) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] F) z (pointTwistDivForm F E x (η z))) y := by
  let e := trivializationAt (ℂ →L[ℝ] F)
    (fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z) y
  let e' := trivializationAt (ℂ →L[ℝ] F)
    (fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z) y
  have he : y ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have he' : y ∈ e'.baseSet := mem_baseSet_trivializationAt _ _ _
  have hy' : y ∈ (pointTwistCore F E x).baseSet (y, false) :=
    mem_signedPointTwistCore_baseSet.2 ⟨mem_baseSet_trivializationAt _ _ _, by simpa using hy⟩
  refine (e.contMDiffAt_section_iff he).2
    (((e'.contMDiffAt_section_iff he').1 (η.contMDiff y)).congr_of_eventuallyEq ?_)
  filter_upwards [((pointTwistCore F E x).isOpen_baseSet (y, false)).mem_nhds hy'] with z hz
  have hzE := (mem_signedPointTwistCore_baseSet.1 hz).1
  have hzTw : z ∈ (trivializationAt F (pointTwistCore F E x).Fiber y).baseSet := by
    rw [signedPointTwistCore_trivializationAt_of_ne hy]
    rw [signedPointTwistCore_localTriv_baseSet]
    exact mem_signedPointTwistCore_baseSet.1 hz
  dsimp only [e, e']
  rw [hom_trivializationAt_apply, hom_trivializationAt_apply]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    pointTwistDivForm_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzE,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hzTw,
    signedPointTwistCore_trivializationAt_of_ne hy]
  exact trivializationAt_pointTwistDiv (F := F) (E := E) (s := true) hz _

/-- A `C^n` twisted form vanishing near the centre has a `C^n` canonical quotient. -/
def pointTwistDivSmoothForm {x : X}
    (η : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z⟯)
    (hη : ∀ᶠ z in 𝓝 x, η z = 0) :
    Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z⟯ where
  toFun z := pointTwistDivForm F E x (η z)
  contMDiff_toFun := by
    intro y
    by_cases hy : y = x
    · subst y
      have hzero := Bundle.contMDiff_zeroSection (IB := 𝓘(ℝ, ℂ)) (n := n)
        (F := ℂ →L[ℝ] F) ℝ (fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z) x
      refine hzero.congr_of_eventuallyEq ?_
      filter_upwards [hη] with z hz
      rw [hz, pointTwistDivForm_zero]
      simp only [Bundle.zeroSection]
    · exact contMDiffAt_pointTwistDivForm_of_ne F E hy η

@[simp]
theorem pointTwistDivSmoothForm_apply {x : X}
    (η : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z⟯)
    (hη : ∀ᶠ z in 𝓝 x, η z = 0) (z : X) :
    pointTwistDivSmoothForm F E η hη z = pointTwistDivForm F E x (η z) :=
  (rfl)

/-- The canonical multiplier recovers the input from its quotient at every point. -/
@[simp↓]
theorem pointTwistMul_pointTwistDivSmoothForm_apply {x : X}
    (η : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z⟯)
    (hη : ∀ᶠ z in 𝓝 x, η z = 0) (z : X) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    pointTwistMul F E x z (pointTwistDivSmoothForm F E η hη z v) = η z v :=
  pointTwistMul_pointTwistDivForm_apply F E (fun h ↦ h ▸ hη.self_of_nhds) v

/-- The quotient preserves the closed support of the input form exactly. -/
@[simp]
theorem tsupport_pointTwistDivSmoothForm {x : X}
    (η : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z⟯)
    (hη : ∀ᶠ z in 𝓝 x, η z = 0) :
    (pointTwistDivSmoothForm F E η hη).tsupport = η.tsupport := by
  rw [ContMDiffSection.tsupport_def, ContMDiffSection.tsupport_def]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, pointTwistDivSmoothForm_apply]
  exact not_congr (pointTwistDivForm_eq_zero_iff F E fun h ↦ h ▸ hη.self_of_nhds)

/-- A `C^n` twisted form vanishing near the twisting point has a unique `C^n` form which
multiplies by the canonical section to the input at every point. -/
theorem existsUnique_pointTwistMul_apply_eq_of_eventually_eq_zero {x : X}
    (η : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (pointTwistCore F E x).Fiber z⟯)
    (hη : ∀ᶠ z in 𝓝 x, η z = 0) :
    ∃! q : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun z : X ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] E z⟯,
      ∀ z v, pointTwistMul F E x z (q z v) = η z v := by
  refine ⟨pointTwistDivSmoothForm F E η hη, pointTwistMul_pointTwistDivSmoothForm_apply F E η hη,
    fun q hq ↦ ?_⟩
  have : PerfectSpace X := ChartedSpace.perfectSpace (H := ℂ)
  refine ContMDiffSection.eq_of_forall_ne (x := x) fun z hz ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [pointTwistDivSmoothForm_apply, pointTwistDivForm_apply, ← hq z v,
    pointTwistDiv_pointTwistMul hz]

end SmoothForms

end TauCeti
