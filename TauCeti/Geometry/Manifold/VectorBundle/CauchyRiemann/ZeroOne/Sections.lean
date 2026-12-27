/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.SmoothKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Smooth sections and forms of a real Cauchy–Riemann operator

The smooth forms of type `(0,1)` on a complex curve with values in a complex vector bundle form a
real submodule of the smooth one-forms. It is stable under multiplication by complex numbers, so it
is a complex vector space. A smooth real Cauchy–Riemann operator is a real linear map from smooth
sections into this submodule. Its kernel is the space of smooth solutions of `D s = 0`, regarded as
a subspace of all sections in `TauCeti.IsRealCauchyRiemannOperator.smoothKernel`
(`TauCeti.IsRealCauchyRiemannOperator.kerSmoothLEquivSmoothKernel`).
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSmoothZeroOne : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (F V) in
/-- The real submodule of smooth forms of type `(0,1)` on a complex curve. -/
def smoothZeroOneSections :
    Submodule ℝ (Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯) where
  carrier := {s | ∀ x, s x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule x}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hs ht x := Submodule.add_mem _ (hs x) (ht x)
  smul_mem' c _ hs x := Submodule.smul_mem
    (((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x).restrictScalars ℝ) c (hs x)

@[simp]
theorem mem_smoothZeroOneSections_iff
    {s : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯} :
    s ∈ smoothZeroOneSections F V ↔ ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (s x) := by
  -- The carrier was defined by pointwise membership in the fibre submodules.
  change (∀ x, s x ∈ (ofComplexManifold ℂ M).zeroOneFormSubmodule x) ↔ _
  simp only [mem_zeroOneFormSubmodule_iff]

namespace smoothZeroOneSections

/-- Complex numbers act on smooth `(0,1)`-forms through the values. -/
instance instSMulComplex : SMul ℂ (smoothZeroOneSections F V) where
  smul c η := ⟨c • η.val, mem_smoothZeroOneSections_iff.2 fun x ↦
    (mem_zeroOneFormSubmodule_iff _ x _).1 (Submodule.smul_mem _ c
      ((mem_zeroOneFormSubmodule_iff _ x _).2 (mem_smoothZeroOneSections_iff.1 η.property x)))⟩

@[simp]
theorem val_complex_smul (c : ℂ) (η : smoothZeroOneSections F V) : (c • η).val = c • η.val :=
  (rfl)

/-- The smooth `(0,1)`-forms with values in a complex vector bundle are a complex vector space. -/
instance instModuleComplex : Module ℂ (smoothZeroOneSections F V) :=
  Subtype.val_injective.module ℂ (smoothZeroOneSections F V).subtype.toAddMonoidHom val_complex_smul

instance instIsScalarTowerComplex : IsScalarTower ℝ ℂ (smoothZeroOneSections F V) where
  smul_assoc r c η := Subtype.ext (smul_assoc r c η.val)

end smoothZeroOneSections

variable {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

namespace IsRealCauchyRiemannOperator

/-- The real Cauchy–Riemann operator as a linear map on smooth sections. -/
def smoothL : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯ →ₗ[ℝ] smoothZeroOneSections F V where
  toFun s := ⟨⟨D s, hDs.contMDiff_univ (by simpa using s.contMDiff)⟩,
    mem_smoothZeroOneSections_iff.2 (hD.isZeroOneForm s)⟩
  map_add' s t := Subtype.ext <| ContMDiffSection.ext fun x ↦
    hD.add ((s.contMDiff x).mdifferentiableAt (by simp))
      ((t.contMDiff x).mdifferentiableAt (by simp))
  map_smul' c s := Subtype.ext <| ContMDiffSection.ext fun x ↦
    hD.smul_const c ((s.contMDiff x).mdifferentiableAt (by simp))

@[simp]
theorem smoothL_apply (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) (x : M) :
    (hD.smoothL hDs s).val x = D s x := by
  simp [smoothL]

/-- A smooth section `s` solves `D s = 0` as an equation of smooth `(0,1)`-forms if and only if it
does so pointwise. -/
@[simp]
theorem smoothL_eq_zero_iff (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) : hD.smoothL hDs s = 0 ↔ D s = 0 := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)⟩
  · rw [← hD.smoothL_apply hDs s x, h, ZeroMemClass.coe_zero, ContMDiffSection.coe_zero,
      Pi.zero_apply]
  · rw [smoothL_apply, h, ZeroMemClass.coe_zero, ContMDiffSection.coe_zero, Pi.zero_apply]

/-- The kernel of `D` as a linear map on bundled smooth sections is the space
`TauCeti.IsRealCauchyRiemannOperator.smoothKernel` of smooth solutions of `D s = 0` among all
sections: the isomorphism forgets that a section is smooth. -/
def kerSmoothLEquivSmoothKernel : (hD.smoothL hDs).ker ≃ₗ[ℝ] hD.smoothKernel where
  toFun s := ⟨⇑s.val, hD.mem_smoothKernel_iff.2
    ⟨s.val.contMDiff, (hD.smoothL_eq_zero_iff hDs s.val).1 (LinearMap.mem_ker.1 s.property)⟩⟩
  invFun s := ⟨⟨s.val, (hD.mem_smoothKernel_iff.1 s.property).1⟩, LinearMap.mem_ker.2 <|
    (hD.smoothL_eq_zero_iff hDs _).2 (hD.mem_smoothKernel_iff.1 s.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_kerSmoothLEquivSmoothKernel_apply (s : (hD.smoothL hDs).ker) :
    (hD.kerSmoothLEquivSmoothKernel hDs s : Π x, V x) = s.val :=
  (rfl)

@[simp]
theorem coe_kerSmoothLEquivSmoothKernel_symm_apply (s : hD.smoothKernel) :
    ⇑((hD.kerSmoothLEquivSmoothKernel hDs).symm s).val = (s : Π x, V x) :=
  (rfl)

end IsRealCauchyRiemannOperator

end TauCeti
