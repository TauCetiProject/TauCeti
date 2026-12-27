/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Contracting a section with a section of the dual bundle

A smooth section `ε` of the dual `V* = Hom(V, ℝ)` of a real vector bundle `V` contracts a smooth
section `s` of `V` to the smooth function `x ↦ ε x (s x)` (`TauCeti.contractSection`). The
contraction is linear over the smooth functions in the section (`TauCeti.contractSection_add`,
`TauCeti.contractSection_smul`) and in the dual section (`TauCeti.contractSection_add_left`,
`TauCeti.contractSection_smul_left`). For the tangent bundle, it pairs a covector field with a
vector field.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
  (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))

/-- The **contraction** `x ↦ ε x (s x)` of a smooth section `s` of `V` with a smooth section `ε` of
the dual `V* = Hom(V, ℝ)`, as a smooth function. -/
def contractSection (s : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ ε x (s x), (Bundle.Trivial.contMDiff_mk_iff.1 (hε.clm_bundle_apply s.contMDiff)).2⟩

@[simp]
theorem contractSection_apply (s : Cₛ^∞⟮I; F, V⟯) (x : M) :
    contractSection hε s x = ε x (s x) :=
  (rfl)

@[simp]
theorem contractSection_add (s t : Cₛ^∞⟮I; F, V⟯) :
    contractSection hε (s + t) = contractSection hε s + contractSection hε t := by
  ext x
  simp

@[simp]
theorem contractSection_sub (s t : Cₛ^∞⟮I; F, V⟯) :
    contractSection hε (s - t) = contractSection hε s - contractSection hε t := by
  ext x
  simp

/-- The contraction is linear over the smooth functions. -/
@[simp]
theorem contractSection_smul (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    contractSection hε (f • s) = f * contractSection hε s := by
  ext x
  simp

@[simp]
theorem contractSection_zero : contractSection hε (0 : Cₛ^∞⟮I; F, V⟯) = 0 := by
  ext x
  simp

@[simp]
theorem contractSection_neg (s : Cₛ^∞⟮I; F, V⟯) :
    contractSection hε (-s) = -contractSection hε s := by
  ext x
  simp

/-! ### Linearity in the dual section -/

@[simp]
theorem contractSection_zero_left (s : Cₛ^∞⟮I; F, V⟯) :
    contractSection (0 : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯).contMDiff s =
      0 := by
  ext x
  simp

@[simp]
theorem contractSection_add_left
    (α β : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    contractSection (α + β).contMDiff s =
      contractSection α.contMDiff s + contractSection β.contMDiff s := by
  ext x
  simp

@[simp]
theorem contractSection_neg_left
    (α : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    contractSection (-α).contMDiff s = -contractSection α.contMDiff s := by
  ext x
  simp

@[simp]
theorem contractSection_sub_left
    (α β : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    contractSection (α - β).contMDiff s =
      contractSection α.contMDiff s - contractSection β.contMDiff s := by
  ext x
  simp

/-- The contraction is linear over the smooth functions in the dual section. -/
@[simp]
theorem contractSection_smul_left (f : C^∞⟮I, M; ℝ⟯)
    (α : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯) (s : Cₛ^∞⟮I; F, V⟯) :
    contractSection (f • α).contMDiff s = f * contractSection α.contMDiff s := by
  ext x
  simp

end TauCeti
