/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Degree-zero forms as sections

A degree-zero form with values in a vector bundle `V` assigns to each point `x` an alternating map
of no tangent vectors, which is an element of `V x`. This file shows that the identification
preserves regularity, and packages it as a linear equivalence between smooth `V`-valued zero-forms
and smooth sections of `V`.

## Main declarations

* `TauCeti.isSmoothBundleForm_constOfIsEmpty_iff`: a section of `V` is `C^n` exactly when the
  zero-form it defines is.
* `TauCeti.SmoothBundleForm.degreeZeroEquiv`: the linear equivalence between smooth zero-forms and
  smooth sections.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I 1 M]

/-- A section `σ` of a vector bundle is `C^n` exactly when the zero-form with values `σ x` is. -/
theorem isSmoothBundleForm_constOfIsEmpty_iff {n : ℕ∞ω} {σ : (x : M) → V x} :
    IsSmoothBundleForm I F V n
        (fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (σ x)) ↔
      ContMDiff I (I.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (σ x)) := by
  let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv
  rw [isSmoothBundleForm_def]
  refine forall_congr' fun x₀ ↦ ?_
  rw [contMDiffAt_continuousAlternatingMap_bundle, contMDiffAt_section_iff]
  have h : (fun x ↦ ContinuousAlternatingMap.inCoordinates E F
        x₀ x x₀ x (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (σ x)))
      =ᶠ[nhds x₀] fun x ↦ L (trivializationAt F V x₀ ⟨x, σ x⟩).2 := by
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with x hx
    ext v
    simp [ContinuousAlternatingMap.inCoordinates, L, hx]
  refine (and_iff_right contMDiffAt_id).trans ⟨fun hc ↦ ?_, fun hc ↦
    (L.contDiff.comp_contMDiffAt hc).congr_of_eventuallyEq h⟩
  exact (L.symm.contDiff.comp_contMDiffAt (hc.congr_of_eventuallyEq h.symm)).congr_of_eventuallyEq
    (.of_forall fun x ↦ by simp)

namespace SmoothBundleForm

/-- Smooth `V`-valued zero-forms are smooth sections of `V`, by evaluation at the empty family of
tangent vectors. -/
def degreeZeroEquiv : SmoothBundleForm I F V 0 ≃ₗ[ℝ] ContMDiffSection I F ∞ V where
  toFun φ := ⟨fun x ↦ φ.val x 0, isSmoothBundleForm_constOfIsEmpty_iff.1 <| by
    convert mem_smoothBundleForms.mp φ.property with x
    ext v
    simp [Subsingleton.elim v 0]⟩
  invFun σ := ⟨fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (σ x),
    mem_smoothBundleForms.mpr (isSmoothBundleForm_constOfIsEmpty_iff.2 σ.contMDiff)⟩
  map_add' φ ψ := by
    ext x
    simp
  map_smul' c φ := by
    ext x
    simp
  left_inv φ := by
    apply Subtype.ext
    ext x v
    simp [Subsingleton.elim v 0]
  right_inv σ := by
    ext x
    simp

/-- The section of a zero-form evaluates it at the empty family of tangent vectors. -/
@[simp]
theorem degreeZeroEquiv_apply (φ : SmoothBundleForm I F V 0) (x : M) :
    degreeZeroEquiv φ x = φ.val x 0 :=
  (rfl)

/-- The zero-form of a smooth section takes its values. -/
@[simp]
theorem degreeZeroEquiv_symm_apply_apply (σ : ContMDiffSection I F ∞ V) (x : M)
    (v : Fin 0 → TangentSpace I x) : (degreeZeroEquiv.symm σ).val x v = σ x :=
  (rfl)

end SmoothBundleForm

end TauCeti
