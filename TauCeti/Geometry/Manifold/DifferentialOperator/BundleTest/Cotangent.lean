/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution

/-!
# Compactly supported one-forms as bundle tests of the cotangent bundle

Let `M` be a smooth manifold. A smooth real one-form `φ` is the same as the smooth section
`x ↦ φ_x` of the cotangent bundle (`TauCeti.SmoothForm.degreeOneEquiv`), and the two have the same
closed support (`TauCeti.SmoothForm.tsupport_degreeOneEquiv`). So a compactly supported smooth
one-form is the same as a compactly supported smooth section of the cotangent bundle, that is, a
bundle test of the cotangent bundle (`TauCeti.BundleTest`). This file records this identification
as a linear equivalence (`TauCeti.compactlySupportedForms.cotangentTestEquiv`), through which the
compactly supported one-forms inherit the LF topology of bundle tests.

Unlike `TauCeti.BundleTest.toCompactlySupportedForms`, which identifies the bundle tests of the
bundle of `k`-forms with compactly supported `k`-forms over a manifold modelled on `ℝⁿ`, this
identification uses the cotangent bundle `x ↦ T_x M →L[ℝ] ℝ` and works over any model.

## Main definitions

* `TauCeti.compactlySupportedForms.cotangentTestEquiv`: compactly supported smooth one-forms as the
  bundle tests of the cotangent bundle.

## Main results

* `TauCeti.SmoothForm.tsupport_degreeOneEquiv`: a smooth one-form and its section of the cotangent
  bundle have the same closed support.
* `TauCeti.compactlySupportedForms.cotangentTestEquiv_apply`,
  `TauCeti.compactlySupportedForms.degreeOneEquiv_cotangentTestEquiv_symm_apply`: the form and the
  bundle test take the same values.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The section of the cotangent bundle of a smooth one-form vanishes exactly where the form
does, so the two have the same closed support. -/
theorem SmoothForm.tsupport_degreeOneEquiv [IsManifold I ∞ M] (φ : SmoothForm I M ℝ 1) :
    (SmoothForm.degreeOneEquiv φ).tsupport =
      _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) φ.val := by
  rw [ContMDiffSection.tsupport_def]
  exact congrArg closure (Set.ext fun _ ↦ SmoothForm.degreeOneEquiv_apply_eq_zero_iff.not)

variable [IsManifold I ∞ M]

namespace compactlySupportedForms

variable (I M) in
/-- **Compactly supported one-forms are the bundle tests of the cotangent bundle.** A compactly
supported smooth real one-form `φ` is the same as the compactly supported smooth section
`x ↦ φ_x` of the cotangent bundle, through `TauCeti.SmoothForm.degreeOneEquiv`. -/
def cotangentTestEquiv :
    compactlySupportedForms I M 1 ≃ₗ[ℝ]
      BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) where
  toFun φ := BundleTest.ofCompactlySupported I _ _
    ⟨SmoothForm.degreeOneEquiv φ.val, by
      rw [ContMDiffSection.mem_compactlySupported, SmoothForm.tsupport_degreeOneEquiv]
      exact (mem_compactlySupportedForms I).1 φ.property⟩
  invFun s := ⟨SmoothForm.degreeOneEquiv.symm ((BundleTest.ofCompactlySupported I _ _).symm s).val,
    by
      rw [mem_compactlySupportedForms, ← SmoothForm.tsupport_degreeOneEquiv,
        LinearEquiv.apply_symm_apply, ← ContMDiffSection.mem_compactlySupported]
      exact ((BundleTest.ofCompactlySupported I _ _).symm s).property⟩
  map_add' φ ψ := BundleTest.ext fun x ↦ by simp
  map_smul' c φ := BundleTest.ext fun x ↦ by simp
  left_inv φ := Subtype.ext <| by simp
  right_inv s := BundleTest.ext fun x ↦ by simp

/-- The bundle test of a compactly supported one-form `φ` is its section `x ↦ φ_x` of the
cotangent bundle. -/
@[simp]
theorem cotangentTestEquiv_apply (φ : compactlySupportedForms I M 1) (x : M) :
    cotangentTestEquiv I M φ x = SmoothForm.degreeOneEquiv φ.val x :=
  (rfl)

/-- The one-form of a bundle test `s` of the cotangent bundle has section `s`. -/
@[simp]
theorem degreeOneEquiv_cotangentTestEquiv_symm_apply
    (s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) (x : M) :
    SmoothForm.degreeOneEquiv ((cotangentTestEquiv I M).symm s).val x = s x := by
  conv_rhs => rw [← (cotangentTestEquiv I M).apply_symm_apply s, cotangentTestEquiv_apply]

/-- The one-form of a bundle test `s` of the cotangent bundle evaluates a tangent vector `v` as the
covector `s x` does. -/
theorem cotangentTestEquiv_symm_apply_apply
    (s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) (x : M)
    (v : TangentSpace I x) :
    ((cotangentTestEquiv I M).symm s).val.val x (fun _ ↦ v) = s x v := by
  rw [← degreeOneEquiv_cotangentTestEquiv_symm_apply, SmoothForm.degreeOneEquiv_apply_apply]

end compactlySupportedForms

end TauCeti
