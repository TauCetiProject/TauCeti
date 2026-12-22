/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalOperator

/-!
# Bundle tests of the bundle of forms as compactly supported forms

Let `M` be a manifold modelled on `ℝⁿ`. The bundle tests of the bundle of `k`-forms, its
compactly supported smooth sections with the test topology, are the compactly supported smooth
`k`-forms. This file identifies the bundle tests with the compactly supported smooth forms by a
linear equivalence, and shows that the Hodge Laplacian of sections, acting on bundle tests as a
local operator, is the Hodge Laplacian of compactly supported smooth forms.

## Main definitions

* `TauCeti.BundleTest.toCompactlySupportedForms`: the linear equivalence between test forms and
  compactly supported smooth forms.

## Main results

* `TauCeti.BundleTest.toCompactlySupportedForms_apply`,
  `TauCeti.BundleTest.toCompactlySupportedForms_symm_apply`: the form and the test take the same
  values.
* `TauCeti.BundleTest.toCompactlySupportedForms_localOperatorCLM_hodgeLaplacianSection`: the
  Hodge Laplacian of sections acts on test forms as the Hodge Laplacian of forms.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}

namespace BundleTest

variable (M k) in
/-- The bundle tests of the bundle of `k`-forms are the compactly supported smooth `k`-forms. -/
def toCompactlySupportedForms :
    BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) ≃ₗ[ℝ]
      compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M k where
  toFun β := ⟨SmoothBundleForm.ofContMDiffSection ((ofCompactlySupported _ _ _).symm β).val, by
    rw [mem_compactlySupportedForms, SmoothBundleForm.coe_ofContMDiffSection]
    exact β.isCompact_tsupport⟩
  invFun α := ofCompactlySupported _ _ _ ⟨SmoothBundleForm.toContMDiffSection α.val, by
    rw [ContMDiffSection.mem_compactlySupported, ContMDiffSection.tsupport_def]
    simp only [SmoothBundleForm.toContMDiffSection_apply]
    exact (mem_compactlySupportedForms _).1 α.property⟩
  map_add' β γ := Subtype.ext (SmoothBundleForm.ofContMDiffSection_add _ _)
  map_smul' a β := Subtype.ext (SmoothBundleForm.ofContMDiffSection_smul a _)
  left_inv β := by
    refine (ofCompactlySupported _ _ _).symm.injective ?_
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext (SmoothBundleForm.toContMDiffSection_ofContMDiffSection _)
  right_inv α := by
    refine Subtype.ext ?_
    simp only [LinearEquiv.symm_apply_apply]
    exact SmoothBundleForm.ofContMDiffSection_toContMDiffSection _

/-- The form of a test form is the form of its underlying smooth section. -/
theorem coe_toCompactlySupportedForms
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    (toCompactlySupportedForms M k β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) =
      SmoothBundleForm.ofContMDiffSection ((ofCompactlySupported _ _ _).symm β).val :=
  (rfl)

/-- The form of a test form takes the values of the test form. -/
@[simp]
theorem toCompactlySupportedForms_apply
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x))
    (x : M) :
    (toCompactlySupportedForms M k β).val.val x = β x := by
  rw [coe_toCompactlySupportedForms, SmoothBundleForm.coe_ofContMDiffSection]

/-- The test form of a compactly supported smooth form takes the values of the form. -/
@[simp]
theorem toCompactlySupportedForms_symm_apply
    (α : compactlySupportedForms 𝓘(ℝ, CoordinateSpace n) M k) (x : M) :
    (toCompactlySupportedForms M k).symm α x = α.val.val x := by
  conv_rhs => rw [← (toCompactlySupportedForms M k).apply_symm_apply α]
  exact (toCompactlySupportedForms_apply _ x).symm

variable [T2Space M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Hodge Laplacian acting on a test form is the Hodge Laplacian of the compactly supported
form. -/
theorem toCompactlySupportedForms_localOperatorCLM_hodgeLaplacianSection (hkl : k + l = m)
    (β : BundleTest 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)) :
    toCompactlySupportedForms M k
        (localOperatorCLM (hodgeLaplacianSection o hkl)
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
            (hodgeLaplacianSection_mem_differentialOperators_two o hkl)) β) =
      compactlySupportedForms.hodgeLaplacian o hkl (toCompactlySupportedForms M k β) := by
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  rw [toCompactlySupportedForms_apply, localOperatorCLM_apply, hodgeLaplacianSection_apply,
    compactlySupportedForms.coe_hodgeLaplacian, coe_toCompactlySupportedForms]

end BundleTest

end TauCeti
