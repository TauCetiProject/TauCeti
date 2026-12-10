/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# Smooth two-forms as fields of bilinear forms

A smooth two-form `φ` on a manifold is a smooth section of the bundle of alternating maps on the
tangent spaces. Covariant derivatives and divergences of tensors, such as
`CovariantDerivative.derivBilinearTensor`, are set up instead for fields of bilinear forms
`B y : T_y M →L T_y M →L ℝ`. This file shows that the field `B(u, w) = φ(u, w)` is a
differentiable section of the bundle of bilinear forms
(`TauCeti.SmoothForm.mdifferentiableAt_bilinearField_of_eq`), so that the theory of bilinear tensors
applies to two-forms such as an exterior derivative `dθ`.

## Main results

* `TauCeti.SmoothForm.mdifferentiableAt_bilinearField_of_eq`: a field of bilinear forms given by a
  smooth two-form is differentiable.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **A field of bilinear forms given by a smooth two-form is differentiable.** If
`B(u, w) = φ(u, w)` for a smooth two-form `φ`, then `B` is differentiable as a section of the
bundle of bilinear forms on the tangent spaces. -/
theorem mdifferentiableAt_bilinearField_of_eq (φ : SmoothForm I M ℝ 2)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ y u w, B y u w = φ.val y ![u, w]) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) x := by
  refine (TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂ (n := 1)
    fun U W hU hW ↦ ?_).mdifferentiableAt one_ne_zero
  have hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z [⋀^Fin 2]→L[ℝ] Bundle.Trivial M ℝ z) y (φ.val y)) x :=
    (φ.contMDiff x).of_le (by simp)
  have h := hφ.continuousAlternatingMap_bundle_apply (b := id) (v := ![U, W])
    fun i ↦ by fin_cases i <;> assumption
  have hvec (y : M) : (fun i ↦ ![U, W] i y) = ![U y, W y] := by
    funext i
    fin_cases i <;> rfl
  simpa [hB, hvec] using (contMDiffAt_totalSpace_iff.1 h).2

end TauCeti.SmoothForm
