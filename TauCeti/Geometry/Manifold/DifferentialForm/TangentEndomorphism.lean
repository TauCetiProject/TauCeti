/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Section.Hom

/-!
# Precomposing differential forms with an endomorphism field of the tangent bundle

Let `A` be a field of endomorphisms `A x : T_x M → T_x M` of the tangent bundle of a manifold `M`
and `φ` a form on `M`. Precomposing each value of `φ` with `A` at the same point gives the form

`(A^* φ)(x)(v₁, …, v_k) = φ(x)(A x v₁, …, A x v_k)`,

which keeps the base point fixed. For an almost complex structure `J` and its inverse `-J`, this
is how `J` acts on forms when a twisted differential `d^c_J g = -(1 / 2) dg ∘ J` is moved off `g`
by an integration by parts. This file proves that `A^* φ` is `C^n` when `A` and `φ` are
(`TauCeti.IsSmoothForm.compContinuousLinearMap`), the case of differential forms of the pullback
of alternating sections along bundle maps, `ContMDiffSection.compContinuousLinearMap`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} [IsManifold I 1 M]

/-- **Precomposing a form with an endomorphism field.** If `A` is a `C^n` field of endomorphisms
of the tangent bundle and `φ` a `C^n` form, then the form `x ↦ φ(x)(A x ·, …, A x ·)` is `C^n`. -/
theorem IsSmoothForm.compContinuousLinearMap {n : WithTop ℕ∞}
    {A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) :
    IsSmoothForm I n (fun y ↦ (φ y).compContinuousLinearMap (A y)) := by
  have h := (ContMDiffSection.compContinuousLinearMap ⟨φ, hφ.contMDiff⟩ ⟨A, hA⟩).contMDiff
  simp only [ContMDiffSection.compContinuousLinearMap_apply, ContMDiffSection.coeFn_mk] at h
  exact (isSmoothForm_def _ _).2 h

end TauCeti
