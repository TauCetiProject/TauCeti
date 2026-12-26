/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Vector fields with prescribed values and diffeomorphisms

The tangent bundle of a manifold `M` is globally generated at `x` by `C^r` vector fields when every
tangent vector at `x` is the value of a global `C^r` vector field, that is when the evaluation
`ContMDiffSection.evalLinearMap` at `x` is onto. For smooth real manifolds this always holds; for
holomorphic vector fields on a complex manifold it is a strong condition, satisfied by homogeneous
spaces such as projective space. This file proves that the condition is invariant under
diffeomorphisms, in particular under biholomorphisms
(`Diffeomorph.evalLinearMap_tangentSpace_surjective`): vector fields on the target pull back to the
source.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 E H M E' H' M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- **Global generation of the tangent bundle is a diffeomorphism invariant.** Let `Φ` be a `C^m`
diffeomorphism and `r + 1 ≤ m`. If the global `C^r` vector fields on the target take every value at
`Φ x`, then the global `C^r` vector fields on the source take every value at `x`. -/
theorem Diffeomorph.evalLinearMap_tangentSpace_surjective {m r : ℕ∞ω} (Φ : M ≃ₘ^m⟮I, I'⟯ M')
    (hrm : r + 1 ≤ m) {x : M}
    (h : Function.Surjective
      (ContMDiffSection.evalLinearMap I' E' r (TangentSpace I' : M' → Type _) (Φ x))) :
    Function.Surjective
      (ContMDiffSection.evalLinearMap I E r (TangentSpace I : M → Type _) x) := by
  have hm : m ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hrm)).ne'
  intro v
  obtain ⟨X, hX⟩ := h (mfderiv I I' Φ x v)
  rw [ContMDiffSection.evalLinearMap_apply] at hX
  refine ⟨⟨VectorField.mpullback I I' Φ X, X.contMDiff.mpullback_vectorField Φ.contMDiff
    (fun _ ↦ Φ.isInvertible_mfderiv hm) hrm⟩, (Φ.isInvertible_mfderiv hm (x := x)).injective ?_⟩
  rw [ContMDiffSection.evalLinearMap_apply]
  exact (Φ.mfderiv_apply_mpullback hm X x).trans hX
