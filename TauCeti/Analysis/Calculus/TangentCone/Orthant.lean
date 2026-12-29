/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Orthants of a Euclidean space

For a set `S` of indices, the orthant `{z | ∀ i ∈ S, 0 ≤ z i}` of `EuclideanSpace ℝ ι` is closed and
convex and has unique derivatives. The quadrant (`S` everything) and the half-space (`S` one index)
are orthants; they are the ranges of the models of manifolds with corners and with boundary.

## Main results

* `TauCeti.isClosed_orthant`, `TauCeti.convex_orthant`, `TauCeti.uniqueDiffOn_orthant`.
-/

public section

open Function Set

namespace TauCeti

variable {ι : Type*} (S : Set ι)

/-- The orthant of `S` is closed. -/
theorem isClosed_orthant : IsClosed {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} := by
  simp only [ofPred_forall]
  exact isClosed_biInter fun i _ ↦
    isClosed_le continuous_const (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous

/-- The orthant of `S` is convex. -/
theorem convex_orthant : Convex ℝ {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} := by
  simp only [ofPred_forall]
  exact convex_iInter₂ fun i _ ↦
    convex_halfSpace_ge (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).isLinear 0

/-- The orthant of `S` has unique derivatives: it is the preimage of `[0, ∞)^S` under the
projection to the coordinates in `S`, which is surjective. -/
theorem uniqueDiffOn_orthant [Finite ι] :
    UniqueDiffOn ℝ {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} := by
  have := Fintype.ofFinite ι
  let q : EuclideanSpace ℝ ι →L[ℝ] S → ℝ := .pi fun i ↦ EuclideanSpace.proj i.val
  have hQq : {z : EuclideanSpace ℝ ι | ∀ i ∈ S, 0 ≤ z i} = q ⁻¹' Ici (0 : S → ℝ) := by
    ext z
    simp [q, Pi.le_def]
  rw [hQq]
  exact uniqueDiffOn_preimage_Ici_of_surjective (fun u : S → ℝ ↦
    ⟨WithLp.toLp 2 (extend Subtype.val u 0),
      funext fun i ↦ Subtype.val_injective.extend_apply u 0 i⟩) 0

end TauCeti
