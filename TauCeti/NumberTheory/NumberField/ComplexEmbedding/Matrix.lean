/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Gram matrices at complex conjugate embeddings

For a matrix `Y` over a field `K`, a rational matrix `G` and a complex embedding `σ` of `K`, the
Gram matrix `σ(Y)ᴴ G σ(Y)` at the complex conjugate embedding `conj ∘ σ` is the complex conjugate
of the one at `σ` (`Matrix.conjTranspose_map_conjugate_mul_mul_map`).
-/

public section

open scoped ComplexConjugate
open NumberField.ComplexEmbedding

namespace Matrix

variable {K C n : Type*} [Field K] [Fintype C]

/-- The congruences `σ(Y)ᴴ G σ(Y)` of a rational matrix `G` by the images of a matrix `Y` under a
complex embedding `σ` and under its complex conjugate are complex conjugate. -/
theorem conjTranspose_map_conjugate_mul_mul_map (G : Matrix C C ℚ) (Y : Matrix C n K)
    (σ : K →+* ℂ) :
    (Y.map (conjugate σ))ᴴ * G.map (algebraMap ℚ ℂ) * Y.map (conjugate σ) =
      ((Y.map σ)ᴴ * G.map (algebraMap ℚ ℂ) * Y.map σ).map conj := by
  have hY : Y.map (conjugate σ) = (Y.map σ).map conj := by
    ext
    exact conjugate_coe_eq σ _
  have hG : (G.map (algebraMap ℚ ℂ)).map conj = G.map (algebraMap ℚ ℂ) := by
    ext
    simp
  simpa only [hY, hG] using conjTranspose_map_mul_mul (f := starRingEnd ℂ) (fun _ ↦ rfl)
    (G.map (algebraMap ℚ ℂ)) (Y.map σ) (Y.map σ)

end Matrix
