/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.LinearAlgebra.Matrix.Arnoldi

/-!
# Euclidean norm in Arnoldi coordinates

On the Krylov space `K_k(A, r)`, the coordinate map `v ↦ Q_kᴴ v` preserves the Euclidean norm
(`Matrix.energyNorm_one_conjTranspose_arnoldiBasis_mulVec`). This holds even when the Arnoldi
columns are dependent, since `Q_k Q_kᴴ` acts as the identity on that space.
-/

public section

open scoped Matrix

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Taking Arnoldi coordinates preserves the Euclidean norm on the Krylov space
regardless of its dimension. -/
theorem energyNorm_one_conjTranspose_arnoldiBasis_mulVec {A : Matrix ι ι 𝕜} {r v : ι → 𝕜}
    {k : ℕ} (hv : v ∈ krylov A r k) :
    energyNorm 1 ((arnoldiBasis A r k)ᴴ *ᵥ v) = energyNorm 1 v := by
  rw [← energyNorm_mul_mul_conjTranspose, Matrix.mul_one, energyNorm_def, ← mulVec_mulVec,
    arnoldiBasis_mulVec_conjTranspose_mulVec hv, energyNorm_def, one_mulVec]

end Matrix
