/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Woodbury
import TauCeti.Topology.Instances.Matrix

/-!
# Limits of compressed inverses of finite-rank perturbations

Let `A + U Θ V` be a perturbation of a square matrix `A`, where `U` has few columns and `V` few
rows. By `Matrix.mul_inv_add_mul_mul_mul`, the compressed inverse `V (A + U Θ V)⁻¹ U` is determined
by `M = V A⁻¹ U`. For `A = H - z` these are the compressed resolvents of `H + U Θ V` and `H`.
Consequently the limits of compressed inverses along a family of matrices, whose sizes may vary,
determine those of the perturbed matrices.

## Main results

* `TauCeti.tendsto_mul_inv_add_mul_mul_mul`: the limit of compressed inverses of perturbations, over
  a topological field.
-/

public section

open Filter Topology

namespace TauCeti

open Matrix

/-- **Limits of compressed inverses of finite-rank perturbations.** Let the matrices `A k` be
eventually invertible. If `V (A k)⁻¹ U` tends to `M` and `1 + M Θ` is invertible, then
`V (A k + U Θ V)⁻¹ U` tends to `(1 + M Θ)⁻¹ M`. -/
theorem tendsto_mul_inv_add_mul_mul_mul {K κ m : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [Fintype m] [DecidableEq m] {l : Filter κ}
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] {A : ∀ k, Matrix (ι k) (ι k) K}
    {U : ∀ k, Matrix (ι k) m K} {V : ∀ k, Matrix m (ι k) K} {Θ M : Matrix m m K}
    (hA : ∀ᶠ k in l, IsUnit (A k)) (hM : Tendsto (fun k ↦ V k * (A k)⁻¹ * U k) l (𝓝 M))
    (hdet : (1 + M * Θ).det ≠ 0) :
    Tendsto (fun k ↦ V k * (A k + U k * Θ * V k)⁻¹ * U k) l (𝓝 ((1 + M * Θ)⁻¹ * M)) := by
  have hT := (hM.mul_const Θ).const_add 1
  refine (((continuousAt_id.matrix_inv hdet).tendsto.comp hT).mul hM).congr'
    (((hT.eventually_matrix_det_ne_zero hdet).and hA).mono fun k ⟨hk, hAk⟩ ↦ ?_)
  exact (mul_inv_add_mul_mul_mul hAk ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk))).symm

end TauCeti
