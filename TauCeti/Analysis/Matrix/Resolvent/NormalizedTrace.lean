/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import TauCeti.Analysis.Matrix.Trace.Normalized

import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Normalized matrix resolvent traces

The normalized resolvent trace is continuous along continuous matrix families wherever
the shifted matrices are invertible. This includes Hermitian families at nonreal parameters.
Over an `RCLike` field, it is the bundled normalized trace applied to the resolvent.
For a complex Hermitian matrix in positive dimension, it has positive imaginary part
at every parameter in the upper half-plane.
-/

public section

namespace Matrix

/-- The trace of `(A - z • 1)⁻¹` divided by the dimension of `A`. It is zero if
`A - z • 1` is singular or if the dimension vanishes in the coefficient field. -/
noncomputable def normalizedResolventTrace {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    (A : Matrix n n 𝕜) (z : 𝕜) : 𝕜 :=
  (Fintype.card n : 𝕜)⁻¹ * (A - z • 1)⁻¹.trace

theorem normalizedResolventTrace_def {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    (A : Matrix n n 𝕜) (z : 𝕜) :
    A.normalizedResolventTrace z = (Fintype.card n : 𝕜)⁻¹ * (A - z • 1)⁻¹.trace := (rfl)

/-- The normalized resolvent trace is the bundled normalized trace of the shifted inverse. -/
theorem normalizedResolventTrace_eq_normalizedTraceCLM {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix n n 𝕜) (z : 𝕜) :
    A.normalizedResolventTrace z = normalizedTraceCLM (A - z • 1)⁻¹ := by
  rw [normalizedResolventTrace_def, normalizedTraceCLM_apply]

/-- The normalized resolvent trace of a Hermitian matrix in positive dimension has positive
imaginary part at every spectral parameter in the upper half-plane. -/
theorem IsHermitian.im_normalizedResolventTrace_pos {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) : 0 < (H.normalizedResolventTrace z).im := by
  have hcard : (Fintype.card n : ℂ)⁻¹ = Complex.ofReal (Fintype.card n : ℝ)⁻¹ := by simp
  rw [normalizedResolventTrace_def, hcard, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  refine mul_pos (by positivity) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  exact Finset.sum_pos (fun i _ ↦ hH.im_inv_sub_smul_one_apply_self_pos hz i) Finset.univ_nonempty

/-- For a matrix indexed by a sum, the normalizing dimension is the sum of the two
index cardinalities. -/
theorem normalizedResolventTrace_sum {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field 𝕜] (A : Matrix (m ⊕ n) (m ⊕ n) 𝕜) (z : 𝕜) :
    A.normalizedResolventTrace z =
      (Fintype.card m + Fintype.card n : 𝕜)⁻¹ * (A - z • 1)⁻¹.trace := by
  rw [normalizedResolventTrace_def, Fintype.card_sum, Nat.cast_add]

/-- Reindexing rows and columns by the same equivalence does not change the trace of the
shifted inverse `(A - z • 1)⁻¹`, including at singular shifts. -/
theorem trace_inv_submatrix_equiv_self_sub_smul_one {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (A : Matrix n n R) (e : m ≃ n) (z : R) :
    (A.submatrix e e - z • 1)⁻¹.trace = (A - z • 1)⁻¹.trace := by
  have hshift : (A - z • 1).submatrix e e = A.submatrix e e - z • 1 := by
    simp only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply, submatrix_one_equiv]
  rw [← hshift, inv_submatrix_equiv]
  simpa only [reindex_apply, Equiv.symm_symm] using trace_reindex_self e.symm (A - z • 1)⁻¹

/-- Reindexing rows and columns by the same equivalence does not change the normalized
resolvent trace. -/
@[simp]
theorem normalizedResolventTrace_submatrix_equiv_self {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field 𝕜] (A : Matrix n n 𝕜) (e : m ≃ n) (z : 𝕜) :
    (A.submatrix e e).normalizedResolventTrace z = A.normalizedResolventTrace z := by
  rw [normalizedResolventTrace_def, normalizedResolventTrace_def,
    trace_inv_submatrix_equiv_self_sub_smul_one, Fintype.card_congr e]

end Matrix

/-- At a fixed parameter, the normalized resolvent trace of a continuous matrix family
is continuous if every shifted matrix is invertible. -/
theorem Continuous.matrix_normalizedResolventTrace {X n 𝕜 : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] {A : X → Matrix n n 𝕜}
    (hc : Continuous A) {z : 𝕜} (hdet : ∀ x, (A x - z • 1).det ≠ 0) :
    Continuous (fun x ↦ (A x).normalizedResolventTrace z) := by
  simp only [Matrix.normalizedResolventTrace_def]
  exact continuous_const.mul ((hc.sub continuous_const).matrix_inv hdet).matrix_trace

/-- The normalized resolvent trace of a continuous Hermitian matrix family is continuous at a
fixed nonreal spectral parameter. -/
theorem Continuous.matrix_normalizedResolventTrace_of_isHermitian {X n 𝕜 : Type*}
    [TopologicalSpace X]
    [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : X → Matrix n n 𝕜}
    (hc : Continuous A) (hA : ∀ x, (A x).IsHermitian) {z : 𝕜} (hz : RCLike.im z ≠ 0) :
    Continuous (fun x ↦ (A x).normalizedResolventTrace z) := by
  exact hc.matrix_normalizedResolventTrace fun x ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      ((hA x).isUnit_sub_smul_one_of_im_ne_zero hz))
