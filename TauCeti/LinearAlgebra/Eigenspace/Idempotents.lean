/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Idempotents

/-!
# Eigenspaces of combinations of complete orthogonal idempotents

Let `P` be a finite complete orthogonal family of idempotent endomorphisms of a vector space:
`P i * P j = 0` for `i ≠ j` and `∑ i, P i = 1`. The endomorphism `f = ∑ i, c i • P i` acts on
the range of each `P i` as the scalar `c i`, and its eigenspace at `μ` is the range of the
idempotent `∑ i with c i = μ, P i` (`CompleteOrthogonalIdempotents.eigenspace_sum_smul`). The
family need not be self-adjoint in any sense, and the same scalar may occur several times. This is
how the multiplicities of the eigenvalues of `f` are read off from the ranks of the `P i`.

## Main results

* `CompleteOrthogonalIdempotents.eigenspace_sum_smul`: the eigenspace of `∑ i, c i • P i` at `μ`
  is the range of `∑ i with c i = μ, P i`.
-/

public section

namespace CompleteOrthogonalIdempotents

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  {P : ι → Module.End K V}

/-- **Eigenspaces of an idempotent decomposition.** For a complete orthogonal family of
idempotent endomorphisms `P`, the eigenspace of `∑ i, c i • P i` at `μ` is the range of the
idempotent `∑ i with c i = μ, P i`. -/
theorem eigenspace_sum_smul [DecidableEq K] (hP : CompleteOrthogonalIdempotents P) (c : ι → K)
    (μ : K) :
    Module.End.eigenspace (∑ i, c i • P i) μ = LinearMap.range (∑ i with c i = μ, P i) := by
  classical
  apply le_antisymm
  · intro v hv
    refine ⟨v, ?_⟩
    rw [Module.End.mem_eigenspace_iff] at hv
    -- Applying `P j` to `f v = μ • v` gives `c j • P j v = μ • P j v`.
    have hP0 (j : ι) (hj : c j ≠ μ) : P j v = 0 := by
      have h := congrArg (P j) hv
      rw [← mul_apply_eq_comp, Finset.mul_sum, map_smul] at h
      simp only [mul_smul_comm, hP.mul_eq, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, LinearMap.smul_apply] at h
      rw [← sub_eq_zero, ← sub_smul] at h
      exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hj)
    rw [LinearMap.sum_apply, Finset.sum_filter]
    calc ∑ j, (if c j = μ then P j v else 0) = ∑ j, P j v :=
          Finset.sum_congr rfl fun j _ ↦ by
            split_ifs with hj
            · rfl
            · exact (hP0 j hj).symm
      _ = v := by rw [← LinearMap.sum_apply, hP.complete, one_apply_eq_self]
  · -- `f` acts on the range of `∑ i with c i = μ, P i` as `μ`.
    have h : (∑ i, c i • P i) * ∑ i with c i = μ, P i = μ • ∑ i with c i = μ, P i := by
      simp only [Finset.sum_mul, smul_mul_assoc, Finset.mul_sum, hP.mul_eq, smul_ite, smul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
    rintro _ ⟨w, rfl⟩
    rw [Module.End.mem_eigenspace_iff, ← mul_apply_eq_comp, h, LinearMap.smul_apply]

end CompleteOrthogonalIdempotents
