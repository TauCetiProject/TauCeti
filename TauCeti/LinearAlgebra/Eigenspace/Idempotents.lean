/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Idempotents
import TauCeti.LinearAlgebra.Charpoly.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RingTheory.Idempotents.Module

/-!
# Eigenspaces of combinations of complete orthogonal idempotents

Let `P` be a finite complete orthogonal family of idempotent endomorphisms of a module:
`P i * P j = 0` for `i ≠ j` and `∑ i, P i = 1`. The endomorphism `f = ∑ i, c i • P i` acts on
the range of each `P i` as the scalar `c i`, and its eigenspace at `μ` is the range of the
idempotent `∑ i with c i = μ, P i` (`CompleteOrthogonalIdempotents.eigenspace_sum_smul`). The
family need not be self-adjoint in any sense, and the same scalar may occur several times. This is
how the multiplicities of the eigenvalues of `f` are read off from the ranks of the `P i`. If
several such combinations `f j = ∑ i, c i j • P i` separate the members of the family, then the
range of each `P i` is a common eigenspace of the `f j`, for a torsion-free module over a domain
(`CompleteOrthogonalIdempotents.range_eq_iInf_eigenspace_sum_smul`). On a finite free module over
a commutative ring whose summands `range (P i)` are free, the ranges of the `P i` decompose the
module, so the characteristic polynomial of `f` is `∏ i, (X - c i) ^ rank (P i)`
(`CompleteOrthogonalIdempotents.charpoly_sum_smul`).

## Main results

* `CompleteOrthogonalIdempotents.eigenspace_sum_smul`: the eigenspace of `∑ i, c i • P i` at `μ`
  is the range of `∑ i with c i = μ, P i`.
* `CompleteOrthogonalIdempotents.range_eq_iInf_eigenspace_sum_smul`: for coefficient rows
  `c i` that are pairwise distinct, the range of `P i` is the common eigenspace of the
  `∑ l, c l j • P l` for the eigenvalues `c i j`.
* `CompleteOrthogonalIdempotents.charpoly_sum_smul`: the characteristic polynomial of
  `∑ i, c i • P i` is `∏ i, (X - c i) ^ rank (P i)`.
* `CompleteOrthogonalIdempotents.hasEigenvalue_sum_smul_iff`: the eigenvalues of
  `∑ i, c i • P i` are the coefficients of the nonzero members of the family;
  `CompleteOrthogonalIdempotents.hasEigenvalue_sum_smul_iff_of_ne_zero` is the case of a family of
  nonzero idempotents, whose eigenvalues are all the coefficients.
-/

public section

namespace CompleteOrthogonalIdempotents

section Field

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

/-- **Eigenvalues of an idempotent decomposition.** For a complete orthogonal family of
idempotent endomorphisms `P`, the scalar `μ` is an eigenvalue of `∑ i, c i • P i` if and only if it
is the coefficient of a nonzero member of the family. -/
theorem hasEigenvalue_sum_smul_iff (hP : CompleteOrthogonalIdempotents P) (c : ι → K) (μ : K) :
    Module.End.HasEigenvalue (∑ i, c i • P i) μ ↔ ∃ i, c i = μ ∧ P i ≠ 0 := by
  classical
  rw [Module.End.hasEigenvalue_iff, hP.eigenspace_sum_smul, Ne, LinearMap.range_eq_bot]
  constructor
  · intro h
    by_contra! hne
    exact h (Finset.sum_eq_zero fun i hi ↦ hne i (Finset.mem_filter.1 hi).2)
  · rintro ⟨j, hj, hPj⟩ h
    -- Multiplying `∑ i with c i = μ, P i = 0` by `P j` gives `P j = 0`.
    have hj' := hP.mul_sum_of_mem (i := j) (s := {i | c i = μ}) (by simp [hj])
    rw [h, mul_zero] at hj'
    exact hPj hj'.symm

/-- For a complete orthogonal family of nonzero idempotent endomorphisms `P`, the eigenvalues of
`∑ i, c i • P i` are exactly its coefficients. -/
theorem hasEigenvalue_sum_smul_iff_of_ne_zero (hP : CompleteOrthogonalIdempotents P)
    (hP₀ : ∀ i, P i ≠ 0) (c : ι → K) (μ : K) :
    Module.End.HasEigenvalue (∑ i, c i • P i) μ ↔ μ ∈ Set.range c := by
  simp [hP.hasEigenvalue_sum_smul_iff, hP₀]

end Field

section CommRing

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]
  {P : ι → Module.End R V}

/-- **Joint eigenspaces of an idempotent decomposition.** Let `P` be a complete orthogonal family
of idempotent endomorphisms of a torsion-free module over a domain, and `f j = ∑ l, c l j • P l`. If
the coefficient rows `c i` are pairwise distinct, then the range of `P i` is the space of the common
eigenvectors of the `f j` for the eigenvalues `c i j`. -/
theorem range_eq_iInf_eigenspace_sum_smul [IsDomain R] [Module.IsTorsionFree R V] {κ : Type*}
    (hP : CompleteOrthogonalIdempotents P) {c : ι → κ → R} (hc : Function.Injective c) (i : ι) :
    LinearMap.range (P i) = ⨅ j, Module.End.eigenspace (∑ l, c l j • P l) (c i j) := by
  classical
  -- The ranges of the `P l` span the module and consist of common eigenvectors.
  refine (TauCeti.iInf_eigenspace_eq_of_iSup_eq_top (fun j ↦ ∑ l, c l j • P l)
    (W := fun l ↦ LinearMap.range (P l)) (fun l ↦ ?_) ?_ hc i).symm
  · rintro _ ⟨w, rfl⟩
    refine Submodule.mem_iInf _ |>.2 fun j ↦ ?_
    have hmul : (∑ m, c m j • P m) * P l = c l j • P l := by
      simp [Finset.sum_mul, hP.mul_eq]
    rw [Module.End.mem_eigenspace_iff, ← mul_apply_eq_comp, hmul, LinearMap.smul_apply]
  · simpa only [Module.End.smul_top_eq_range] using
      TauCeti.iSup_smul_top_eq_top_of_sum_eq_one (S := R) (M := V) hP.complete

open Polynomial in
/-- **The characteristic polynomial of an idempotent decomposition.** For a complete orthogonal
family of idempotent endomorphisms `P` of a finite free module whose summands `range (P i)` are
free, the characteristic polynomial of `∑ i, c i • P i` is `∏ i, (X - c i) ^ rank (P i)`. The
scalars `c i` need not be distinct. Over a field every module is free. -/
theorem charpoly_sum_smul [Module.Free R V] [Module.Finite R V]
    [∀ i, Module.Free R (LinearMap.range (P i))] (hP : CompleteOrthogonalIdempotents P)
    (c : ι → R) :
    (∑ i, c i • P i).charpoly =
      ∏ i, (X - C (c i)) ^ Module.finrank R (LinearMap.range (P i)) := by
  classical
  -- The ranges of the `P i` decompose the space, and `f = ∑ j, c j • P j` acts on that of `P i`
  -- as `c i`.
  set f : Module.End R V := ∑ j, c j • P j
  have hint : DirectSum.IsInternal fun i ↦ LinearMap.range (P i) := by
    simpa only [Module.End.smul_top_eq_range] using
      TauCeti.isInternal_smul_top (S := R) (M := V) hP
  have hmul (i : ι) : f * P i = c i • P i := by
    simp [f, Finset.sum_mul, hP.mul_eq]
  have hf (i : ι) : Set.MapsTo f (LinearMap.range (P i)) (LinearMap.range (P i)) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨c i • w, by rw [← mul_apply_eq_comp, hmul, LinearMap.smul_apply, map_smul]⟩
  rw [LinearMap.charpoly_eq_prod_charpoly_restrict hint hf]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hres : f.restrict (hf i) = c i • 1 := by
    ext ⟨_, w, rfl⟩
    -- Unfold the restriction and the scalar endomorphism to compare with `f (P i w)`.
    refine (LinearMap.coe_restrict_apply _ _).trans ?_
    simpa only [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul]
      using LinearMap.congr_fun (hmul i) w
  rw [hres, LinearMap.charpoly_smul_one]

end CommRing

end CompleteOrthogonalIdempotents
