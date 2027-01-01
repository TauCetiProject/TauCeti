/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Powers of an element as representatives of the right cosets

Let `H` be a subgroup of a group `W`, and let `w ∈ W` and `m : ℕ` be such that every right coset
`H x` contains exactly one of the elements `1, w, …, w ^ (m - 1)`. Then `w ^ m ∈ H`. For example,
`W` is the Galois group of an unramified extension of local fields, `H` is the subgroup fixing an
intermediate extension of degree `m`, and `w` is a Frobenius element.

## Main results

* `Subgroup.pow_mem_of_forall_existsUnique_mul_inv_pow_mem`: `w ^ m ∈ H`.
-/

public section

namespace Subgroup

variable {W : Type*} [Group W] {H : Subgroup W} {w : W} {m : ℕ}

/-- If every right coset of `H` contains exactly one of the elements `w ^ i` with `i < m`, then
`w ^ m ∈ H`. -/
theorem pow_mem_of_forall_existsUnique_mul_inv_pow_mem
    (hw : ∀ x : W, ∃! i : Fin m, x * (w ^ (i : ℕ))⁻¹ ∈ H) : w ^ m ∈ H := by
  obtain ⟨i, hi, -⟩ := hw (w ^ m)
  have hm : 0 < m := i.pos
  -- The coset of `1` contains `w ^ 0` and, if `0 < i`, also `w ^ (m - i)`, which is excluded.
  have hwi : w ^ m * (w ^ (i : ℕ))⁻¹ = w ^ (m - i) := by
    rw [← pow_sub _ i.is_lt.le]
  rw [hwi] at hi
  by_cases h0 : (i : ℕ) = 0
  · simpa [h0] using hi
  · have h := (hw 1).unique (y₁ := ⟨0, hm⟩) (y₂ := ⟨m - i, by omega⟩) (by simp)
      (by simpa using inv_mem hi)
    simp only [Fin.ext_iff] at h
    omega

end Subgroup
