/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenspaces of zero and nilpotent endomorphisms

The zero endomorphism of a torsion-free module over a domain has no eigenvectors at a nonzero
scalar: `0 = μ • m` forces `m = 0` when `μ ≠ 0`. At `μ = 0` its eigenspace is its kernel, the
whole module (`Module.End.eigenspace_zero`).

## Main results

* `Module.End.zero_eigenspace_eq_bot`: the `μ`-eigenspace of `0` is trivial for `μ ≠ 0`.
* `Module.End.eq_zero_of_isNilpotent_of_apply_eq_smul`: over a semiring with multiplicative
  cancellation away from zero, a nilpotent endomorphism of a torsion-free module can act on a
  nonzero vector only by the scalar zero.
-/

public section

namespace Module.End

/-- The zero endomorphism of a torsion-free module over a domain has trivial eigenspace at every
nonzero scalar. -/
@[simp]
theorem zero_eigenspace_eq_bot {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [IsTorsionFree R M] {μ : R} (hμ : μ ≠ 0) : (0 : End R M).eigenspace μ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun m hm ↦ ?_
  rw [mem_eigenspace_iff, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hm
  exact hm.resolve_left hμ

/-- On a torsion-free module over a semiring with multiplicative cancellation away from zero,
if a nilpotent endomorphism acts on a nonzero vector by a scalar, that scalar is zero. -/
theorem eq_zero_of_isNilpotent_of_apply_eq_smul {R M : Type*} [Semiring R] [IsCancelMulZero R]
    [AddCommMonoid M] [Module R M] [IsTorsionFree R M] {f : End R M} {v : M} {c : R}
    (hf : IsNilpotent f) (hv : v ≠ 0) (h : f v = c • v) : c = 0 := by
  by_contra hc
  have hne (n : ℕ) : (f ^ n) v ≠ 0 := by
    induction n with
    | zero => simpa using hv
    | succ n ih => simpa [pow_succ, mul_apply_eq_comp, h] using smul_ne_zero hc ih
  obtain ⟨n, hn⟩ := hf
  exact hne n (by rw [hn, LinearMap.zero_apply])

end Module.End
