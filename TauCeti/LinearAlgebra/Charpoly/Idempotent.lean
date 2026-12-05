/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The characteristic polynomial of an idempotent endomorphism

For an idempotent endomorphism `f` of a finite-dimensional vector space, every vector killed by
a power of `f` is killed by `f` itself, since `f ^ (n + 1) = f`. So the generalized
`0`-eigenspace of `f` is its kernel, and the dimension of the kernel is the multiplicity of `0`
as a root of the characteristic polynomial of `f`.

This is how the dimension of the image of an idempotent defined over a finite field can be read
off from a characteristic polynomial computed in characteristic zero: the characteristic
polynomial is compatible with reduction modulo `p`, while the dimension of a kernel is not.

## Main results

* `Module.End.maxGenEigenspace_zero_eq_ker_of_isIdempotentElem`: the generalized `0`-eigenspace
  of an idempotent endomorphism is its kernel.
* `Module.End.finrank_ker_eq_rootMultiplicity_zero_charpoly_of_isIdempotentElem`: the kernel of
  an idempotent endomorphism of a finite-dimensional vector space has dimension the multiplicity
  of `0` as a root of the characteristic polynomial.
-/

public section

open Module

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The generalized `0`-eigenspace of an idempotent endomorphism is its kernel. -/
theorem maxGenEigenspace_zero_eq_ker_of_isIdempotentElem {f : End R M}
    (hf : IsIdempotentElem f) : f.maxGenEigenspace 0 = LinearMap.ker f := by
  ext m
  simp only [mem_maxGenEigenspace, zero_smul, sub_zero, LinearMap.mem_ker]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hm ↦ ⟨1, by simpa using hm⟩⟩
  cases k with
  | zero => simp_all
  | succ k => rwa [hf.pow_succ_eq] at hk

/-- The kernel of an idempotent endomorphism of a finite-dimensional vector space has dimension
the multiplicity of `0` as a root of its characteristic polynomial. -/
theorem finrank_ker_eq_rootMultiplicity_zero_charpoly_of_isIdempotentElem {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f : End K V}
    (hf : IsIdempotentElem f) :
    finrank K (LinearMap.ker f) = f.charpoly.rootMultiplicity 0 := by
  rw [← maxGenEigenspace_zero_eq_ker_of_isIdempotentElem hf, LinearMap.finrank_maxGenEigenspace_eq]

end Module.End
