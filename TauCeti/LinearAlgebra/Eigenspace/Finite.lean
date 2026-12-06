/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Order.Filter.Cofinite

/-!
# Eigenspaces along an injective family eventually vanish

An endomorphism `f` of a finite torsion-free module over a domain has only finitely many
eigenvalues (Mathlib's `Module.End.finite_hasEigenvalue`). Hence for any injective family of
scalars `μ : ι → R`, the eigenspace of `f` at `μ i` is zero for all but finitely many `i`. For
`ι = ℕ` this says that the eigenspaces at, say, the scalars `-n` vanish for all large `n`, which is
the base case of downward inductions on weights.

## Main results

* `Module.End.eventually_cofinite_eigenspace_eq_bot`: along an injective family of scalars, the
  eigenspaces of `f` are cofinitely zero.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsDomain R]
  [IsTorsionFree R M] [Module.Finite R M]

/-- Along an injective family of scalars `μ`, the eigenspaces of an endomorphism of a finite
torsion-free module over a domain vanish for all but finitely many indices, since there are only
finitely many eigenvalues. -/
theorem eventually_cofinite_eigenspace_eq_bot (f : End R M) {ι : Type*} {μ : ι → R}
    (hμ : Function.Injective μ) : ∀ᶠ i in Filter.cofinite, f.eigenspace (μ i) = ⊥ :=
  (f.finite_hasEigenvalue.preimage hμ.injOn).eventually_cofinite_notMem.mono fun _ hi ↦
    not_not.mp fun hne ↦ hi (hasEigenvalue_iff.mpr hne)

end Module.End
