/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Eigenspaces at the integers

Let `f` be an endomorphism of a module `M` over a commutative ring `R`, where `M` is torsion-free
as an abelian group (`HasUniqueDiv M`). The eigenspaces of `f` at the images of the integers in
`R` are its eigenspaces as an endomorphism of the abelian group `M`, so they are independent
even when `R` has zero divisors or positive characteristic. When `M` is moreover Noetherian, only
finitely many of them are nonzero. Mathlib's `Module.End.eigenspaces_iSupIndep` needs instead
that `R` is a domain and `M` is `R`-torsion-free.

## Main results

* `Module.End.iSupIndep_eigenspace_intCast`: the eigenspaces at the integers are independent.
* `Module.End.finite_ne_bot_eigenspace_intCast`: on a Noetherian module, only finitely many of
  them are nonzero.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [HasUniqueDiv M]

/-- The eigenspaces at the integers of an endomorphism of a module that is torsion-free as an
abelian group are independent: they are its eigenspaces as an endomorphism of the abelian group. -/
theorem iSupIndep_eigenspace_intCast (f : Module.End R M) :
    iSupIndep fun j : ℤ ↦ f.eigenspace (j : R) := by
  have hE (j : ℤ) : (f.eigenspace (j : R)).restrictScalars ℤ =
      eigenspace (f.restrictScalars ℤ) j := by
    ext v
    simp [Int.cast_smul_eq_zsmul]
  intro j
  simpa [← Submodule.disjoint_restrictScalars_iff ℤ, hE] using
    eigenspaces_iSupIndep (f.restrictScalars ℤ) j

/-- Only finitely many eigenspaces at the integers of an endomorphism of a Noetherian module that
is torsion-free as an abelian group are nonzero, since they are independent. -/
theorem finite_ne_bot_eigenspace_intCast [IsNoetherian R M] (f : Module.End R M) :
    {j : ℤ | f.eigenspace (j : R) ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep f.iSupIndep_eigenspace_intCast

end Module.End
