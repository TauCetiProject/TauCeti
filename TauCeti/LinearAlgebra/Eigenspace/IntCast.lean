/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.Eigenspace.Smul

/-!
# Eigenspaces at the integers

Let `f` be an endomorphism of a module `M` over a commutative ring `R`, where `M` is torsion-free
as an abelian group (`HasUniqueDiv M`). The eigenspaces of `f` at the images of the integers in
`R` are its eigenspaces as an endomorphism of the abelian group `M`, so they are independent
even when `R` has zero divisors or positive characteristic. When `M` is moreover Noetherian, only
finitely many of them are nonzero. Mathlib's `Module.End.eigenspaces_iSupIndep` needs instead
that `R` is a domain and `M` is `R`-torsion-free.

The results on decompositions do not assume that `M` is torsion-free. If the eigenspaces at the
integers decompose a nontrivial `M`, then `R` has characteristic zero: in characteristic `q > 0` the
eigenspaces at `j` and `j + q` coincide.

## Main results

* `Module.End.iSupIndep_eigenspace_intCast`: the eigenspaces at the integers are independent.
* `Module.End.iSupIndep_eigenspace_sub_intCast`: so are the eigenspaces at `μ - j` for integers `j`.
* `Module.End.finite_ne_bot_eigenspace_intCast`: on a Noetherian module, only finitely many of
  them are nonzero.
* `Module.End.subsingleton_of_isInternal_eigenspace_intCast_of_charP_pos` and
  `Module.End.charZero_of_isInternal_eigenspace_intCast`: a nontrivial module that is the internal
  direct sum of the eigenspaces at the integers forces characteristic zero.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **In positive characteristic a decomposition into eigenspaces at the integers is trivial.** In
characteristic `q > 0`, the eigenspaces of `f` at the integers `j` and `j + q` coincide for every
`j`. If the eigenspaces at the integers decompose `M`, then independence makes them all trivial, and
`M` is trivial. -/
theorem subsingleton_of_isInternal_eigenspace_intCast_of_charP_pos {f : Module.End R M}
    (hf : DirectSum.IsInternal fun j : ℤ ↦ f.eigenspace (j : R)) {q : ℕ} [CharP R q] (hq : 0 < q) :
    Subsingleton M := by
  -- The eigenspaces at the integers `j` and `j + q` coincide, so independence kills them all.
  have hbot (j : ℤ) : f.eigenspace (j : R) = ⊥ := by
    have hne : j ≠ j + q := by omega
    have hcoe : (((j + q : ℤ)) : R) = (j : R) := by
      push_cast
      rw [CharP.cast_eq_zero, add_zero]
    have hd := hf.submodule_iSupIndep.pairwiseDisjoint hne
    simp only [Function.onFun, hcoe] at hd
    exact disjoint_self.mp hd
  have htop := hf.submodule_iSup_eq_top
  simp only [hbot, iSup_bot] at htop
  exact (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top htop)

/-- **A decomposition into eigenspaces at the integers forces characteristic zero.** If a nontrivial
module over `R` is the internal direct sum of the eigenspaces of an endomorphism at the integers,
then `R` has characteristic zero. -/
theorem charZero_of_isInternal_eigenspace_intCast [Nontrivial M] {f : Module.End R M}
    (hf : DirectSum.IsInternal fun j : ℤ ↦ f.eigenspace (j : R)) : CharZero R := by
  obtain ⟨q, hq⟩ := CharP.exists R
  obtain rfl | hq0 := q.eq_zero_or_pos
  · exact CharP.charP_to_charZero R
  · exact absurd (subsingleton_of_isInternal_eigenspace_intCast_of_charP_pos hf hq0)
      (not_subsingleton M)

variable [HasUniqueDiv M]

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

/-- The eigenspaces at the integer translates `μ - j` of a scalar `μ`, for an endomorphism of a
module that is torsion-free as an abelian group, are independent. -/
theorem iSupIndep_eigenspace_sub_intCast (f : Module.End R M) (μ : R) :
    iSupIndep fun j : ℤ ↦ f.eigenspace (μ - j) := by
  simpa only [eigenspace_algebraMap_sub] using
    iSupIndep_eigenspace_intCast (algebraMap R (Module.End R M) μ - f)

/-- Only finitely many eigenspaces at the integers of an endomorphism of a Noetherian module that
is torsion-free as an abelian group are nonzero, since they are independent. -/
theorem finite_ne_bot_eigenspace_intCast [IsNoetherian R M] (f : Module.End R M) :
    {j : ℤ | f.eigenspace (j : R) ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep f.iSupIndep_eigenspace_intCast

end Module.End
