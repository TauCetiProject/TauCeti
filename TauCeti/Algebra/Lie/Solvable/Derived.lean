/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Lie.Engel
import TauCeti.Algebra.Lie.Solvable.NilpotentAction
public import TauCeti.Algebra.Lie.Nilradical

/-!
# The derived algebra of a solvable Lie algebra

In characteristic zero, the derived algebra of a solvable Lie algebra acts nilpotently on
any finite-dimensional module. In particular the derived algebra of a finite-dimensional
solvable Lie algebra is nilpotent and lies in its nilradical. This is the structural input
for controlling images of derivations by adjoining a derivation as a new Lie algebra element.

This is the case of the top ideal in `LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable`.

By Engel's theorem, every nonzero finite-dimensional module therefore has a nonzero vector that the
derived algebra kills. This is the part of Lie's theorem that holds over a field that is not
algebraically closed.

## References

* N. Jacobson, *Lie Algebras*, Interscience (1962), Chapter II, Lie's theorem and its corollaries.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In characteristic zero, the derived algebra of a solvable Lie algebra acts nilpotently
on any finite-dimensional module, over the original field. -/
theorem isNilpotent_derivedSeries_of_isSolvable [IsSolvable L]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] : LieModule.IsNilpotent (derivedSeries K L 1) M := by
  rw [LieModule.isNilpotent_iff_forall' (R := K)]
  intro ⟨x, hx⟩
  -- The restricted action is the ambient action of the underlying element.
  have haction : toEnd K (derivedSeries K L 1) M ⟨x, hx⟩ = toEnd K L M x := rfl
  rw [haction]
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at hx
  exact LieIdeal.isNilpotent_toEnd_of_mem_lie_solvable (⊤ : LieIdeal K L) M hx

variable (K L) in
/-- **Lie's theorem over an arbitrary field of characteristic zero.** A nonzero finite-dimensional
module over a solvable Lie algebra has a nonzero vector that all brackets kill. -/
theorem exists_ne_zero_forall_lie_lie_eq_zero [IsSolvable L]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [Nontrivial M] : ∃ m : M, m ≠ 0 ∧ ∀ x y : L, ⁅⁅x, y⁆, m⁆ = 0 := by
  have := isNilpotent_derivedSeries_of_isSolvable (K := K) (L := L) M
  have := nontrivial_max_triv_of_isNilpotent K (derivedSeries K L 1) M
  obtain ⟨⟨m, hm⟩, hm0⟩ := exists_ne (0 : maxTrivSubmodule K (derivedSeries K L 1) M)
  exact ⟨m, fun h ↦ hm0 (Subtype.ext h), fun x y ↦ (mem_maxTrivSubmodule _ _ _ _).mp hm
    ⟨⁅x, y⁆, LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)⟩⟩

/-- The derived algebra of a finite-dimensional solvable Lie algebra in characteristic zero
is contained in its nilradical. -/
theorem derivedSeries_le_nilradical_of_isSolvable [IsSolvable L] [FiniteDimensional K L] :
    derivedSeries K L 1 ≤ LieAlgebra.nilradical K L := by
  have := isNilpotent_derivedSeries_of_isSolvable (K := K) (L := L) L
  exact LieIdeal.le_nilradical K L _
    ((LieIdeal.isNilpotent_iff_isNilpotent_ambient _).mpr this)

end TauCeti
