/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Internal direct sums of two submodules

A family `A` of submodules indexed by `Fin 2` is an internal direct sum exactly when `A 0` and
`A 1` are complementary (`TauCeti.DirectSum.isInternal_fin_two_iff_isCompl`). This specializes
Mathlib's `DirectSum.isInternal_submodule_iff_isCompl` to the index type `Fin 2`, so that results
stated for internal direct sums, such as `DirectSum.IsInternal.baseChange`, apply to a
complementary pair `P, Q` through the family `![P, Q]` (`IsCompl.isInternal_pair`) and give back
a complementary pair (`DirectSum.IsInternal.isCompl_fin_two`).
-/

public section

namespace TauCeti

/-- A family `A` of two submodules, indexed by `Fin 2`, is an internal direct sum exactly when
`A 0` and `A 1` are complementary. -/
theorem DirectSum.isInternal_fin_two_iff_isCompl {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {A : Fin 2 → Submodule R M} :
    _root_.DirectSum.IsInternal A ↔ IsCompl (A 0) (A 1) :=
  _root_.DirectSum.isInternal_submodule_iff_isCompl A (by decide)
    (Set.ext fun i ↦ by fin_cases i <;> simp)

end TauCeti

/-- A complementary pair of submodules `P, Q` is the internal direct sum `![P, Q]`. -/
theorem IsCompl.isInternal_pair {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (h : IsCompl P Q) : DirectSum.IsInternal ![P, Q] :=
  TauCeti.DirectSum.isInternal_fin_two_iff_isCompl.mpr h

/-- If a family `A` of two submodules, indexed by `Fin 2`, is an internal direct sum, then `A 0`
and `A 1` are complementary. -/
theorem DirectSum.IsInternal.isCompl_fin_two {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A : Fin 2 → Submodule R M} (h : DirectSum.IsInternal A) : IsCompl (A 0) (A 1) :=
  TauCeti.DirectSum.isInternal_fin_two_iff_isCompl.mp h
