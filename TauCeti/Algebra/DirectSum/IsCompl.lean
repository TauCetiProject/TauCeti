/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Order.SupIndep

/-!
# Internal direct sums and complementary submodules

A family `A` of submodules indexed by `Fin 2` is an internal direct sum exactly when `A 0` and
`A 1` are complementary (`TauCeti.DirectSum.isInternal_fin_two_iff_isCompl`). This specializes
Mathlib's `DirectSum.isInternal_submodule_iff_isCompl` to the index type `Fin 2`, so that results
stated for internal direct sums, such as `DirectSum.IsInternal.baseChange`, apply to a
complementary pair `P, Q` through the family `![P, Q]` (`IsCompl.isInternal_pair`) and give back
a complementary pair (`DirectSum.IsInternal.isCompl_fin_two`).

More generally, `DirectSum.IsInternal.map_of_isCompl_succAbove` extends a finite internal direct
sum along an injective linear map by adjoining a complement of its range at any position.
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

/-- A family of `n + 1` submodules is an internal direct sum if the term at `j` complements
the range of an injective linear map and the other terms are the images of an internal
direct sum under that map. -/
theorem DirectSum.IsInternal.map_of_isCompl_succAbove {R M N : Type*} [Ring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {n : ℕ}
    {A : Fin n → Submodule R M} {B : Fin (n + 1) → Submodule R N}
    (h : DirectSum.IsInternal A) {f : M →ₗ[R] N} (hf : Function.Injective f)
    (j : Fin (n + 1)) (hB : ∀ i : Fin n, B (j.succAbove i) = (A i).map f)
    (hc : IsCompl (LinearMap.range f) (B j)) : DirectSum.IsInternal B := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  have he : B ∘ j.succAbove = fun i ↦ (A i).map f := funext hB
  have hs : (⨆ i, (A i).map f) = LinearMap.range f := by
    rw [← Submodule.map_iSup, h.submodule_iSup_eq_top, Submodule.map_top]
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · apply iSupIndep.of_succAbove (j := j)
    · rw [he]
      exact LinearMap.iSupIndep_map f hf h.submodule_iSupIndep
    · rw [he, hs]
      exact hc.symm.disjoint
  · apply eq_top_iff.mpr
    rw [← hc.sup_eq_top, ← hs]
    exact sup_le (iSup_le fun i ↦ (hB i).symm.trans_le (le_iSup B _)) (le_iSup B j)
