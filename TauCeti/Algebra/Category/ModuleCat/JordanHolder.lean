/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Artinian
public import TauCeti.Algebra.Category.ModuleCat.Noetherian
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import TauCeti.RingTheory.CompositionSeries.Multiplicity
import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Category.ModuleCat.Subobject

/-!
# Jordan–Hölder multiplicities of modules as objects of `ModuleCat`

For a Noetherian and Artinian module `M`, the multiplicity
`CategoryTheory.jordanHolderMultiplicity M S` of an object `S` in the object `M` of the abelian
category `ModuleCat R` is the multiplicity `TauCeti.jordanHolderMultiplicity R M S` of the module
`S` in the module `M` (`ModuleCat.jordanHolderMultiplicity_eq`).

## Main results

* `ModuleCat.jordanHolderMultiplicity_eq`: the multiplicity of `S` in `M` computed in the abelian
  category `ModuleCat R` is the multiplicity of `S` in `M` computed for modules.

## Implementation notes

`ModuleCat.subobjectModule M` identifies the subobjects of `M` with its submodules, so it carries a
composition series of submodules to a composition series of subobjects, and the factor of the
latter at an index, a cokernel, is the subquotient of the former there
(`ModuleCat.cokernelIsoQuotientOfInjective`).
-/

public section

open CategoryTheory

universe v u

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- **The multiplicity of a module as an object of `ModuleCat R` is its multiplicity as a module.**
For a Noetherian and Artinian module `M`, the number of factors isomorphic to `S` of a composition
series of subobjects of `M` is the number of factors linearly equivalent to `S` of a composition
series of submodules of `M`. -/
theorem jordanHolderMultiplicity_eq (M S : ModuleCat.{v} R) [IsNoetherian R M] [IsArtinian R M] :
    CategoryTheory.jordanHolderMultiplicity M S = TauCeti.jordanHolderMultiplicity R M S := by
  obtain ⟨t, hb, ht⟩ := exists_compositionSeries_of_isNoetherian_isArtinian R M
  -- Transport `t` to the subobjects along the order isomorphism with the submodules.
  let s : CompositionSeries (Subobject M) :=
    t.map ⟨M.subobjectModule.symm, fun h ↦ (apply_covBy_apply_iff M.subobjectModule.symm).2 h⟩
  -- By definition of `RelSeries.map`, `s` has the length of `t`, so an index of one is one of the
  -- other.
  have hs (j) : LinearMap.range (s j).arrow.hom = t j := by
    rw [← subobjectModule_apply]
    -- `j` is an index of `s` and of `t`.
    exact (congrArg M.subobjectModule (RelSeries.map_apply t _ j)).trans
      (M.subobjectModule.apply_symm_apply (t j))
  rw [← Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity s (by simp [s, hb])
    (by simp [s, ht]), ← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity t hb ht,
    Subobject.compositionMultiplicity_def, TauCeti.compositionMultiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  let e := cokernelIsoQuotientOfInjective (Subobject.ofLE (s i.castSucc) (s i.succ) (s.step i).le)
    (s i.succ).arrow ((ModuleCat.mono_iff_injective _).1 inferInstance) (hs i.succ)
    (by rw [Subobject.ofLE_arrow, hs])
  refine Subobject.isCompositionFactorAt_iff.trans
    (.trans ?_ (TauCeti.isCompositionFactorAt_iff (s := t) (i := i)).symm)
  -- Again `i` is an index of `s` and of `t`.
  exact ⟨fun ⟨f⟩ ↦ ⟨(e.symm ≪≫ f).toLinearEquiv⟩, fun ⟨f⟩ ↦ ⟨e ≪≫ f.toModuleIso⟩⟩

end ModuleCat
