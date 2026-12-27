/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Representations that are indecomposable modules

A representation `ρ` of a monoid `G` over `k` is a module `ρ.asModule` over the group algebra
`k[G]`, and `TauCeti.IsIndecomposableModule k[G] ρ.asModule` says that `ρ` is nonzero and not a
direct sum of two nonzero subrepresentations.

## Main results

* `Representation.IsIrreducible.isIndecomposableModule_asModule`: an irreducible representation is
  indecomposable.
* `Representation.isIndecomposableModule_asModule_of_baseChange`: a representation on a flat module
  whose extension of scalars to a faithful algebra is indecomposable is itself indecomposable, for
  instance a lattice in an irreducible representation over the fraction field.
-/

public section

open scoped MonoidAlgebra
open TauCeti (IsIndecomposableModule isIndecomposableModule_of_forall_isIdempotentElem)

namespace Representation

/-- An irreducible representation over a field is an indecomposable module. -/
theorem IsIrreducible.isIndecomposableModule_asModule {K G V : Type*} [Field K]
    [Monoid G] [AddCommGroup V] [Module K V] {ρ : Representation K G V} (h : ρ.IsIrreducible) :
    IsIndecomposableModule K[G] ρ.asModule :=
  have := (irreducible_iff_isSimpleModule_asModule ρ).1 h
  TauCeti.IsSimpleModule.isIndecomposableModule

/-- **Indecomposability descends along scalar extension.** Let `ρ` be a representation over `O` on
a flat module and `A` a faithful commutative `O`-algebra. If `A ⊗_O ρ` is indecomposable, so is `ρ`.
This applies to a lattice in an irreducible representation over the fraction field. -/
theorem isIndecomposableModule_asModule_of_baseChange {O A G L : Type*} [CommRing O]
    [CommRing A] [Algebra O A] [FaithfulSMul O A] [Monoid G] [AddCommGroup L] [Module O L]
    [Module.Flat O L] {ρ : Representation O G L}
    (h : IsIndecomposableModule A[G] (ρ.baseChange A).asModule) :
    IsIndecomposableModule O[G] ρ.asModule := by
  have hL : Nontrivial ρ.asModule := by
    by_contra hL
    have : Subsingleton L := ρ.asModuleEquiv.symm.toEquiv.subsingleton_congr.2
      (not_nontrivial_iff_subsingleton.1 hL)
    exact not_nontrivial_iff_subsingleton.2 ((ρ.baseChange A).asModuleEquiv.toEquiv
      |>.subsingleton_congr.2 (inferInstanceAs (Subsingleton (TensorProduct O A L)))) h.nontrivial
  let E := IntertwiningMap.equivAlgEnd ρ
  let E' := IntertwiningMap.equivAlgEnd (ρ.baseChange A)
  have hinj {x y : IntertwiningMap ρ ρ} (hxy : x.baseChange A = y.baseChange A) : x = y :=
    IntertwiningMap.ext <| (LinearMap.baseChange_inj _ _ A).1 <| by
      simpa only [IntertwiningMap.toLinearMap_baseChange] using
        congrArg IntertwiningMap.toLinearMap hxy
  refine isIndecomposableModule_of_forall_isIdempotentElem fun f hf ↦ ?_
  -- The base change of an idempotent endomorphism of `ρ` is idempotent, hence `0` or `1`.
  have hg : IsIdempotentElem ((E.symm f).baseChange A) :=
    (IntertwiningMap.baseChange_comp _ _ A).symm.trans <|
      congrArg (IntertwiningMap.baseChange · A) (hf.map E.symm)
  rcases IsIndecomposableModule.eq_zero_or_eq_one_of_isIdempotentElem
    (M := (ρ.baseChange A).asModule) h (hg.map E') with h0 | h1
  · refine .inl ((map_eq_zero_iff E.symm E.symm.injective).1 (hinj ?_))
    exact ((map_eq_zero_iff E' E'.injective).1 h0).trans
      (IntertwiningMap.ext <| by
        rw [IntertwiningMap.toLinearMap_baseChange]
        exact LinearMap.baseChange_zero.symm)
  · refine .inr ((map_eq_one_iff E.symm E.symm.injective).1 (hinj ?_))
    exact ((map_eq_one_iff E' E'.injective).1 h1).trans
      (IntertwiningMap.ext <| by
        rw [IntertwiningMap.toLinearMap_baseChange]
        exact LinearMap.baseChange_id.symm)

end Representation
