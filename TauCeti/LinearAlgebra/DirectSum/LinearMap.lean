/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Finiteness.Defs

import TauCeti.Data.DFinsupp.Basic

/-!
# Linear maps into a direct sum

For modules `M` and `N i` over a semiring `R`, a finitely supported family of linear maps
`M → N i` gives a linear map `M → ⨁ i, N i`. If `M` is finitely generated, then every linear map
`M → ⨁ i, N i` is of this form. Mathlib has the case of a constant family `N`, with finitely
supported functions in place of the direct sum (`LinearMap.finsuppLinearMap`).

## Main definitions

* `LinearMap.directSumLinearMap`: the linear map from `⨁ i, Hom(M, N i)` to `Hom(M, ⨁ i, N i)`.

## Main results

* `LinearMap.directSumLinearMap_injective`: it is injective.
* `LinearMap.directSumLinearMap_bijective_of_moduleFinite`: it is bijective if `M` is finitely
  generated.
-/

public section

open DirectSum

namespace TauCeti

variable {R M ι : Type*} {N : ι → Type*} (S : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] [Semiring S] [∀ i, Module S (N i)]
  [∀ i, SMulCommClass R S (N i)]

/-- The linear map from `⨁ i, Hom(M, N i)` to `Hom(M, ⨁ i, N i)`: the component at `i` of the
image of `x` is the linear map `x i`. This is `LinearMap.finsuppLinearMap` for a family of modules
that is not constant. -/
def _root_.LinearMap.directSumLinearMap : (⨁ i, M →ₗ[R] N i) →ₗ[S] M →ₗ[R] ⨁ i, N i :=
  have (i : ι) : SMulCommClass S R (N i) := SMulCommClass.symm R S (N i)
  LinearMap.flip
    { toFun m := lmap fun i => LinearMap.applyₗ' S m
      map_add' _ _ := by ext; simp
      map_smul' c m := by ext x i; simp [DirectSum.smul_apply] }

@[simp]
theorem _root_.LinearMap.directSumLinearMap_apply_apply (x : ⨁ i, M →ₗ[R] N i) (m : M) (i : ι) :
    LinearMap.directSumLinearMap S x m i = x i m :=
  (rfl)

/-- A finitely supported family of linear maps `M → N i` is determined by the linear map
`M → ⨁ i, N i` that it gives. -/
theorem _root_.LinearMap.directSumLinearMap_injective :
    Function.Injective
      (LinearMap.directSumLinearMap S : (⨁ i, M →ₗ[R] N i) → M →ₗ[R] ⨁ i, N i) :=
  fun x y h => DFinsupp.ext fun i => LinearMap.ext fun m => by
    simpa using congrArg (fun f => f m i) h

/-- **Linear maps out of a finitely generated module commute with direct sums**: if `M` is
finitely generated, every linear map `M → ⨁ i, N i` comes from a unique finitely supported family
of linear maps `M → N i`. -/
theorem _root_.LinearMap.directSumLinearMap_bijective_of_moduleFinite [Module.Finite R M] :
    Function.Bijective
      (LinearMap.directSumLinearMap S : (⨁ i, M →ₗ[R] N i) → M →ₗ[R] ⨁ i, N i) := by
  obtain ⟨s, hs⟩ := Module.finite_def.mp ‹Module.Finite R M›
  refine ⟨LinearMap.directSumLinearMap_injective S, fun f => ⟨DFinsupp.ofSupportFinite
    (fun i => component R ι N i ∘ₗ f) ((s.finite_toSet.biUnion fun m _ =>
      DFinsupp.finite_support (f m)).subset fun i hi => by_contra fun h => hi
        (LinearMap.ext_on hs fun m hm => by_contra fun hm' => h (Set.mem_biUnion hm hm'))),
    by ext; simp [← apply_eq_component]⟩⟩

end TauCeti
