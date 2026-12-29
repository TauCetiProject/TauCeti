/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Finiteness.Defs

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
def _root_.LinearMap.directSumLinearMap : (⨁ i, M →ₗ[R] N i) →ₗ[S] M →ₗ[R] ⨁ i, N i where
  toFun x :=
    { toFun m := DFinsupp.mapRange (fun _ f => f m) (fun _ => LinearMap.zero_apply m) x
      map_add' _ _ := DFinsupp.ext fun i => map_add (x i) _ _
      map_smul' _ _ := DFinsupp.ext fun i => map_smul (x i) _ _ }
  map_add' _ _ := LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => DFinsupp.ext fun _ => rfl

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
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp ‹Module.Finite R M›
  refine ⟨LinearMap.directSumLinearMap_injective S, fun f =>
    ⟨DirectSum.mk _ (s.biUnion fun m => DFinsupp.support (f m)) fun i => component R ι N i ∘ₗ f,
      LinearMap.ext_on hs fun m hm => DFinsupp.ext fun i => ?_⟩⟩
  rw [LinearMap.directSumLinearMap_apply_apply]
  by_cases hi : i ∈ s.biUnion fun m => DFinsupp.support (f m)
  · rw [DirectSum.mk_apply_of_mem hi, LinearMap.comp_apply, ← apply_eq_component]
  · rw [DirectSum.mk_apply_of_notMem hi, LinearMap.zero_apply]
    by_contra h
    exact hi (Finset.mem_biUnion.mpr ⟨m, hm, DFinsupp.mem_support_iff.mpr (Ne.symm h)⟩)

end TauCeti
