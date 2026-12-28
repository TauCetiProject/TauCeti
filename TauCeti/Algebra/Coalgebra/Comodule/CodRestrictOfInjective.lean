/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Basic

/-!
# Factoring a comodule morphism through an injective morphism

Let `C` be a coalgebra over a commutative semiring `R`. A morphism of right `C`-comodules
`f : M → N` whose values lie in the range of an injective morphism `i : P → N` factors uniquely
through `i`. If `i ⊗ id : P ⊗ C → N ⊗ C` is injective too, then the factorization `M → P` is again
a morphism of comodules, since the compatibility with the coactions can be checked in `N ⊗ C`. This
is the comodule version of `LinearMap.codRestrictOfInjective`. The injectivity of `i ⊗ id` is
automatic if `C` is flat, and also if `i` has a linear retraction.

## Main declarations

* `TauCeti.Comodule.Hom.injective_of_injective_rTensor`: a morphism of comodules `i` is injective if
  `i ⊗ id` is.
* `TauCeti.Comodule.Hom.map_coact_of_comp_eq`: a linear map `g` is compatible with the coactions if
  `i ∘ g` is a morphism of comodules.
* `TauCeti.Comodule.Hom.codRestrictOfInjectiveRTensor`: the factorization of `f` through `i`, if
  `i ⊗ id` is injective.
* `TauCeti.Comodule.Hom.codRestrictOfInjective`: the same over a flat coalgebra, if `i` is
  injective.
* `TauCeti.Comodule.Hom.codRestrictOfInjectiveRTensor_comp` and
  `TauCeti.Comodule.Hom.codRestrictOfInjective_comp`: composing the factorization with `i`
  recovers `f`. Both have an applied form.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule.Hom

variable {R C M N P : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]
  [AddCommMonoid N] [Module R N] [Comodule R C N]
  [AddCommMonoid P] [Module R P] [Comodule R C P]

/-- A morphism of comodules `i : P → N` is injective if `i ⊗ C` is injective: the coaction of `P` is
injective by the counit law. -/
theorem injective_of_injective_rTensor (i : Hom R C P N)
    (hiC : Function.Injective (i.toLinearMap.rTensor C)) : Function.Injective i := fun p q h ↦ by
  refine coact_injective (R := R) (C := C) (hiC ?_)
  rw [LinearMap.rTensor_def, i.map_coact_apply, i.map_coact_apply, h]

/-- Let `i : P → N` be a morphism of comodules such that `i ⊗ C` is injective. A linear map
`g : M → P` is compatible with the coactions if `i ∘ g` is a morphism of comodules. -/
theorem map_coact_of_comp_eq (f : Hom R C M N) (i : Hom R C P N)
    (hiC : Function.Injective (i.toLinearMap.rTensor C)) {g : M →ₗ[R] P}
    (hg : i.toLinearMap ∘ₗ g = f.toLinearMap) :
    TensorProduct.map g LinearMap.id ∘ₗ coact (R := R) (C := C) (M := M) =
      coact (R := R) (C := C) (M := P) ∘ₗ g := by
  refine LinearMap.ext fun m ↦ hiC ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.rTensor_def,
    ← LinearMap.rTensor_comp_apply, hg, LinearMap.rTensor_def, LinearMap.rTensor_def,
    f.map_coact_apply, i.map_coact_apply]
  exact congrArg _ (LinearMap.congr_fun hg m).symm

/-- The factorization of a comodule morphism `f : M → N` through a comodule morphism `i : P → N`
whose range contains the values of `f`, as a morphism of comodules `M → P`. The map `i ⊗ C` has to
be injective, and then `i` is injective too. For flat `C` see `codRestrictOfInjective`. -/
noncomputable def codRestrictOfInjectiveRTensor (f : Hom R C M N) (i : Hom R C P N)
    (hiC : Function.Injective (i.toLinearMap.rTensor C))
    (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) : Hom R C M P where
  toLinearMap := LinearMap.codRestrictOfInjective f.toLinearMap i.toLinearMap
    (i.injective_of_injective_rTensor hiC) hf
  map_coact := map_coact_of_comp_eq f i hiC (LinearMap.codRestrictOfInjective_comp ..)

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjectiveRTensor_comp_apply (f : Hom R C M N) (i : Hom R C P N)
    (hiC : Function.Injective (i.toLinearMap.rTensor C))
    (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) (m : M) :
    i (f.codRestrictOfInjectiveRTensor i hiC hf m) = f m :=
  LinearMap.codRestrictOfInjective_comp_apply ..

/-- Composing `i` with the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjectiveRTensor_comp (f : Hom R C M N) (i : Hom R C P N)
    (hiC : Function.Injective (i.toLinearMap.rTensor C))
    (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) :
    i.comp (f.codRestrictOfInjectiveRTensor i hiC hf) = f :=
  ext fun m ↦ codRestrictOfInjectiveRTensor_comp_apply f i hiC hf m

variable [Module.Flat R C]

/-- The factorization of a comodule morphism `f : M → N` through an injective comodule morphism
`i : P → N` whose range contains the values of `f`, as a morphism of comodules `M → P`, over a flat
coalgebra `C`. -/
noncomputable def codRestrictOfInjective (f : Hom R C M N) (i : Hom R C P N)
    (hi : Function.Injective i) (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) :
    Hom R C M P :=
  f.codRestrictOfInjectiveRTensor i
    (Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap hi) hf

/-- Applying `i` to the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply (f : Hom R C M N) (i : Hom R C P N)
    (hi : Function.Injective i) (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) (m : M) :
    i (f.codRestrictOfInjective i hi hf m) = f m :=
  codRestrictOfInjectiveRTensor_comp_apply ..

/-- Composing `i` with the factorization of `f` through `i` recovers `f`. -/
@[simp]
theorem codRestrictOfInjective_comp (f : Hom R C M N) (i : Hom R C P N)
    (hi : Function.Injective i) (hf : ∀ m, f m ∈ LinearMap.range i.toLinearMap) :
    i.comp (f.codRestrictOfInjective i hi hf) = f :=
  codRestrictOfInjectiveRTensor_comp ..

end TauCeti.Comodule.Hom
