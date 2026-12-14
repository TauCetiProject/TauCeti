/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Evaluating functions on monoid algebras along a section

For a function `f : G → R` and a section `lift : C → G`, `TauCeti.evalMonoidAlgebra lift f` is the
`O`-linear map `MonoidAlgebra O C →ₗ[O] R` sending `MonoidAlgebra.single c r` to `r • f (lift c)`.

## Main declarations

* `TauCeti.evalMonoidAlgebra`: the evaluation map.
* `TauCeti.evalMonoidAlgebra_single`, `TauCeti.map_evalMonoidAlgebra`,
  `TauCeti.evalMonoidAlgebra_eq_of_comp_eq`, and `TauCeti.evalMonoidAlgebra_const_one_mem_range`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/Congruences/Selmer/StickelbergerSystems.lean`:
`New.Selmer.groupRingEval` and `New.Selmer.map_groupRingEval`.
-/

public section

namespace TauCeti

variable {O C G R R' : Type*} [Semiring O] [AddCommMonoid R] [Module O R]
  [AddCommMonoid R'] [Module O R']

/-- The `O`-linear map evaluating `f : G → R` on `MonoidAlgebra O C` along a section
`lift : C → G`, sending `MonoidAlgebra.single c r` to `r • f (lift c)`. -/
noncomputable def evalMonoidAlgebra (lift : C → G) (f : G → R) :
    MonoidAlgebra O C →ₗ[O] R where
  toFun a := Finsupp.linearCombination O (fun c ↦ f (lift c)) a.coeff
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluating `f` at a single basis element `MonoidAlgebra.single c r` gives `r • f (lift c)`. -/
@[simp]
theorem evalMonoidAlgebra_single (lift : C → G) (f : G → R) (c : C) (r : O) :
    evalMonoidAlgebra lift f (MonoidAlgebra.single c r) = r • f (lift c) := by
  simp [evalMonoidAlgebra]

/-- An `O`-linear map commutes with `evalMonoidAlgebra`. -/
theorem map_evalMonoidAlgebra (lift : C → G) (L : R →ₗ[O] R') (f : G → R)
    (a : MonoidAlgebra O C) :
    L (evalMonoidAlgebra lift f a) = evalMonoidAlgebra lift (fun g ↦ L (f g)) a :=
  Finsupp.apply_linearCombination O L _ a.coeff

/-- If `f` takes the same values on two sections `lift₁, lift₂ : C → G`, then `evalMonoidAlgebra`
does not depend on the choice of section. -/
theorem evalMonoidAlgebra_eq_of_comp_eq {lift₁ lift₂ : C → G} {f : G → R}
    (h : ∀ c : C, f (lift₁ c) = f (lift₂ c)) (a : MonoidAlgebra O C) :
    evalMonoidAlgebra lift₁ f a = evalMonoidAlgebra lift₂ f a := by
  simp only [evalMonoidAlgebra, LinearMap.coe_mk, AddHom.coe_mk, funext h]

/-- Evaluating the constant `1` function on any element of `MonoidAlgebra O C` lands in the image
of `algebraMap O K`. -/
theorem evalMonoidAlgebra_const_one_mem_range {O' K : Type*} [CommSemiring O'] [Semiring K]
    [Algebra O' K] (lift : C → G) (a : MonoidAlgebra O' C) :
    evalMonoidAlgebra lift (fun _ ↦ (1 : K)) a ∈ Set.range (algebraMap O' K) := by
  refine ⟨evalMonoidAlgebra lift (fun _ ↦ (1 : O')) a, ?_⟩
  simpa using map_evalMonoidAlgebra lift (Algebra.linearMap O' K) (fun _ ↦ (1 : O')) a

end TauCeti
