/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Extending endomorphisms along base change as an algebra homomorphism

Let `E` and `B` be commutative semirings with `[Algebra E B]`, `N` an `E`-semimodule, `M` a
`B`-semimodule with `[Module E M] [IsScalarTower E B M]`, and `α : N →ₗ[E] M` an `E`-linear map
exhibiting `M` as the base change of `N` along `E → B` (`IsBaseChange B α`). Packaging Mathlib's
`IsBaseChange.endHom` via `AlgHom.ofLinearMap` yields an `E`-algebra homomorphism
`IsBaseChange.endAlgHom : Module.End E N →ₐ[E] Module.End B M`, uniquely characterized by its
intertwining with `α`; when `α` is injective, `endAlgHom` is injective.

## Main definitions

* `IsBaseChange.endAlgHom`: the `E`-algebra homomorphism `Module.End E N →ₐ[E] Module.End B M`
  extending `E`-linear endomorphisms along a base change `IsBaseChange B α`.

## Main results

* `IsBaseChange.endAlgHom_apply_apply`: intertwining of `h.endAlgHom T` with `α`.
* `IsBaseChange.eq_endAlgHom_iff`: a `B`-linear endomorphism of `M` equals `h.endAlgHom T` iff it
  intertwines `T` with `α`.
* `IsBaseChange.endAlgHom_injective`: `h.endAlgHom` is injective when `α` is injective.
-/

public section

open Module

section IsBaseChange

variable {E B N M : Type*} [CommSemiring E] [CommSemiring B] [Algebra E B]
  [AddCommMonoid N] [Module E N] [AddCommMonoid M] [Module E M] [Module B M] [IsScalarTower E B M]

/-- Extending `E`-linear endomorphisms along a base change `h : IsBaseChange B α` as an
`E`-algebra homomorphism `Module.End E N →ₐ[E] Module.End B M`. -/
noncomputable def IsBaseChange.endAlgHom {α : N →ₗ[E] M} (h : IsBaseChange B α) :
    Module.End E N →ₐ[E] Module.End B M :=
  AlgHom.ofLinearMap h.endHom h.endHom_one fun _ _ ↦
    h.algHom_ext _ _ fun _ ↦ by simp only [mul_apply_eq_comp, h.endHom_comp_apply]

/-- The underlying `E`-linear map of `h.endAlgHom` is Mathlib's `IsBaseChange.endHom`. -/
@[simp]
theorem IsBaseChange.toLinearMap_endAlgHom {α : N →ₗ[E] M} (h : IsBaseChange B α) :
    h.endAlgHom.toLinearMap = h.endHom := by rfl

/-- `h.endAlgHom` has the same underlying function as Mathlib's `IsBaseChange.endHom`. -/
theorem IsBaseChange.endAlgHom_apply {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (T : Module.End E N) :
    h.endAlgHom T = h.endHom T := by rfl

/-- `h.endAlgHom T` intertwines `T` with `α`. -/
@[simp]
theorem IsBaseChange.endAlgHom_apply_apply {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (T : Module.End E N) (x : N) :
    h.endAlgHom T (α x) = α (T x) :=
  h.endHom_comp_apply T x

/-- A `B`-linear endomorphism of `M` equals `h.endAlgHom T` iff it intertwines `T` with `α`. -/
theorem IsBaseChange.eq_endAlgHom_iff {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (T : Module.End E N) (β : Module.End B M) :
    β = h.endAlgHom T ↔ ∀ x : N, β (α x) = α (T x) :=
  ⟨fun hβ x ↦ by simp [hβ], fun hβ ↦
    h.algHom_ext _ _ fun x ↦ by simpa [IsBaseChange.endAlgHom_apply_apply] using hβ x⟩

/-- If `α` is injective, then `h.endAlgHom` is injective. -/
theorem IsBaseChange.endAlgHom_injective {α : N →ₗ[E] M} (h : IsBaseChange B α)
    (hα : Function.Injective α) :
    Function.Injective h.endAlgHom := fun _ _ hT ↦
  LinearMap.ext fun x ↦ hα <| by simpa using LinearMap.congr_fun hT (α x)

end IsBaseChange
