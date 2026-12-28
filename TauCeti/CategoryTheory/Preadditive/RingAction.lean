/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Equivariant morphisms between objects with a ring action

An action of a semiring `O` on an object `X` of a preadditive category is a ring homomorphism
`ρ : O →+* End X`. For two such actions `ρ` on `X` and `σ` on `Y`, a morphism `u : X ⟶ Y` is
`O`-equivariant when `ρ a ≫ u = u ≫ σ a` for every `a : O`. The equivariant morphisms form a
subgroup `ρ.equivariantHom σ` of `X ⟶ Y`, the group `Hom_O(X, Y)`. For example, for an abelian
scheme with an action of an order `O`, these are the `O`-linear homomorphisms.

## Main definitions

* `RingHom.equivariantHom`: the subgroup of the equivariant morphisms.
* `RingHom.equivariantHomModule`: over a commutative semiring `O`, the equivariant morphisms form
  an `O`-module, on which `a` acts by composition with `σ a`, or equivalently with `ρ a`.

## Main results

* `RingHom.id_mem_equivariantHom` and `RingHom.comp_mem_equivariantHom`: equivariant morphisms
  contain the identities and are closed under composition.
* `RingHom.asHom_mem_equivariantHom_self_iff`: the equivariant endomorphisms of `X` are the
  commutant of the image of `O` in `End X`.
* `CategoryTheory.Functor.map_mem_equivariantHom`: an additive functor preserves equivariance.
-/

public section

open CategoryTheory

namespace RingHom

variable {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}

section Semiring

variable {O : Type*} [Semiring O]

/-- **The equivariant morphisms.** For actions `ρ` of `O` on `X` and `σ` of `O` on `Y`, the
subgroup of the morphisms `u : X ⟶ Y` with `ρ a ≫ u = u ≫ σ a` for every `a : O`. -/
def equivariantHom (ρ : O →+* End X) (σ : O →+* End Y) : AddSubgroup (X ⟶ Y) where
  carrier := {u | ∀ a, (ρ a).asHom ≫ u = u ≫ (σ a).asHom}
  add_mem' hu hv a := by rw [Preadditive.comp_add, Preadditive.add_comp, hu a, hv a]
  zero_mem' a := by rw [Limits.comp_zero, Limits.zero_comp]
  neg_mem' hu a := by rw [Preadditive.comp_neg, Preadditive.neg_comp, hu a]

/-- A morphism is equivariant exactly when it commutes with the two actions. -/
@[simp]
theorem mem_equivariantHom_iff {ρ : O →+* End X} {σ : O →+* End Y} {u : X ⟶ Y} :
    u ∈ ρ.equivariantHom σ ↔ ∀ a, (ρ a).asHom ≫ u = u ≫ (σ a).asHom :=
  Iff.rfl

/-- The identity is equivariant. -/
theorem id_mem_equivariantHom (ρ : O →+* End X) : 𝟙 X ∈ ρ.equivariantHom ρ := by simp

/-- Equivariant morphisms compose. -/
theorem comp_mem_equivariantHom {ρ : O →+* End X} {σ : O →+* End Y} {τ : O →+* End Z}
    {u : X ⟶ Y} {v : Y ⟶ Z} (hu : u ∈ ρ.equivariantHom σ) (hv : v ∈ σ.equivariantHom τ) :
    u ≫ v ∈ ρ.equivariantHom τ := fun a ↦ by
  rw [← Category.assoc, hu a, Category.assoc, hv a, Category.assoc]

/-- The equivariant endomorphisms of `X` are the commutant of the image of `O` in `End X`. -/
theorem asHom_mem_equivariantHom_self_iff {ρ : O →+* End X} {e : End X} :
    e.asHom ∈ ρ.equivariantHom ρ ↔ e ∈ Subring.centralizer (Set.range ρ) := by
  simp only [Subring.mem_centralizer_iff, Set.forall_mem_range, End.ext_iff, End.mul_asHom,
    mem_equivariantHom_iff]
  exact forall_congr' fun _ ↦ eq_comm

end Semiring

section CommSemiring

variable {O : Type*} [CommSemiring O] (ρ : O →+* End X) (σ : O →+* End Y)

/-- When `O` is commutative, it acts by equivariant endomorphisms. -/
theorem asHom_apply_mem_equivariantHom (a : O) : (ρ a).asHom ∈ ρ.equivariantHom ρ := fun b ↦ by
  rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, mul_comm]

/-- **Equivariant morphisms over a commutative semiring form a module**, on which `a` acts by
`u ↦ u ≫ σ a`. This is not an instance, since for `O = ℤ` it is not definitionally the module
structure of the additive group of equivariant morphisms. -/
@[instance_reducible]
def equivariantHomModule : Module O (ρ.equivariantHom σ) :=
  letI : Module O (X ⟶ Y) := Module.compHom _ σ
  Submodule.module
    { __ := ρ.equivariantHom σ
      smul_mem' a _ hu := comp_mem_equivariantHom hu (asHom_apply_mem_equivariantHom σ a) }

/-- An element of `O` acts on an equivariant morphism through its action on the target. -/
@[simp]
theorem coe_equivariantHomModule_smul (a : O) (u : ρ.equivariantHom σ) :
    letI := ρ.equivariantHomModule σ
    ((a • u : ρ.equivariantHom σ) : X ⟶ Y) = u.val ≫ (σ a).asHom :=
  (rfl)

/-- An element of `O` acts on an equivariant morphism through its action on the source. -/
theorem coe_equivariantHomModule_smul' (a : O) (u : ρ.equivariantHom σ) :
    letI := ρ.equivariantHomModule σ
    ((a • u : ρ.equivariantHom σ) : X ⟶ Y) = (ρ a).asHom ≫ u.val :=
  (u.property a).symm

end CommSemiring

end RingHom

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {X Y : C} {O : Type*} [Semiring O]

/-- An additive functor takes equivariant morphisms to morphisms equivariant for the induced
actions. -/
theorem map_mem_equivariantHom (F : C ⥤ D) [F.Additive] {ρ : O →+* End X} {σ : O →+* End Y}
    {u : X ⟶ Y} (hu : u ∈ ρ.equivariantHom σ) :
    F.map u ∈ ((F.mapEndRingHom X).comp ρ).equivariantHom ((F.mapEndRingHom Y).comp σ) :=
  fun a ↦ by
    simp only [RingHom.comp_apply, Functor.mapEndRingHom_apply_asHom]
    rw [← F.map_comp, hu a, F.map_comp]

end CategoryTheory.Functor
