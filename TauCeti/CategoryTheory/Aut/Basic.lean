/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Automorphisms in a category

This file contains general bookkeeping lemmas for automorphisms of objects in a category.

## Main results

* `CategoryTheory.Aut.ext_asIso_hom`: automorphisms with the same underlying morphism are equal.
* `CategoryTheory.Aut.comp_pow_hom_of_comp`: iterating an automorphism that reindexes a
  family of morphisms reindexes that family by the corresponding function iterate.
* `CategoryTheory.Aut.zpow_asIso_hom_comp_eq`: a morphism invariant under an automorphism is
  invariant under its integer powers.
* `CategoryTheory.Aut.toEnd_of`: the endomorphism underlying the automorphism given by an
  isomorphism `α : X ≅ X` is `α.hom`.
* `CategoryTheory.Aut.toEnd_injective`: an automorphism is determined by its endomorphism.
* `CategoryTheory.Aut.of_pow_eq_one_iff_forall_app`: an automorphism of a functor has `n`-th power
  `1` exactly when each of its components does.
* `CategoryTheory.Aut.isOfFinOrder_of_iff_exists_forall_app`: it has finite order exactly when there
  is one positive integer `N` such that the `N`-th power of each of its components is `1`.
* `CategoryTheory.Aut.asIso_conjAut`: conjugation by the isomorphism of an automorphism `σ` is
  conjugation by `σ` in the automorphism group.
* `CategoryTheory.Iso.conjAut_symm_apply`: the inverse of conjugation by `α` is conjugation by
  `α.symm`, so the two cancel (`CategoryTheory.Iso.symm_self_conjAut`,
  `CategoryTheory.Iso.self_symm_conjAut`).
* `CategoryTheory.Iso.natCard_aut_eq` and `CategoryTheory.Iso.enatCard_aut_eq`: isomorphic objects
  have automorphism groups of the same cardinality, in `ℕ` and in `ℕ∞`.
* `CategoryTheory.Functor.FullyFaithful.natCard_aut_obj` and
  `CategoryTheory.Functor.FullyFaithful.enatCard_aut_obj`: a fully faithful functor preserves the
  cardinality of automorphism groups, in `ℕ` and in `ℕ∞`.
* `TauCeti.small_iso`, `TauCeti.small_aut`: if the morphisms `X ⟶ Y` form a `w`-small type, so do
  the isomorphisms `X ≅ Y`; in particular `Aut X` is `w`-small when `X ⟶ X` is, for instance in a
  `w`-locally small category.
-/

public section

namespace CategoryTheory.Aut

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C} {ι : Type*}

/-- Iterating an automorphism which reindexes a family of morphisms reindexes that family by the
corresponding function iterate. -/
theorem comp_pow_hom_of_comp (γ : Aut X) (F : ι → (Y ⟶ X)) (s : ι → ι)
    (h : ∀ i, F i ≫ γ.asIso.hom = F (s i)) (m : ℕ) (i : ι) :
    F i ≫ (γ ^ m).asIso.hom = F (s^[m] i) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih => simp [pow_succ, reassoc_of% h, ih]

/-- A morphism out of `X` that is invariant under an automorphism is invariant under all of its
integer powers. -/
theorem zpow_asIso_hom_comp_eq (γ : Aut X) {q : X ⟶ Y} (h : γ.asIso.hom ≫ q = q) (n : ℤ) :
    (γ ^ n).asIso.hom ≫ q = q := by
  -- `(Aut X)ᵐᵒᵖ` acts on `X ⟶ Y` by precomposition; by definition, `h` says that `γ` fixes `q`
  let _ : MulAction (Aut X)ᵐᵒᵖ (X ⟶ Y) := MulAction.compHom _ (MonoidHom.op (toEnd (X := X)))
  exact MulAction.mem_fixedBy_zpow (g := MulOpposite.op γ) (a := q) h n

/-- Two automorphisms are equal when their underlying morphisms are. -/
theorem ext_asIso_hom {a b : Aut X} (h : a.asIso.hom = b.asIso.hom) : a = b :=
  Aut.ext (Iso.ext h)

/-- The endomorphism underlying the automorphism given by an isomorphism `α : X ≅ X` is
`α.hom`. -/
@[simp]
theorem toEnd_of (α : X ≅ X) : Aut.toEnd (Aut.of α) = End.of α.hom := by
  ext
  simp

/-- An automorphism is determined by the underlying endomorphism. -/
theorem toEnd_injective : Function.Injective (Aut.toEnd (X := X)) := fun _ _ h ↦
  ext_asIso_hom (by simpa using congrArg End.asHom h)

/-- An automorphism of a functor satisfies `α ^ n = 1` exactly when each of its components does. -/
theorem of_pow_eq_one_iff_forall_app {D : Type*} [Category* D] {F : C ⥤ D} (α : F ≅ F) (n : ℕ) :
    Aut.of α ^ n = 1 ↔ ∀ X, (Aut.of (α.app X) : Aut (F.obj X)) ^ n = 1 := by
  -- The component at `X` is the image under the evaluation functor at `X`. By definition
  -- `((evaluation C D).obj X).obj F` is `F.obj X`, so `h₁` and `h` are about `Aut (F.obj X)`.
  have h₁ (X : C) : ((evaluation C D).obj X).mapAut F (Aut.of α) = Aut.of (α.app X) :=
    ext_asIso_hom (by simp)
  have h (X : C) : ((evaluation C D).obj X).mapAut F (Aut.of α ^ n) = Aut.of (α.app X) ^ n := by
    rw [map_pow, h₁]
  refine ⟨fun hα X ↦ by rw [← h, hα, map_one], fun hα ↦ ext_asIso_hom ?_⟩
  ext X
  simpa only [Functor.mapAut_apply_asIso, Functor.mapIso_hom, evaluation_obj_obj,
    evaluation_obj_map, one_asIso, Iso.refl_hom, NatTrans.id_app] using
    congrArg (fun a ↦ a.asIso.hom) ((h X).trans (hα X))

/-- An automorphism of a functor has finite order exactly when one positive power of each of its
components, with the same exponent for all components, is the identity. -/
theorem isOfFinOrder_of_iff_exists_forall_app {D : Type*} [Category* D] {F : C ⥤ D} (α : F ≅ F) :
    IsOfFinOrder (Aut.of α) ↔
      ∃ N : ℕ, 0 < N ∧ ∀ X, (Aut.of (α.app X) : Aut (F.obj X)) ^ N = 1 := by
  simp only [isOfFinOrder_iff_pow_eq_one, of_pow_eq_one_iff_forall_app]

/-- Conjugation by the isomorphism of an automorphism `σ` is conjugation by `σ` in the automorphism
group. -/
@[simp]
theorem asIso_conjAut (σ τ : Aut X) : σ.asIso.conjAut τ = σ * τ * σ⁻¹ := by
  ext1
  simp [Iso.conjAut_apply]

end CategoryTheory.Aut

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The inverse of conjugation by `α` on automorphism groups is conjugation by `α.symm`. -/
@[simp]
lemma Iso.conjAut_symm_apply {X Y : C} (α : X ≅ Y) (f : Aut Y) :
    α.conjAut.symm f = α.symm.conjAut f := by
  rw [MulEquiv.symm_apply_eq]
  ext1
  simp [Iso.conjAut_apply]

/-- Conjugating by `α` and then by `α.symm` does nothing. -/
@[simp]
theorem Iso.symm_self_conjAut {X Y : C} (α : X ≅ Y) (f : Aut X) :
    α.symm.conjAut (α.conjAut f) = f := by
  rw [← Iso.conjAut_symm_apply, MulEquiv.symm_apply_apply]

/-- Conjugating by `α.symm` and then by `α` does nothing. -/
@[simp]
theorem Iso.self_symm_conjAut {X Y : C} (α : X ≅ Y) (f : Aut Y) :
    α.conjAut (α.symm.conjAut f) = f :=
  α.symm.symm_self_conjAut f

/-- Isomorphic objects have automorphism groups of the same cardinality: an isomorphism `x ≅ y`
conjugates `Aut x` onto `Aut y`. -/
theorem Iso.natCard_aut_eq {X Y : C} (e : X ≅ Y) : Nat.card (Aut X) = Nat.card (Aut Y) :=
  Nat.card_congr (Aut.autMulEquivOfIso e).toEquiv

/-- Isomorphic objects have automorphism groups of the same extended cardinality. -/
theorem Iso.enatCard_aut_eq {X Y : C} (e : X ≅ Y) : ENat.card (Aut X) = ENat.card (Aut Y) :=
  ENat.card_congr (Aut.autMulEquivOfIso e).toEquiv

/-- A fully faithful functor preserves the cardinality of automorphism groups. -/
theorem Functor.FullyFaithful.natCard_aut_obj {F : C ⥤ D} (hF : F.FullyFaithful) (x : C) :
    Nat.card (Aut (F.obj x)) = Nat.card (Aut x) :=
  (Nat.card_congr (hF.autMulEquivOfFullyFaithful x).toEquiv).symm

/-- A fully faithful functor preserves the extended cardinality of automorphism groups. -/
theorem Functor.FullyFaithful.enatCard_aut_obj {F : C ⥤ D} (hF : F.FullyFaithful) (x : C) :
    ENat.card (Aut (F.obj x)) = ENat.card (Aut x) :=
  (ENat.card_congr (hF.autMulEquivOfFullyFaithful x).toEquiv).symm

end CategoryTheory

namespace TauCeti

open CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C]

/-- If the morphisms `X ⟶ Y` form a `w`-small type, so do the isomorphisms `X ≅ Y`. -/
instance small_iso (X Y : C) [Small.{w} (X ⟶ Y)] : Small.{w} (X ≅ Y) :=
  small_of_injective (f := Iso.hom) fun _ _ h ↦ Iso.ext h

/-- If the endomorphisms of `X` form a `w`-small type, so does its automorphism group. In
particular automorphism groups in a `w`-locally small category are `w`-small. -/
instance small_aut (X : C) [Small.{w} (X ⟶ X)] : Small.{w} (Aut X) :=
  small_map Aut.isoEquiv

end TauCeti
