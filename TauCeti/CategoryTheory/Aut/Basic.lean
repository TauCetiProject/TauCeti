/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Endomorphism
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
