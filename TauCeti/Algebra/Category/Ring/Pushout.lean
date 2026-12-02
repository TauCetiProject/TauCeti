/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Pushouts of finite products of commutative rings

If `Pᵢ = A' ⊗_A Bᵢ` are pushouts in `CommRingCat` along a common map `A → A'`, then `∏ Pᵢ` is the
pushout of `∏ Bᵢ` along `A → A'`, provided there are finitely many factors: base change commutes
with finite products (`IsBaseChange.pi`). In particular, faithful flatness of `A → ∏ Bᵢ` passes to
`A' → ∏ Pᵢ`, although the factors `A → Bᵢ` need not be faithfully flat individually.

## Main statements

* `CommRingCat.isPushout_pi`: pointwise pushouts give a pushout of the finite products.
* `RingHom.FaithfullyFlat.pi_of_isPushout`: cobase change of a faithfully flat map into a finite
  product.
-/

public section

open CategoryTheory

universe u

namespace CommRingCat

/-- The algebra structures on a family of pushout squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ`, and on
the square of products `A ⟶ ∏ Bᵢ ⟶ ∏ Pᵢ`, `A ⟶ A' ⟶ ∏ Pᵢ`, make the latter a pushout of
algebras. -/
private theorem algebraIsPushout_pi {ι : Type*} [_root_.Finite ι] {A A' : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    letI : Algebra A A' := g.hom.toAlgebra
    letI (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
    letI (i : ι) : Algebra A' (P i) := (inr i).hom.toAlgebra
    letI (i : ι) : Algebra A (P i) := ((inl i).hom.comp (f i).hom).toAlgebra
    letI : Algebra (∀ i, B i) (∀ i, P i) :=
      (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)).toAlgebra
    haveI : @IsScalarTower A (∀ i, B i) (∀ i, P i) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      .of_algebraMap_eq fun _ ↦ rfl
    haveI (i : ι) : IsScalarTower A A' (P i) :=
      .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
    Algebra.IsPushout A (∀ i, B i) A' (∀ i, P i) := by
  let _ : Algebra A A' := g.hom.toAlgebra
  let _ (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
  let _ (i : ι) : Algebra A' (P i) := (inr i).hom.toAlgebra
  let _ (i : ι) : Algebra (B i) (P i) := (inl i).hom.toAlgebra
  let _ (i : ι) : Algebra A (P i) := ((inl i).hom.comp (f i).hom).toAlgebra
  let _ : Algebra (∀ i, B i) (∀ i, P i) :=
    (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)).toAlgebra
  -- The scalar action of `∏ Bᵢ` on `∏ Pᵢ` is the one of the algebra structure, not the
  -- pointwise action `Pi.smul'`; the two agree, but only up to unfolding.
  have : @IsScalarTower A (∀ i, B i) (∀ i, P i) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A (B i) (P i) := .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A A' (P i) :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
  have hpo (i : ι) : Algebra.IsPushout A (B i) A' (P i) := isPushout_iff_isPushout.mp (h i)
  -- Base change commutes with finite products.
  have hbc := IsBaseChange.pi (S := A')
    (fun i ↦ (IsScalarTower.toAlgHom A (B i) (P i)).toLinearMap) fun i ↦ (hpo i).symm.out
  have : Algebra.IsPushout A A' (∀ i, B i) (∀ i, P i) := ⟨hbc⟩
  exact this.symm

/-- **Pushouts commute with finite products.** If the squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ` are
pushouts, so is the square `A ⟶ ∏ Bᵢ ⟶ ∏ Pᵢ`, `A ⟶ A' ⟶ ∏ Pᵢ` of products. -/
theorem isPushout_pi {ι : Type u} [_root_.Finite ι] {A A' : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i}
    (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    IsPushout (ofHom (RingHom.pi fun i ↦ (f i).hom)) g
      (ofHom (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)))
      (ofHom (RingHom.pi fun i ↦ (inr i).hom)) := by
  let _ : Algebra A A' := g.hom.toAlgebra
  let _ (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
  let _ (i : ι) : Algebra A' (P i) := (inr i).hom.toAlgebra
  let _ (i : ι) : Algebra A (P i) := ((inl i).hom.comp (f i).hom).toAlgebra
  let _ : Algebra (∀ i, B i) (∀ i, P i) :=
    (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)).toAlgebra
  have : @IsScalarTower A (∀ i, B i) (∀ i, P i) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A A' (P i) :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
  have := algebraIsPushout_pi h
  exact isPushout_of_isPushout A (∀ i, B i) A' (∀ i, P i)

end CommRingCat

namespace RingHom.FaithfullyFlat

/-- **Cobase change of a faithfully flat map into a finite product.** If `A → ∏ Bᵢ` is faithfully
flat and the squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ` are pushouts in `CommRingCat`, then
`A' → ∏ Pᵢ` is faithfully flat. The index type may lie in any universe, so this does not go
through `CommRingCat.isPushout_pi`. -/
theorem pi_of_isPushout {ι : Type*} [_root_.Finite ι] {A A' : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (hf : (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat)
    (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    (RingHom.pi fun i ↦ (inr i).hom).FaithfullyFlat := by
  let _ : Algebra A A' := g.hom.toAlgebra
  let _ (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
  let _ (i : ι) : Algebra A' (P i) := (inr i).hom.toAlgebra
  let _ (i : ι) : Algebra A (P i) := ((inl i).hom.comp (f i).hom).toAlgebra
  let _ : Algebra (∀ i, B i) (∀ i, P i) :=
    (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)).toAlgebra
  have : @IsScalarTower A (∀ i, B i) (∀ i, P i) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A A' (P i) :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
  have hpo := CommRingCat.algebraIsPushout_pi h
  have := (RingHom.faithfullyFlat_pi_iff_module _).mp hf
  exact (RingHom.faithfullyFlat_pi_iff_module _).mpr
    (.of_linearEquiv _ _ hpo.symm.out.equiv.symm)

end RingHom.FaithfullyFlat
