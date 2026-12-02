/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Pushouts of finite products of commutative rings

If `S'ᵢ = R' ⊗_R Sᵢ` are pushouts along a common map `R → R'`, then `∏ S'ᵢ` is the pushout of
`∏ Sᵢ` along `R → R'`, provided there are finitely many factors: base change commutes with finite
products (`IsBaseChange.pi`). In particular, faithful flatness of a map `A → ∏ Bᵢ` passes to the
cobase-changed map `A' → ∏ Pᵢ`, although the factors `A → Bᵢ` need not be faithfully flat
individually.

## Main statements

* `Algebra.IsPushout.pi`: pointwise pushouts of finitely many algebras give a pushout of the
  products.
* `RingHom.FaithfullyFlat.pi_of_isPushout`: cobase change in `CommRingCat` of a faithfully flat
  map into a finite product.
-/

public section

open CategoryTheory

universe u

namespace Algebra.IsPushout

/-- **Pushouts commute with finite products.** If each `S'ᵢ` is the pushout `R' ⊗_R Sᵢ`, then
`∏ S'ᵢ` is the pushout `R' ⊗_R ∏ Sᵢ`, for an algebra structure of `∏ S'ᵢ` over `∏ Sᵢ` acting
componentwise. The scalar tower over `∏ Sᵢ` is stated for the action of the algebra
structure, which differs syntactically from the pointwise action `Pi.smul'`. -/
theorem pi {ι : Type*} [_root_.Finite ι] {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    {S S' : ι → Type*} [∀ i, CommRing (S i)] [∀ i, CommRing (S' i)] [∀ i, Algebra R (S i)]
    [∀ i, Algebra R (S' i)] [∀ i, Algebra R' (S' i)] [∀ i, Algebra (S i) (S' i)]
    [∀ i, IsScalarTower R (S i) (S' i)] [∀ i, IsScalarTower R R' (S' i)]
    [Algebra (∀ i, S i) (∀ i, S' i)]
    [@IsScalarTower R (∀ i, S i) (∀ i, S' i) Algebra.toSMul Algebra.toSMul Algebra.toSMul]
    (hmap : ∀ x i, algebraMap (∀ i, S i) (∀ i, S' i) x i = algebraMap (S i) (S' i) (x i))
    [∀ i, Algebra.IsPushout R (S i) R' (S' i)] :
    Algebra.IsPushout R (∀ i, S i) R' (∀ i, S' i) := by
  have hbc := IsBaseChange.pi (S := R')
    (fun i ↦ (IsScalarTower.toAlgHom R (S i) (S' i)).toLinearMap)
    fun i ↦ (Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout R (S i) R' (S' i))).out
  have heq : (IsScalarTower.toAlgHom R (∀ i, S i) (∀ i, S' i)).toLinearMap =
      LinearMap.pi fun i ↦
        (IsScalarTower.toAlgHom R (S i) (S' i)).toLinearMap ∘ₗ LinearMap.proj i :=
    LinearMap.ext fun x ↦ funext (hmap x)
  have : Algebra.IsPushout R R' (∀ i, S i) (∀ i, S' i) := ⟨heq ▸ hbc⟩
  exact this.symm

end Algebra.IsPushout

namespace RingHom.FaithfullyFlat

/-- **Cobase change of a faithfully flat map into a finite product.** If `A → ∏ Bᵢ` is faithfully
flat and the squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ` are pushouts in `CommRingCat`, then
`A' → ∏ Pᵢ` is faithfully flat. -/
theorem pi_of_isPushout {ι : Type*} [_root_.Finite ι] {A A' : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (hf : (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat)
    (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    (RingHom.pi fun i ↦ (inr i).hom).FaithfullyFlat := by
  let _ : Algebra A A' := g.hom.toAlgebra
  let _ (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
  let _ (i : ι) : Algebra A' (P i) := (inr i).hom.toAlgebra
  let _ (i : ι) : Algebra (B i) (P i) := (inl i).hom.toAlgebra
  let _ (i : ι) : Algebra A (P i) := ((inl i).hom.comp (f i).hom).toAlgebra
  let _ : Algebra (∀ i, B i) (∀ i, P i) :=
    (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)).toAlgebra
  -- All scalar towers hold by the definitions of the algebra structures, except `A → A' → Pᵢ`,
  -- which is the commutativity of the pushout squares. The action of `∏ Bᵢ` on `∏ Pᵢ` is the
  -- one of the algebra structure, not the pointwise action `Pi.smul'`; the two agree only up to
  -- unfolding, so it is named explicitly.
  have _ (i : ι) : IsScalarTower A (B i) (P i) := .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A A' (P i) :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
  have : @IsScalarTower A (∀ i, B i) (∀ i, P i) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : Algebra.IsPushout A (B i) A' (P i) :=
    CommRingCat.isPushout_iff_isPushout.mp (h i)
  have hpo := Algebra.IsPushout.pi (R := A) (R' := A') (S := fun i ↦ B i) (S' := fun i ↦ P i)
    fun _ _ ↦ rfl
  have := (RingHom.faithfullyFlat_pi_iff_module _).mp hf
  exact (RingHom.faithfullyFlat_pi_iff_module _).mpr
    (.of_linearEquiv _ _ hpo.symm.out.equiv.symm)

end RingHom.FaithfullyFlat
