/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.Algebra.Category.CommAlgCat.Basic

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Pushouts of commutative algebras are tensor products

A pushout square `A ⟶ B`, `A ⟶ C`, `B ⟶ D`, `C ⟶ D` in `CommAlgCat k` is a tensor-product square
of rings: with the algebra structures induced by its four maps, `D` is the pushout
`C ⊗[A] B` in the sense of `Algebra.IsPushout`. Since base change commutes with finite products,
faithful flatness of a map `A → ∏ Bᵢ` passes to the cobase-changed map `C → ∏ (C ⊗[A] Bᵢ)`. For a
single ring-map property stable under base change, use Mathlib's
`RingHom.isStableUnderCobaseChange_toMorphismProperty_iff` after mapping to `CommRingCat`.

## Main statements

* `CommAlgCat.isPushout_toAlgebra`: a categorical pushout square is an `Algebra.IsPushout`.
* `CommAlgCat.faithfullyFlat_pi_of_isPushout`: cobase change of a faithfully flat map into a
  finite product.
-/

public section

open CategoryTheory Limits

universe u

namespace CommAlgCat

variable {k : Type u} [CommRing k] {A B C D : CommAlgCat.{u} k}

/-- **A pushout square of commutative algebras is a tensor product.** For a pushout square
`f : A ⟶ B`, `g : A ⟶ C`, `inl : B ⟶ D`, `inr : C ⟶ D`, the algebra structures induced by the
maps make `D` the pushout `C ⊗[A] B` in the sense of `Algebra.IsPushout`. -/
theorem isPushout_toAlgebra {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (h : IsPushout f g inl inr) :
    letI := f.hom.toRingHom.toAlgebra
    letI := g.hom.toRingHom.toAlgebra
    letI := inl.hom.toRingHom.toAlgebra
    letI := inr.hom.toRingHom.toAlgebra
    letI := (f ≫ inl).hom.toRingHom.toAlgebra
    haveI := isScalarTower_toAlgebra_of_comp f inl _ rfl
    haveI := isScalarTower_toAlgebra_of_comp g inr _ h.w.symm
    Algebra.IsPushout A B C D := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := g.hom.toRingHom.toAlgebra
  let _ := inl.hom.toRingHom.toAlgebra
  let _ := inr.hom.toRingHom.toAlgebra
  let _ := (f ≫ inl).hom.toRingHom.toAlgebra
  have := isScalarTower_toAlgebra_of_comp f inl _ rfl
  have := isScalarTower_toAlgebra_of_comp g inr _ h.w.symm
  rw [← CommRingCat.isPushout_iff_isPushout]
  exact h.map (forget₂ (CommAlgCat.{u} k) CommRingCat.{u})

/-- **Cobase change of a faithfully flat map into a finite product.** If `A → ∏ Bᵢ` is faithfully
flat and `Pᵢ = A' ⊗_A Bᵢ` are the pushouts along `g : A ⟶ A'`, then `A' → ∏ Pᵢ` is faithfully
flat: base change commutes with finite products. -/
theorem faithfullyFlat_pi_of_isPushout {ι : Type*} [_root_.Finite ι] {A A' : CommAlgCat.{u} k}
    {B P : ι → CommAlgCat.{u} k} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (h : ∀ i, IsPushout (f i) g (inl i) (inr i))
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat) :
    (RingHom.pi fun i ↦ (inr i).hom.toRingHom).FaithfullyFlat := by
  let _ : Algebra A A' := g.hom.toRingHom.toAlgebra
  let _ (i : ι) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
  let _ (i : ι) : Algebra A' (P i) := (inr i).hom.toRingHom.toAlgebra
  let _ (i : ι) : Algebra (B i) (P i) := (inl i).hom.toRingHom.toAlgebra
  let _ (i : ι) : Algebra A (P i) := (f i ≫ inl i).hom.toRingHom.toAlgebra
  have _ (i : ι) := isScalarTower_toAlgebra_of_comp (f i) (inl i) _ rfl
  have _ (i : ι) := isScalarTower_toAlgebra_of_comp g (inr i) _ (h i).w.symm
  have hpo (i : ι) := isPushout_toAlgebra (h i)
  -- Base change commutes with finite products.
  have hbc := IsBaseChange.pi (S := A')
    (fun i ↦ (IsScalarTower.toAlgHom A (B i) (P i)).toLinearMap) fun i ↦ (hpo i).symm.out
  have := (RingHom.faithfullyFlat_pi_iff_module _).mp hf
  exact (RingHom.faithfullyFlat_pi_iff_module _).mpr (.of_linearEquiv _ _ hbc.equiv.symm)

end CommAlgCat
