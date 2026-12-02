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
# Faithful flatness of finite products under cobase change

If `A → ∏ Bᵢ` is a faithfully flat map into a finite product and `Pᵢ = A' ⊗_A Bᵢ` are pushouts in
`CommRingCat` along a common map `A → A'`, then `A' → ∏ Pᵢ` is faithfully flat, because base change
commutes with finite products (`IsBaseChange.pi`). For a single map this is Mathlib's
`RingHom.FaithfullyFlat.isStableUnderBaseChange`; the point here is that the factors `Bᵢ` need not
be faithfully flat individually.

## Main statements

* `RingHom.FaithfullyFlat.pi_of_isPushout`: cobase change of a faithfully flat map into a finite
  product.
-/

public section

open CategoryTheory

universe u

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
  have _ (i : ι) : IsScalarTower A (B i) (P i) := .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A A' (P i) :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
  have hpo (i : ι) : Algebra.IsPushout A (B i) A' (P i) :=
    CommRingCat.isPushout_iff_isPushout.mp (h i)
  -- Base change commutes with finite products.
  have hbc := IsBaseChange.pi (S := A')
    (fun i ↦ (IsScalarTower.toAlgHom A (B i) (P i)).toLinearMap) fun i ↦ (hpo i).symm.out
  have := (RingHom.faithfullyFlat_pi_iff_module _).mp hf
  exact (RingHom.faithfullyFlat_pi_iff_module _).mpr (.of_linearEquiv _ _ hbc.equiv.symm)

end RingHom.FaithfullyFlat
