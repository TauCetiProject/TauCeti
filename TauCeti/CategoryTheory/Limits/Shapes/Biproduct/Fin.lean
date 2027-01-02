/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Biproducts indexed by `Fin (n + 1)`

In a category with finite biproducts, a biproduct indexed by `Fin (n + 1)` splits off its last
summand. This is the analogue for `Fin (n + 1)` of `TauCeti.biproductOptionIso`, and it is the
inductive step for a statement about a finite sequence of objects.

## Main definitions

* `TauCeti.biproductFinSuccIsoLast`: the isomorphism of `⨁ Z` with the binary biproduct of the
  biproduct of the first `n` summands and of the last summand, with its components.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe v u

-- A category with finite biproducts has binary biproducts, but Mathlib does not make this an
-- instance.
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteBiproducts C] {n : ℕ}
  (Z : Fin (n + 1) → C)

/-- A biproduct indexed by `Fin (n + 1)` is the binary biproduct of the biproduct of its first `n`
summands and of its last summand. -/
noncomputable def biproductFinSuccIsoLast :
    ⨁ Z ≅ (⨁ fun i : Fin n ↦ Z i.castSucc) ⊞ Z (Fin.last n) :=
  (biproduct.whiskerEquiv (f := fun o ↦ Z (finSuccEquivLast.symm o)) finSuccEquivLast.symm
      fun _ ↦ Iso.refl _).symm ≪≫
    biproductOptionIso (fun o ↦ Z (finSuccEquivLast.symm o)) ≪≫ biprod.braiding _ _ ≪≫
    biprod.mapIso (biproduct.mapIso fun i ↦ eqToIso (by simp)) (eqToIso (by simp))

/-- The component of `biproductFinSuccIsoLast` at one of the first `n` summands. -/
@[reassoc (attr := simp)]
theorem biproductFinSuccIsoLast_hom_fst_π (i : Fin n) :
    (biproductFinSuccIsoLast Z).hom ≫ biprod.fst ≫ biproduct.π _ i = biproduct.π Z i.castSucc := by
  simp [biproductFinSuccIsoLast, biproduct.whiskerEquiv_inv_eq_lift, -biproduct.whiskerEquiv_inv,
    reassoc_of% biproductOptionIso_hom_snd_π fun o ↦ Z (finSuccEquivLast.symm o)]

/-- The component of `biproductFinSuccIsoLast` at the last summand. -/
@[reassoc (attr := simp)]
theorem biproductFinSuccIsoLast_hom_snd :
    (biproductFinSuccIsoLast Z).hom ≫ biprod.snd = biproduct.π Z (Fin.last n) := by
  simp [biproductFinSuccIsoLast, biproduct.whiskerEquiv_inv_eq_lift, -biproduct.whiskerEquiv_inv,
    reassoc_of% biproductOptionIso_hom_fst fun o ↦ Z (finSuccEquivLast.symm o)]

/-- The inverse of `biproductFinSuccIsoLast` on one of the first `n` summands. -/
@[reassoc (attr := simp)]
theorem biproduct_ι_biprod_inl_biproductFinSuccIsoLast_inv (i : Fin n) :
    biproduct.ι (fun i : Fin n ↦ Z i.castSucc) i ≫ biprod.inl ≫ (biproductFinSuccIsoLast Z).inv =
      biproduct.ι Z i.castSucc := by
  simp [biproductFinSuccIsoLast, ← biprod.braiding'_eq_braiding,
    reassoc_of% biproduct_ι_biprod_inr_biproductOptionIso_inv fun o ↦ Z (finSuccEquivLast.symm o)]

/-- The inverse of `biproductFinSuccIsoLast` on the last summand. -/
@[reassoc (attr := simp)]
theorem biprod_inr_biproductFinSuccIsoLast_inv :
    biprod.inr ≫ (biproductFinSuccIsoLast Z).inv = biproduct.ι Z (Fin.last n) := by
  simp [biproductFinSuccIsoLast, ← biprod.braiding'_eq_braiding,
    reassoc_of% biprod_inl_biproductOptionIso_inv fun o ↦ Z (finSuccEquivLast.symm o)]

end TauCeti
