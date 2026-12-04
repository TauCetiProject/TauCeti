/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Prestack

/-!
# The change-of-band prestack on a large site

These importing examples check the change-of-band prestack with site objects and fibre objects one
universe above arrows and coefficients. They also check that change of band along the identity
gives back the gerbe with its band, and that along the zero homomorphism the original band becomes
trivial.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} [F.IsGerbe J]
  {A B : Sheaf J AddCommGrpCat.{u}} (b : F.AbelianBanding J A) (φ : A ⟶ B)
  [∀ U : C, HasWeakSheafify (J.over U) (Type u)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type u)]

example : (b.changeBandPrestack φ).IsPrestack J := inferInstance

example : (b.changeBandPrestack φ).AbelianBanding J B := b.changeBandPrestackBanding φ

example : Pseudofunctor.BandCompatible φ b (b.changeBandPrestackBanding φ)
    (b.toChangeBandPrestack φ) := inferInstance

example : (b.changeBandPrestack (𝟙 A)).IsGerbe J := b.isGerbe_changeBandPrestack_of_isIso (𝟙 A)

example : Pseudofunctor.BandPreserving b (b.changeBandPrestackBanding (𝟙 A))
    (b.toChangeBandPrestack (𝟙 A)) := inferInstance

open scoped Pseudofunctor.StrongTrans in
example : Bicategory.Equivalence F (b.changeBandPrestack (𝟙 A)) :=
  b.toChangeBandPrestackEquivalence (𝟙 A)

/-- Along the zero homomorphism every band automorphism of `F` becomes an identity. -/
example (U : C) (x : F.obj (.mk (op U))) (a : Multiplicative (A.obj.obj (op U))) :
    (b.toChangeBandFiber (0 : A ⟶ B)).map (b.mulEquiv U x a).asIso.hom = 𝟙 _ := by
  have h := b.toChangeBandFiber_map_homAct (0 : A ⟶ B) (𝟙 x) a
  rw [Pseudofunctor.AbelianBanding.homAct_def, Category.id_comp, CategoryTheory.Functor.map_id] at h
  exact h.trans (one_smul _ _)
