/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# The second tensor power

The second tensor power `X^{⊗2}` is `X ⊗ (X ⊗ 𝟙_)` by definition. This file gives the isomorphism
`TauCeti.tensorPowTwoIso : X^{⊗2} ≅ X ⊗ X`, its naturality in `X`
(`TauCeti.tensorPowMap_two_comp_tensorPowTwoIso_hom`), and its compatibility with the comparison
`F (X^{⊗n}) ≅ (F X)^{⊗n}` of a strong monoidal functor
(`CategoryTheory.Functor.mapTensorPowIso_two_hom_comp_tensorPowTwoIso_hom`).
-/

public section

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

namespace TauCeti

/-- The second tensor power of `X` is `X ⊗ X`, by the right unitor on the second factor. -/
def tensorPowTwoIso (X : C) : tensorPow X 2 ≅ X ⊗ X := whiskerLeftIso X (ρ_ X)

theorem tensorPowTwoIso_hom (X : C) : (tensorPowTwoIso X).hom = X ◁ (ρ_ X).hom := (rfl)

theorem tensorPowTwoIso_inv (X : C) : (tensorPowTwoIso X).inv = X ◁ (ρ_ X).inv := (rfl)

/-- The isomorphism `X^{⊗2} ≅ X ⊗ X` is natural in `X`. -/
@[reassoc]
theorem tensorPowMap_two_comp_tensorPowTwoIso_hom {X Y : C} (f : X ⟶ Y) :
    tensorPowMap f 2 ≫ (tensorPowTwoIso Y).hom = (tensorPowTwoIso X).hom ≫ (f ⊗ₘ f) := by
  rw [tensorPowTwoIso_hom, tensorPowTwoIso_hom, ← id_tensorHom, ← id_tensorHom, tensorPowMap_succ,
    tensorPowMap_succ, tensorPowMap_zero, tensorHom_id, tensorHom_comp_tensorHom,
    rightUnitor_naturality, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

end TauCeti

namespace CategoryTheory.Functor

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- For `n = 2` the comparison `F (X^{⊗n}) ≅ (F X)^{⊗n}` is the inverse tensor comparison of `F`,
after identifying the second tensor powers with `X ⊗ X` and `F X ⊗ F X`. -/
@[reassoc]
theorem mapTensorPowIso_two_hom_comp_tensorPowTwoIso_hom (X : C) :
    (F.mapTensorPowIso X 2).hom ≫ (TauCeti.tensorPowTwoIso (F.obj X)).hom =
      F.map (TauCeti.tensorPowTwoIso X).hom ≫ OplaxMonoidal.δ F X X := by
  have h : (F.mapTensorPowIso X 1).hom ≫ (ρ_ (F.obj X)).hom = F.map (ρ_ X).hom :=
    congrArg Iso.hom (F.mapTensorPowIso_one_trans_rightUnitor X)
  rw [TauCeti.tensorPowTwoIso_hom, TauCeti.tensorPowTwoIso_hom, ← OplaxMonoidal.δ_natural_right,
    ← h, MonoidalCategory.whiskerLeft_comp, F.mapTensorPowIso_succ_hom X 1, Category.assoc]

end CategoryTheory.Functor
