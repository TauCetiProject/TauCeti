/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Completed tensor products for reflective triangulated localizations

For a localization with tensor-ideal kernel, the tensor of two local objects is isomorphic
to the reflection of the tensor of their underlying objects. The comparison from that
underlying tensor is the adjunction unit followed by the inverse of this isomorphism
under the right adjoint. This is the ordinary category step of the construction in
Bhatt–Scholze, *The pro-étale topology for schemes*, Definition 3.4.10.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.Localization.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [MonoidalCategory C] [BraidedCategory C]
  [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated]
  {L : C ⥤ D} [L.kernel.IsTriangulated]
  [ObjectProperty.TensorLE (⊤ : ObjectProperty C) L.kernel L.kernel]
  [L.IsLocalization L.kernel.trW]

variable {unit : D} (ε : L.obj (𝟙_ C) ≅ unit)
  {R : LocalizedMonoidal L L.kernel.trW ε ⥤ C}
  (adj : toMonoidalCategory L L.kernel.trW ε ⊣ R) [R.Full] [R.Faithful]

/-- The tensor of local objects is the reflection of the tensor of their underlying objects. -/
def completedTensorIso (X Y : LocalizedMonoidal L L.kernel.trW ε) :
    X ⊗ Y ≅ (toMonoidalCategory L L.kernel.trW ε).obj (R.obj X ⊗ R.obj Y) :=
  (tensorIso (asIso (adj.counit.app X)) (asIso (adj.counit.app Y))).symm ≪≫
    μ L L.kernel.trW ε (R.obj X) (R.obj Y)

/-- The completed tensor comparison respects maps of both local objects. -/
@[reassoc]
lemma completedTensorIso_hom_naturality {X Y X' Y' : LocalizedMonoidal L L.kernel.trW ε}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (completedTensorIso ε adj X' Y').hom =
      (completedTensorIso ε adj X Y).hom ≫
        (toMonoidalCategory L L.kernel.trW ε).map (R.map f ⊗ₘ R.map g) := by
  apply (cancel_epi (tensorIso (asIso (adj.counit.app X)) (asIso (adj.counit.app Y))).hom).mp
  simp only [completedTensorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  simp only [tensorIso_hom, tensorIso_inv, asIso_hom, asIso_inv]
  have hc {U V : LocalizedMonoidal L L.kernel.trW ε} (a : U ⟶ V) :
      adj.counit.app U ≫ a ≫ inv (adj.counit.app V) =
        (toMonoidalCategory L L.kernel.trW ε).map (R.map a) := by
    have h : (toMonoidalCategory L L.kernel.trW ε).map (R.map a) ≫ adj.counit.app V =
        adj.counit.app U ≫ a := adj.counit.naturality a
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hi : (adj.counit.app X ⊗ₘ adj.counit.app Y) ≫
      (inv (adj.counit.app X) ⊗ₘ inv (adj.counit.app Y)) = 𝟙 _ :=
    (tensorIso (asIso (adj.counit.app X)) (asIso (adj.counit.app Y))).hom_inv_id
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, hc f, hc g, ← Category.assoc, ← Category.assoc,
    hi, Category.id_comp]
  exact Functor.LaxMonoidal.μ_natural (toMonoidalCategory L L.kernel.trW ε) (R.map f) (R.map g)

/-- The map from the underlying tensor to the underlying object of the completed tensor. -/
def completedTensorComparison (X Y : LocalizedMonoidal L L.kernel.trW ε) :
    R.obj X ⊗ R.obj Y ⟶ R.obj (X ⊗ Y) :=
  adj.unit.app _ ≫ R.map (completedTensorIso ε adj X Y).inv

/-- Transporting the comparison along the tensor isomorphism recovers the reflection unit. -/
@[reassoc (attr := simp)]
lemma completedTensorComparison_comp {X Y : LocalizedMonoidal L L.kernel.trW ε} :
    completedTensorComparison ε adj X Y ≫ R.map (completedTensorIso ε adj X Y).hom =
      adj.unit.app (R.obj X ⊗ R.obj Y) := by
  simp [completedTensorComparison, ← Functor.map_comp]

/-- The tensor unit of the localization is the reflection of the original unit. -/
def completedTensorUnitIso :
    𝟙_ (LocalizedMonoidal L L.kernel.trW ε) ≅ (toMonoidalCategory L L.kernel.trW ε).obj (𝟙_ C) :=
  (ε' L L.kernel.trW ε).symm

end CategoryTheory.Localization.Monoidal
