/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.Basic
public import TauCeti.Analysis.CStarAlgebra.Category.Subcategory
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
import TauCeti.Analysis.CStarAlgebra.Category.ClosedRange
import TauCeti.Analysis.CStarAlgebra.Category.Hom.Space

/-!
# The C*-category of dagger Frobenius bimodules

Let `P` and `R` be monoid objects of a C*-tensor category. The dagger Frobenius `P`-`R`-bimodules
form a C*-category, with the norms of the underlying morphisms: compatibility with the actions is a
closed linear condition on a morphism of the ambient category.

## Main declarations

* `Bimod.isClosed_range_hom`: morphisms of bimodules form a closed subspace of the Hom space of the
  ambient category.
* `TauCeti.DaggerFrobeniusBimod.instCStarCategory`: the C*-category of dagger Frobenius bimodules.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3, for bimodules between Q-systems.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P R : Mon C}

namespace Bimod

/-- A morphism of bimodules has the norm of its underlying morphism. -/
instance instNorm [∀ X Y : C, Norm (X ⟶ Y)] (M N : Bimod P R) : Norm (M ⟶ N) where
  norm f := ‖f.hom‖

/-- The norm of a morphism of bimodules is the norm of its underlying morphism. -/
theorem norm_def [∀ X Y : C, Norm (X ⟶ Y)] {M N : Bimod P R} (f : M ⟶ N) :
    ‖f‖ = ‖f.hom‖ := (rfl)

open TauCeti TauCeti.CStarCategory

variable [DaggerCategory C] [DaggerMonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] normedAddCommGroup normedSpace

/-- In a C*-tensor category, the morphisms between two bimodules form a closed subspace of the
morphisms between their underlying objects. -/
theorem isClosed_range_hom (M N : Bimod P R) :
    IsClosed (Set.range (Hom.hom : (M ⟶ N) → (M.X ⟶ N.X))) := by
  have h : Set.range (Hom.hom : (M ⟶ N) → (M.X ⟶ N.X)) =
      {g | M.actLeft ≫ g = P.X ◁ g ≫ N.actLeft} ∩
        {g | M.actRight ≫ g = g ▷ R.X ≫ N.actRight} := by
    ext g
    exact ⟨by rintro ⟨f, rfl⟩; exact ⟨f.left_act_hom, f.right_act_hom⟩,
      fun hg => ⟨⟨g, hg.1, hg.2⟩, rfl⟩⟩
  rw [h]
  exact (isClosed_eq ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id))
      ((continuous_comp _ _ _).comp
        (((tensorLeft P.X).continuous_map M.X N.X).prodMk continuous_const))).inter
    (isClosed_eq ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id))
      ((continuous_comp _ _ _).comp
        (((tensorRight R.X).continuous_map M.X N.X).prodMk continuous_const)))

end Bimod

namespace TauCeti.DaggerFrobeniusBimod

variable [DaggerCategory C] [DaggerMonoidalCategory C]

/-- The functor from dagger Frobenius bimodules to the ambient category preserves daggers. -/
instance preservesDagger_ι_comp_forget :
    (ObjectProperty.ι (DaggerFrobeniusBimod (P := P) (Q := R)) ⋙
      Bimod.forget P).PreservesDagger where
  map_dagger f := dagger_hom_hom f

variable [Preadditive C] [Linear ℂ C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Dagger Frobenius bimodules between monoid objects of a C*-tensor category form a C*-category,
with the norms of the underlying morphisms. -/
instance instCStarCategory :
    CStarCategory (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := R))) :=
  have : (Bimod.forget P : Bimod P R ⥤ C).Faithful := ⟨Bimod.hom_ext _ _⟩
  .of_faithful_of_isClosed_range (ObjectProperty.ι _ ⋙ Bimod.forget P)
    (fun f => (ObjectProperty.norm_def f).trans (Bimod.norm_def f.hom)) fun M N => by
    have h : Set.range (ObjectProperty.ι _ ⋙ Bimod.forget P).map =
        Set.range (Bimod.Hom.hom : (M.obj ⟶ N.obj) → _) :=
      Set.ext fun g => ⟨fun ⟨f, hf⟩ => ⟨f.hom, hf⟩, fun ⟨f, hf⟩ => ⟨ObjectProperty.homMk f, hf⟩⟩
    rw [h]
    exact Bimod.isClosed_range_hom M.obj N.obj

end TauCeti.DaggerFrobeniusBimod
