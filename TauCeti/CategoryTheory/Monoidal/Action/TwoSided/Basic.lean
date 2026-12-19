/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Opposite.Linear
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# Two-sided tensoring through the Deligne product

The bifunctor sending `(X, Y)` to `Z ↦ X ⊗ (Z ⊗ unmop Y)` is scalar-linear in
both variables. It therefore extends to an additive scalar-linear functor from
`DeligneProduct k C Cᴹᵒᵖ` to endofunctors of `C`. On a formal finite biproduct of
pairs, the extension is the corresponding pointwise biproduct of two-sided tensor functors.

For finite split semisimple categories this is the underlying functor of the canonical
Deligne-product action used to define the canonical algebra. Action coherence and the
internal end of the tensor unit require further constructions.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Example 7.9.14.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits

namespace TauCeti.DeligneProduct

universe u

variable (k : Type u) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tensoring on both sides, with the second factor in the monoidal opposite. -/
@[expose] def twoSidedTensorBifunctor : C ⥤ Cᴹᵒᵖ ⥤ C ⥤ C where
  obj X :=
    { obj Y := tensorRight (unmop Y) ⋙ tensorLeft X
      map g :=
        { app Z := X ◁ (Z ◁ g.unmop)
          naturality Z Z' h := by
            dsimp
            simp only [← whiskerLeft_comp]
            congr 1
            exact (whisker_exchange h g.unmop).symm }
      map_id Y := by ext Z; simp
      map_comp g h := by ext Z; simp }
  map f :=
    { app Y :=
        { app Z := f ▷ (Z ⊗ unmop Y)
          naturality Z Z' h := by
            dsimp
            exact whisker_exchange f (h ▷ unmop Y) }
      naturality Y Y' g := by
        ext Z
        dsimp
        exact whisker_exchange f (Z ◁ g.unmop) }
  map_id X := by
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext Z
    exact id_whiskerRight _ _
  map_comp f g := by
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext Z
    exact comp_whiskerRight _ _ _

instance (X : C) : ((twoSidedTensorBifunctor C).obj X).Additive where
  map_add := by
    intro Y Y' f g
    apply NatTrans.ext
    funext Z
    change X ◁ (Z ◁ (f + g).unmop) = X ◁ (Z ◁ f.unmop) + X ◁ (Z ◁ g.unmop)
    simp

instance (X : C) : ((twoSidedTensorBifunctor C).obj X).Linear k where
  map_smul := by
    intro Y Y' f a
    apply NatTrans.ext
    funext Z
    change X ◁ (Z ◁ (a • f).unmop) = a • (X ◁ (Z ◁ f.unmop))
    simp

instance : (twoSidedTensorBifunctor C).Additive where
  map_add := by
    intro X X' f g
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext Z
    change (f + g) ▷ (Z ⊗ unmop Y) = f ▷ (Z ⊗ unmop Y) + g ▷ (Z ⊗ unmop Y)
    simp

instance : (twoSidedTensorBifunctor C).Linear k where
  map_smul := by
    intro X X' f a
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext Z
    change (a • f) ▷ (Z ⊗ unmop Y) = a • (f ▷ (Z ⊗ unmop Y))
    simp

variable [HasFiniteBiproducts C]

local instance : HasFiniteBiproducts (C ⥤ C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The scalar-linear extension of two-sided tensoring to the Deligne product. -/
-- Expose the carrier so downstream tensor comparisons can use the Deligne lift formulas.
@[expose] noncomputable def twoSidedTensorFunctor : DeligneProduct k C Cᴹᵒᵖ ⥤ C ⥤ C :=
  lift k (twoSidedTensorBifunctor C)

instance : (twoSidedTensorFunctor k C).Additive := by
  dsimp [twoSidedTensorFunctor]
  infer_instance

instance : (twoSidedTensorFunctor k C).Linear k := by
  dsimp [twoSidedTensorFunctor]
  infer_instance

/-- On a pair, the Deligne extension agrees with tensoring on the two sides. -/
noncomputable def twoSidedTensorPairIso (X : C) (Y : Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj ((bifunctor k C Cᴹᵒᵖ).obj X |>.obj Y) ≅
      tensorRight (unmop Y) ⋙ tensorLeft X :=
  ((bifunctorCompLiftIso k (twoSidedTensorBifunctor C)).app X).app Y

/-- Every object is obtained by applying a pure two-sided tensor functor to the tensor unit. -/
noncomputable def twoSidedTensorUnitGeneratorIso (Z : C) :
    ((twoSidedTensorFunctor k C).obj
      ((bifunctor k C Cᴹᵒᵖ).obj Z |>.obj (mop (𝟙_ C)))).obj (𝟙_ C) ≅ Z :=
  (twoSidedTensorPairIso k C Z (mop (𝟙_ C))).app (𝟙_ C) ≪≫
    (Iso.refl Z ⊗ᵢ (λ_ (𝟙_ C))) ≪≫ ρ_ Z

/-- The tensor unit generates by quotients under the underlying Deligne tensor functor. -/
theorem twoSidedTensor_quotient_generator :
    ∀ Z : C, ∃ B : DeligneProduct k C Cᴹᵒᵖ,
      ∃ p : ((twoSidedTensorFunctor k C).obj B).obj (𝟙_ C) ⟶ Z, Epi p := by
  intro Z
  exact ⟨((bifunctor k C Cᴹᵒᵖ).obj Z).obj (mop (𝟙_ C)),
    (twoSidedTensorUnitGeneratorIso k C Z).hom, inferInstance⟩

end TauCeti.DeligneProduct
