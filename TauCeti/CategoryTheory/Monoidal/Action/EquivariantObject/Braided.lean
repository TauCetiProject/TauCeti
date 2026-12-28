/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Braided

/-!
# The braiding of equivariant objects

Let a monoid `H` act on a braided category `C` by braided functors. The braiding of `C` is then a
morphism of equivariant objects, so the monoidal category of equivariant objects is braided and the
forgetful functor to `C` is braided. If `C` is symmetric, the category of equivariant objects is
symmetric.

## Main definitions

* `TauCeti.EquivariantObject.instBraidedCategory`: the braided category of equivariant objects.
* `TauCeti.EquivariantObject.instSymmetricCategory`: it is symmetric if `C` is symmetric.
* `TauCeti.EquivariantObject.instBraidedForget`: the forgetful functor is braided.

## References

* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*, Selecta
  Mathematica 16 (2010), §4.2.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

namespace EquivariantObject

open TensorAction

section Braided

variable {H C : Type*} [Monoid H] [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalLeftAction (Discrete H) C] [TensorAction (Discrete H) C] [IsBraided (Discrete H) C]

/-- The equivariance condition of the braiding, written in `C`. -/
private theorem braiding_comm (X Y : EquivariantObject H C) (c : Discrete H) :
    c ⊴ₗ (β_ X.obj Y.obj).hom ≫ (actionTensorObjIso c Y.obj X.obj).hom ≫
        ((Y.iso c).hom ⊗ₘ (X.iso c).hom) =
      ((actionTensorObjIso c X.obj Y.obj).hom ≫ ((X.iso c).hom ⊗ₘ (Y.iso c).hom)) ≫
        (β_ X.obj Y.obj).hom := by
  rw [actionHomRight_braiding_hom_assoc, Category.assoc, BraidedCategory.braiding_naturality]

/-- **The braided category of equivariant objects** of an action by braided functors. The braiding
is the braiding of `C`. -/
instance instBraidedCategory : BraidedCategory (EquivariantObject H C) :=
  -- The comparisons of the forgetful functor are identities between objects that agree only after
  -- unfolding `forget` and the tensor product, so its condition is given as a term, which unfolds
  -- them, and not by `simp` with `forget_μ`.
  .ofFaithful (forget H C)
    (fun X Y ↦ isoMk (β_ X.obj Y.obj) fun c ↦ by
      simpa only [tensorObj_iso, Iso.trans_hom, MonoidalCategory.tensorIso_hom] using
        braiding_comm X Y c)
    fun _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm

@[simp]
theorem braiding_hom_hom (X Y : EquivariantObject H C) :
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom := rfl

@[simp]
theorem braiding_inv_hom (X Y : EquivariantObject H C) :
    (β_ X Y).inv.hom = (β_ X.obj Y.obj).inv := rfl

/-- The forgetful functor from equivariant objects is braided. -/
instance instBraidedForget : (forget H C).Braided where
  -- As in `instBraidedCategory`, the term unfolds `forget` and the tensor product and braiding of
  -- equivariant objects, after which the comparisons `μ` of `forget` are identities.
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end Braided

/-- The category of equivariant objects of a braided action on a symmetric category is
symmetric. -/
instance instSymmetricCategory {H C : Type*} [Monoid H] [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalLeftAction (Discrete H) C] [TensorAction (Discrete H) C]
    [IsBraided (Discrete H) C] : SymmetricCategory (EquivariantObject H C) :=
  .ofFaithful (forget H C)

end EquivariantObject

end TauCeti
