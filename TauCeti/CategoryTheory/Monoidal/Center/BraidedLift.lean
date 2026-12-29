/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Centralizer
public import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# The two central functors of a braided category

For a braided monoidal category `C`, Mathlib's `CategoryTheory.Center.ofBraided C` lifts an object
`X` to the Drinfeld centre with the half-braiding `β_ X U : X ⊗ U ≅ U ⊗ X`, and is monoidal with
identity tensorator and unit. This file proves that it is braided: the braiding of the centre
between two lifted objects is the lift of the braiding of `C`.

The inverse of a braiding is again a braiding (Mathlib's `reverseBraiding`), and using it in place
of the braiding of `C` gives a second functor `CategoryTheory.Center.ofBraidedRev C`, with the
same underlying objects and morphisms; it is braided for the reverse braiding of `C`. The images
of the two functors centralize each other: the braidings of the centre between
`(ofBraided C).obj X` and `(ofBraidedRev C).obj Y`, in either order, are mutually inverse.

## Main declarations

* `CategoryTheory.Center.instBraidedOfBraided`: `ofBraided C` is a braided functor;
* `CategoryTheory.Center.ofBraidedRev`: the lift to the centre with the reverse braiding, with
  `CategoryTheory.Center.instBraidedOfBraidedRev` giving its braided-functor structure and
  `CategoryTheory.Center.ofBraidedRev_braided` its explicit braiding equation;
* `CategoryTheory.Center.braidedCentralizer_ofBraidedRev_ofBraided`: the images of
  `ofBraided C` and `ofBraidedRev C` centralize each other in the existing centralizer API.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §XIII.4,
  pp. 330–333: Definition XIII.4.1 (the centre), Theorem XIII.4.2 (its braiding is given by the
  half-braidings) and Corollary XIII.4.4 (a braided category has a braided tensor functor to its
  centre which is a section of the forgetful functor). Definition XIII.4.1 writes a
  half-braiding on `V` in the direction `X ⊗ V ≅ V ⊗ X`; the stored Lean half-braiding has
  the inverse direction. Kassel uses strict tensor categories; here the lifts use the
  existing monoidal centre for arbitrary monoidal categories. §XIII.1, p. 315: the inverse
  braiding interchanges the hexagon conditions.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable (C)

/-- The lift `ofBraided C : C ⥤ Center C` is a braided functor: the braiding of the centre between
two lifted objects has underlying morphism the braiding of `C`. -/
instance instBraidedOfBraided : (ofBraided C).Braided where
  braided X Y := by
    ext
    simp only [comp_f, braiding_hom_f', ofBraided_μ_f]
    -- `ofBraided` stores the source braiding as its half-braiding and maps it unchanged.
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    simp

/-- The lift of `C` to its centre with the reverse braiding: `X` with the half-braiding
`(β_ U X)⁻¹ : X ⊗ U ≅ U ⊗ X`. It is `ofBraided C` for the braiding `reverseBraiding C`. -/
@[expose] def ofBraidedRev : C ⥤ Center C :=
  @ofBraided C _ _ (reverseBraiding C)

instance : (ofBraidedRev C).Monoidal :=
  @instMonoidalOfBraided C _ _ (reverseBraiding C)

/-- The reverse lift is a braided functor from `C` equipped with its reverse braiding. -/
instance instBraidedOfBraidedRev :
    @Functor.Braided C _ _ (reverseBraiding C) (Center C) _ _ _ (ofBraidedRev C) :=
  @instBraidedOfBraided C _ _ (reverseBraiding C)

variable {C}

@[simp]
lemma ofBraidedRev_obj_fst (X : C) : ((ofBraidedRev C).obj X).1 = X :=
  rfl

@[simp]
lemma ofBraidedRev_obj_snd_β (X U : C) : ((ofBraidedRev C).obj X).2.β U = (β_ U X).symm :=
  rfl

@[simp]
lemma ofBraidedRev_map_f {X Y : C} (f : X ⟶ Y) : ((ofBraidedRev C).map f).f = f :=
  rfl

variable (C) in
@[simp]
lemma ofBraidedRev_ε_f : (Functor.LaxMonoidal.ε (ofBraidedRev C)).f = 𝟙 _ :=
  rfl

variable (C) in
@[simp]
lemma ofBraidedRev_η_f : (Functor.OplaxMonoidal.η (ofBraidedRev C)).f = 𝟙 _ :=
  rfl

@[simp]
lemma ofBraidedRev_μ_f (X Y : C) : (Functor.LaxMonoidal.μ (ofBraidedRev C) X Y).f = 𝟙 _ :=
  rfl

@[simp]
lemma ofBraidedRev_δ_f (X Y : C) : (Functor.OplaxMonoidal.δ (ofBraidedRev C) X Y).f = 𝟙 _ :=
  rfl

/-- The lift `ofBraidedRev C` is braided for the reverse braiding `(β_ Y X)⁻¹` of `C`: the
braiding of the centre between two lifted objects has underlying morphism `(β_ Y X)⁻¹`. -/
@[reassoc]
theorem ofBraidedRev_braided (X Y : C) :
    Functor.LaxMonoidal.μ (ofBraidedRev C) X Y ≫ (ofBraidedRev C).map (β_ Y X).inv =
      (β_ ((ofBraidedRev C).obj X) ((ofBraidedRev C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (ofBraidedRev C) Y X :=
  @Functor.LaxBraided.braided C _ _ (reverseBraiding C) (Center C) _ _ _ (ofBraidedRev C)
    (@Functor.Braided.toLaxBraided C _ _ (reverseBraiding C) (Center C) _ _ _
      (ofBraidedRev C) (instBraidedOfBraidedRev C)) X Y

/-- The images of the usual and reverse lifts centralize each other. The opposite order follows
from `TauCeti.braidedCentralizer_comm`; its double-braiding equation follows by unfolding
`TauCeti.braidedCentralizer_iff`. -/
theorem braidedCentralizer_ofBraidedRev_ofBraided (Y X : C) :
    TauCeti.braidedCentralizer ((ofBraidedRev C).obj Y) ((ofBraided C).obj X) := by
  rw [TauCeti.braidedCentralizer_iff]
  ext
  simp only [comp_f, id_f, braiding_hom_f', ofBraidedRev_obj_snd_β]
  -- The usual lift stores `β_ X Y`, while the reverse lift stores its inverse.
  change (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 _
  exact (β_ X Y).hom_inv_id

end CategoryTheory.Center

end
