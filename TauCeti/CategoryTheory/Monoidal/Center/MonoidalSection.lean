/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.BraidedLift
public import TauCeti.CategoryTheory.Monoidal.Ext

/-!
# Braidings as monoidal sections of the Drinfeld centre

For a monoidal category `C`, a braiding on `C` is the same thing as a monoidal section of the
forgetful functor `CategoryTheory.Center.forget C : Center C ⥤ C`, that is, a monoidal functor
`s : C ⥤ Center C` with `s ⋙ forget C = 𝟭 C` as monoidal functors.

A braiding `β` gives the section `CategoryTheory.Center.ofBraided C`, which sends `X` to `X` with
the half-braiding `β_ X -`. Conversely, a section `s` gives the braiding whose component at
`(X, Y)` is the half-braiding of `s.obj X` at `Y`. Under this correspondence the two naturality
conditions of a braiding are the naturality of the half-braidings and the functoriality of `s`,
the first hexagon is the monoidality of each half-braiding, and the second hexagon is the
monoidality of `s`. The section of the reverse braiding `(β_ Y X)⁻¹` is
`CategoryTheory.Center.ofBraidedRev C`.

The condition `s ⋙ forget C = 𝟭 C` is an equality, not an isomorphism, and it includes the unit
and tensor comparison maps: the composite of `s` with the forgetful functor, whose comparison maps
are identities, must have identity comparison maps. Without this a section would not be determined
by its half-braidings: changing the comparison maps of a section by a natural automorphism of the
identity functor of `C` that is not monoidal gives a different monoidal functor with the same
half-braidings. No linearity or other structure on `C` is used.

The braiding axioms for a section are checked with Mathlib's
`CategoryTheory.BraidedCategory.ofFaithful`, applied to the section itself, which is faithful
because it lies over the identity functor.

## Main declarations

* `TauCeti.CenterSection`: monoidal sections of the forgetful functor;
* `TauCeti.CenterSection.toBraidedCategory`: the braiding given by a section;
* `TauCeti.CenterSection.braided`: a section is a braided functor for the braiding it gives;
* `CategoryTheory.BraidedCategory.toCenterSection`: the section `ofBraided C` given by a
  braiding;
* `TauCeti.braidedCategoryEquivCenterSection`: the bijection between braidings on `C` and
  monoidal sections of `Center.forget C`;
* `CategoryTheory.BraidedCategory.toCenterSection_reverseBraiding_toFunctor`: the section of the
  reverse braiding is `ofBraidedRev C`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13 and 8.5:
  the centre of a monoidal category and its braiding
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §XIII.4,
  Corollary XIII.4.4: a braided category has a braided tensor functor to its centre which is a
  section of the forgetful functor
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A *monoidal section* of the forgetful functor `Center.forget C : Center C ⥤ C`: a monoidal
functor `s : C ⥤ Center C` such that `s ⋙ forget C = 𝟭 C` as monoidal functors. Since the
comparison maps of `forget C` are identities, this says that `s` lies over the identity functor
and that the underlying morphisms of its unit and tensor comparison maps are identities. -/
structure CenterSection where
  /-- The underlying functor `C ⥤ Center C` of a monoidal section. -/
  toFunctor : C ⥤ Center C
  /-- The monoidal structure of a monoidal section. -/
  [monoidal : toFunctor.Monoidal]
  /-- A monoidal section lies over the identity functor of `C`. -/
  toFunctor_comp_forget : toFunctor ⋙ Center.forget C = 𝟭 C
  /-- The unit comparison map of a monoidal section has underlying morphism the identity. -/
  ε_f : (ε toFunctor).f =
    eqToHom (show (𝟙_ (Center C)).1 = (toFunctor.obj (𝟙_ C)).1 from
      (Functor.congr_obj toFunctor_comp_forget (𝟙_ C)).symm)
  /-- The tensor comparison maps of a monoidal section have underlying morphisms the
  identities. -/
  μ_f (X Y : C) : (μ toFunctor X Y).f =
    eqToHom (show (toFunctor.obj X).1 ⊗ (toFunctor.obj Y).1 = (toFunctor.obj (X ⊗ Y)).1 from
      (congrArg₂ (· ⊗ ·) (Functor.congr_obj toFunctor_comp_forget X)
        (Functor.congr_obj toFunctor_comp_forget Y)).trans
          (Functor.congr_obj toFunctor_comp_forget (X ⊗ Y)).symm)

namespace CenterSection

attribute [instance] monoidal

attribute [simp] toFunctor_comp_forget ε_f μ_f

variable {C}

section Adapters

/-! A fact about a half-braiding read through equations of objects, proved by substituting the
equations. It adapts the equations of a section to the compatibility condition of
`BraidedCategory.ofFaithful`. -/

private theorem eqToHom_comp_braiding {A B P Q X Y : C} (a : HalfBraiding A) (hA : A = X)
    (hB : B = Y) (hP : P = X ⊗ Y) (hQ : Q = Y ⊗ X) :
    eqToHom ((congrArg₂ (· ⊗ ·) hA hB).trans hP.symm) ≫
        eqToHom hP ≫ (eqToHom hA.symm ▷ Y ≫ (a.β Y).hom ≫ Y ◁ eqToHom hA) ≫ eqToHom hQ.symm =
      (a.β B).hom ≫ eqToHom ((congrArg₂ (· ⊗ ·) hB hA).trans hQ.symm) := by
  subst hA hB hP hQ
  simp

end Adapters

variable (s : CenterSection C)

/-- The functor of a monoidal section sends each object `X` to `X` with a half-braiding. -/
@[simp]
theorem toFunctor_obj_fst (X : C) : (s.toFunctor.obj X).1 = X :=
  Functor.congr_obj s.toFunctor_comp_forget X

/-- The functor of a monoidal section sends each morphism `f` to `f`, up to the equations
`(s.toFunctor.obj X).1 = X`. -/
@[simp]
theorem toFunctor_map_f {X Y : C} (f : X ⟶ Y) :
    (s.toFunctor.map f).f =
      eqToHom (s.toFunctor_obj_fst X) ≫ f ≫ eqToHom (s.toFunctor_obj_fst Y).symm :=
  Functor.congr_hom s.toFunctor_comp_forget f

/-- The inverse unit comparison map of a monoidal section has underlying morphism the
identity. -/
@[simp]
theorem η_f : (η s.toFunctor).f =
    eqToHom (show (s.toFunctor.obj (𝟙_ C)).1 = (𝟙_ (Center C)).1 from
      s.toFunctor_obj_fst (𝟙_ C)) := by
  have h := congrArg Center.Hom.f (Functor.Monoidal.ε_η s.toFunctor)
  rw [Center.comp_f, ε_f] at h
  rw [(eqToHom_comp_iff _ _ _).1 h, Center.id_f, Category.comp_id]

/-- The inverse tensor comparison maps of a monoidal section have underlying morphisms the
identities. -/
@[simp]
theorem δ_f (X Y : C) : (δ s.toFunctor X Y).f =
    eqToHom ((s.toFunctor_obj_fst (X ⊗ Y)).trans
      (congrArg₂ (· ⊗ ·) (s.toFunctor_obj_fst X) (s.toFunctor_obj_fst Y)).symm) := by
  have h := congrArg Center.Hom.f (Functor.Monoidal.μ_δ s.toFunctor X Y)
  rw [Center.comp_f, μ_f] at h
  rw [(eqToHom_comp_iff _ _ _).1 h, Center.id_f, Category.comp_id]
  -- The two sides differ only in how the tensor product of `Center C` is unfolded.
  rfl

/-- The functor of a monoidal section is faithful, since it lies over the identity functor. -/
instance faithful : s.toFunctor.Faithful :=
  Functor.Faithful.of_comp_eq s.toFunctor_comp_forget

/-- The braiding given by a monoidal section `s`: its component at `(X, Y)` is the half-braiding
of `s.toFunctor.obj X` at `Y`, transported to `X` along `(s.toFunctor.obj X).1 = X`. -/
def braiding (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  (HalfBraiding.ofIso (eqToIso (s.toFunctor_obj_fst X).symm) (s.toFunctor.obj X).2).β Y

/-- The braiding of a monoidal section, written with the equations
`(s.toFunctor.obj X).1 = X`. -/
theorem braiding_hom (X Y : C) :
    (s.braiding X Y).hom = eqToHom (s.toFunctor_obj_fst X).symm ▷ Y ≫
      ((s.toFunctor.obj X).2.β Y).hom ≫ Y ◁ eqToHom (s.toFunctor_obj_fst X) :=
  HalfBraiding.ofIso_β_hom _ _ _

/-- The inverse of the braiding of a monoidal section, written with the equations
`(s.toFunctor.obj X).1 = X`. -/
theorem braiding_inv (X Y : C) :
    (s.braiding X Y).inv = Y ◁ eqToHom (s.toFunctor_obj_fst X).symm ≫
      ((s.toFunctor.obj X).2.β Y).inv ≫ eqToHom (s.toFunctor_obj_fst X) ▷ Y :=
  HalfBraiding.ofIso_β_inv _ _ _

/-- Two monoidal sections with the same braiding are equal. -/
@[ext]
theorem ext {s t : CenterSection C}
    (h : ∀ X Y : C, (s.braiding X Y).hom = (t.braiding X Y).hom) : s = t := by
  have hobj (X : C) : s.toFunctor.obj X = t.toFunctor.obj X :=
    Center.obj_eq_of_ofIso_β_hom_eq (s.toFunctor_obj_fst X) (t.toFunctor_obj_fst X) (h X)
  have hF : s.toFunctor = t.toFunctor := CategoryTheory.Functor.ext hobj fun X Y f ↦ by
    apply (Center.forget C).map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom (s.toFunctor_comp_forget.trans t.toFunctor_comp_forget.symm) f
  rcases s with @⟨F, mF, _, ε₁, μ₁⟩
  rcases t with @⟨G, mG, _, ε₂, μ₂⟩
  dsimp only at hF
  subst hF
  obtain rfl : mF = mG := Functor.Monoidal.toLaxMonoidal_injective F <| by
    ext
    · exact ε₁.trans ε₂.symm
    · exact (μ₁ _ _).trans (μ₂ _ _).symm
  rfl

/-- A monoidal section `s` sends the braiding of `s` to the braiding of the centre, since both
have underlying morphism the half-braiding of `s.toFunctor.obj X`. -/
theorem μ_comp_map_braiding_hom (X Y : C) :
    μ s.toFunctor X Y ≫ s.toFunctor.map (s.braiding X Y).hom =
      (β_ (s.toFunctor.obj X) (s.toFunctor.obj Y)).hom ≫ μ s.toFunctor Y X := by
  ext
  rw [Center.comp_f, Center.comp_f, μ_f, μ_f, toFunctor_map_f, braiding_hom,
    Center.braiding_hom_f']
  exact eqToHom_comp_braiding _ _ (s.toFunctor_obj_fst Y) (s.toFunctor_obj_fst (X ⊗ Y))
    (s.toFunctor_obj_fst (Y ⊗ X))

/-- The braiding on `C` given by a monoidal section `s` of `Center.forget C`. It is obtained from
`BraidedCategory.ofFaithful` applied to `s`, which is faithful since it lies over the identity
functor, using `CenterSection.μ_comp_map_braiding_hom`. -/
@[instance_reducible]
def toBraidedCategory : BraidedCategory C :=
  .ofFaithful s.toFunctor s.braiding s.μ_comp_map_braiding_hom

@[simp]
theorem toBraidedCategory_braiding (X Y : C) :
    s.toBraidedCategory.braiding X Y = s.braiding X Y :=
  (rfl)

/-- A monoidal section `s` is a braided functor from `C`, with the braiding
`s.toBraidedCategory`, to the centre. -/
@[instance_reducible]
def braided : @Functor.Braided C _ _ s.toBraidedCategory (Center C) _ _ _ s.toFunctor :=
  @Functor.Braided.mk C _ _ s.toBraidedCategory (Center C) _ _ _ s.toFunctor s.monoidal
    s.μ_comp_map_braiding_hom

/-- The monoidal structure of the braided functor `s.braided` is that of the section `s`. After
rewriting with this, the lemmas on the comparison maps of `s` apply to those of `s.braided`. -/
@[simp]
theorem braided_toMonoidal :
    @Functor.Braided.toMonoidal C _ _ s.toBraidedCategory (Center C) _ _ _ s.toFunctor s.braided =
      s.monoidal :=
  (rfl)

end CenterSection

end TauCeti

namespace CategoryTheory.BraidedCategory

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The monoidal section `Center.ofBraided C` of `Center.forget C` given by a braiding on `C`: it
sends `X` to `X` with the half-braiding `β_ X -`. -/
def toCenterSection (B : BraidedCategory C) : CenterSection C where
  toFunctor := @Center.ofBraided _ _ _ B
  toFunctor_comp_forget := by rfl
  ε_f := (eqToHom_refl _ _).symm
  μ_f _ _ := (eqToHom_refl _ _).symm

@[simp]
theorem toCenterSection_toFunctor (B : BraidedCategory C) :
    B.toCenterSection.toFunctor = Center.ofBraided C :=
  (rfl)

@[simp]
theorem toCenterSection_braiding (B : BraidedCategory C) (X Y : C) :
    B.toCenterSection.braiding X Y = B.braiding X Y := by
  ext
  rw [CenterSection.braiding_hom]
  -- The section `ofBraided C` stores `β_ X -` and lies over `X` by definition.
  change eqToHom rfl ▷ Y ≫ (β_ X Y).hom ≫ Y ◁ eqToHom rfl = _
  simp

/-- The monoidal section given by the reverse braiding `(β_ Y X)⁻¹` of a braided category is
`Center.ofBraidedRev C`, which sends `X` to `X` with the half-braiding `(β_ - X)⁻¹`. -/
theorem toCenterSection_reverseBraiding_toFunctor [BraidedCategory C] :
    (reverseBraiding C).toCenterSection.toFunctor = Center.ofBraidedRev C :=
  (rfl)

/-- The braiding given by the section of a braiding `B` is `B`. -/
@[simp]
theorem toBraidedCategory_toCenterSection (B : BraidedCategory C) :
    B.toCenterSection.toBraidedCategory = B :=
  BraidedCategory.ext fun X Y ↦ by
    rw [CenterSection.toBraidedCategory_braiding, toCenterSection_braiding B]

end CategoryTheory.BraidedCategory

namespace TauCeti

namespace CenterSection

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (s : CenterSection C)

/-- The section of the braiding given by a section `s` is `s`. -/
@[simp]
theorem toCenterSection_toBraidedCategory :
    s.toBraidedCategory.toCenterSection = s :=
  ext fun X Y ↦ by
    rw [toCenterSection_braiding s.toBraidedCategory, toBraidedCategory_braiding]

end CenterSection

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- **Braidings are monoidal sections of the centre.** For any monoidal category `C`, braidings on
`C` correspond bijectively to monoidal functors `s : C ⥤ Center C` with `s ⋙ Center.forget C = 𝟭 C`
as monoidal functors. A braiding `β` gives the section `Center.ofBraided C`, `X ↦ (X, β_ X -)`, and
a section `s` gives the braiding whose component at `(X, Y)` is the half-braiding of `s.obj X`
at `Y`. -/
def braidedCategoryEquivCenterSection : BraidedCategory C ≃ CenterSection C where
  toFun := BraidedCategory.toCenterSection
  invFun s := s.toBraidedCategory
  left_inv := BraidedCategory.toBraidedCategory_toCenterSection
  right_inv := CenterSection.toCenterSection_toBraidedCategory

@[simp]
theorem braidedCategoryEquivCenterSection_apply (B : BraidedCategory C) :
    braidedCategoryEquivCenterSection C B = B.toCenterSection :=
  (rfl)

@[simp]
theorem braidedCategoryEquivCenterSection_symm_apply (s : CenterSection C) :
    (braidedCategoryEquivCenterSection C).symm s = s.toBraidedCategory :=
  (rfl)

end TauCeti

end
