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

## Main declarations

* `CategoryTheory.Center.MonoidalSection`: monoidal sections of the forgetful functor;
* `CategoryTheory.Center.MonoidalSection.toBraidedCategory`: the braiding given by a section;
* `CategoryTheory.Center.MonoidalSection.ofBraidedCategory`: the section `ofBraided C` given by a
  braiding;
* `CategoryTheory.Center.braidedCategoryEquivMonoidalSection`: the bijection between braidings on
  `C` and monoidal sections of `Center.forget C`;
* `CategoryTheory.Center.MonoidalSection.ofBraidedCategory_reverseBraiding_toFunctor`: the section
  of the reverse braiding is `ofBraidedRev C`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13 and 8.5:
  the centre of a monoidal category and its braiding
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §XIII.4,
  Corollary XIII.4.4: a braided category has a braided tensor functor to its centre which is a
  section of the forgetful functor
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal

universe v u

namespace CategoryTheory.Center

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A *monoidal section* of the forgetful functor `Center.forget C : Center C ⥤ C`: a monoidal
functor `s : C ⥤ Center C` such that `s ⋙ forget C = 𝟭 C` as monoidal functors. Since the
comparison maps of `forget C` are identities, this says that `s` lies over the identity functor
and that the underlying morphisms of its unit and tensor comparison maps are identities. -/
structure MonoidalSection where
  /-- The underlying functor `C ⥤ Center C` of a monoidal section. -/
  toFunctor : C ⥤ Center C
  /-- The monoidal structure of a monoidal section. -/
  [monoidal : toFunctor.Monoidal]
  /-- A monoidal section lies over the identity functor of `C`. -/
  toFunctor_comp_forget : toFunctor ⋙ forget C = 𝟭 C
  /-- The unit comparison map of a monoidal section has underlying morphism the identity. -/
  ε_f : (ε toFunctor).f = eqToHom (Functor.congr_obj toFunctor_comp_forget (𝟙_ C)).symm
  /-- The tensor comparison maps of a monoidal section have underlying morphisms the
  identities. -/
  μ_f (X Y : C) : (μ toFunctor X Y).f =
    eqToHom ((congrArg₂ (· ⊗ ·) (Functor.congr_obj toFunctor_comp_forget X)
      (Functor.congr_obj toFunctor_comp_forget Y)).trans
        (Functor.congr_obj toFunctor_comp_forget (X ⊗ Y)).symm)

namespace MonoidalSection

attribute [instance] monoidal

variable {C}

section Transport

/-! The half-braiding `a` of an object `A` read on an object `X` equal to `A`, and the facts about
it used below. Each is proved by substituting the equation `A = X`. -/

variable {X A : C}

/-- A half-braiding `a` on `A`, read on an object `X` equal to `A`. -/
private def transportβ (a : HalfBraiding A) (hA : A = X) (U : C) : X ⊗ U ≅ U ⊗ X :=
  whiskerRightIso (eqToIso hA.symm) U ≪≫ a.β U ≪≫ whiskerLeftIso U (eqToIso hA)

private theorem transportβ_hom (a : HalfBraiding A) (hA : A = X) (U : C) :
    (transportβ a hA U).hom = eqToHom hA.symm ▷ U ≫ (a.β U).hom ≫ U ◁ eqToHom hA :=
  (rfl)

private theorem transportβ_rfl (a : HalfBraiding X) (U : C) : transportβ a rfl U = a.β U := by
  ext
  simp [transportβ_hom]

private theorem transportβ_ext {B : C} (a : HalfBraiding A) (b : HalfBraiding B) (hA : A = X)
    (hB : B = X) (h : ∀ U, (transportβ a hA U).hom = (transportβ b hB U).hom) :
    (⟨A, a⟩ : Center C) = ⟨B, b⟩ := by
  subst hA hB
  simp only [transportβ_hom, eqToHom_refl, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h
  have hβ : a.β = b.β := funext fun U ↦ Iso.ext (h U)
  cases a
  cases b
  cases hβ
  rfl

private theorem transportβ_naturality (a : HalfBraiding A) (hA : A = X) {U U' : C}
    (f : U ⟶ U') : X ◁ f ≫ (transportβ a hA U').hom = (transportβ a hA U).hom ≫ f ▷ X := by
  subst hA
  simp [transportβ_hom]

private theorem transportβ_naturality_left {X' A' : C} (f : X ⟶ X') (a : HalfBraiding A)
    (a' : HalfBraiding A') (hA : A = X) (hA' : A' = X') (g : A ⟶ A')
    (hg : g = eqToHom hA ≫ f ≫ eqToHom hA'.symm)
    (hcomm : ∀ U, g ▷ U ≫ (a'.β U).hom = (a.β U).hom ≫ U ◁ g) (U : C) :
    f ▷ U ≫ (transportβ a' hA' U).hom = (transportβ a hA U).hom ≫ U ◁ f := by
  subst hA hA'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  subst hg
  simpa [transportβ_hom] using hcomm U

private theorem transportβ_hexagon_forward (a : HalfBraiding A) (hA : A = X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (transportβ a hA (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (transportβ a hA Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (transportβ a hA Z).hom := by
  subst hA
  simp [transportβ_hom]

private theorem transportβ_hexagon_reverse {Y B P : C} (a : HalfBraiding A) (b : HalfBraiding B)
    (p : HalfBraiding P) (hA : A = X) (hB : B = Y) (hP : P = X ⊗ Y) (m : A ⊗ B ⟶ P)
    (hm : m = eqToHom ((congrArg₂ (· ⊗ ·) hA hB).trans hP.symm))
    (hcomm : ∀ U, m ▷ U ≫ (p.β U).hom = ((α_ A B U).hom ≫ A ◁ (b.β U).hom ≫ (α_ A U B).inv ≫
      (a.β U).hom ▷ B ≫ (α_ U A B).hom) ≫ U ◁ m)
    (Z : C) :
    (α_ X Y Z).inv ≫ (transportβ p hP Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (transportβ b hB Z).hom ≫ (α_ X Z Y).inv ≫ (transportβ a hA Z).hom ▷ Y := by
  subst hA hB hP
  simp only [eqToHom_refl] at hm
  subst hm
  have h := hcomm Z
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  simp [transportβ_hom, h]

end Transport

variable (s : MonoidalSection C)

/-- The functor of a monoidal section sends each object `X` to `X` with a half-braiding. -/
theorem toFunctor_obj_fst (X : C) : (s.toFunctor.obj X).1 = X :=
  Functor.congr_obj s.toFunctor_comp_forget X

/-- The functor of a monoidal section sends each morphism `f` to `f`, up to the equations
`(s.toFunctor.obj X).1 = X`. -/
theorem toFunctor_map_f {X Y : C} (f : X ⟶ Y) :
    (s.toFunctor.map f).f =
      eqToHom (s.toFunctor_obj_fst X) ≫ f ≫ eqToHom (s.toFunctor_obj_fst Y).symm :=
  Functor.congr_hom s.toFunctor_comp_forget f

/-- The braiding given by a monoidal section `s`: its component at `(X, Y)` is the half-braiding
of `s.toFunctor.obj X` at `Y`. -/
def braiding (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  transportβ (s.toFunctor.obj X).2 (s.toFunctor_obj_fst X) Y

/-- The braiding of a monoidal section, written with the equations
`(s.toFunctor.obj X).1 = X`. -/
theorem braiding_hom (X Y : C) :
    (s.braiding X Y).hom = eqToHom (s.toFunctor_obj_fst X).symm ▷ Y ≫
      ((s.toFunctor.obj X).2.β Y).hom ≫ Y ◁ eqToHom (s.toFunctor_obj_fst X) :=
  (rfl)

/-- Two monoidal sections with the same braiding are equal. -/
@[ext]
theorem ext {s t : MonoidalSection C}
    (h : ∀ X Y : C, (s.braiding X Y).hom = (t.braiding X Y).hom) : s = t := by
  have hobj (X : C) : s.toFunctor.obj X = t.toFunctor.obj X :=
    transportβ_ext _ _ (s.toFunctor_obj_fst X) (t.toFunctor_obj_fst X) (h X)
  have eqToHom_f {A B : Center C} (p : A = B) :
      (eqToHom p).f = eqToHom (congrArg (fun Z : Center C ↦ Z.1) p) := by
    subst p
    rfl
  have hF : s.toFunctor = t.toFunctor := Functor.ext hobj fun X Y f ↦ by
    ext
    rw [comp_f, comp_f, eqToHom_f, eqToHom_f, toFunctor_map_f, toFunctor_map_f]
    simp
  rcases s with @⟨F, mF, _, ε₁, μ₁⟩
  rcases t with @⟨G, mG, _, ε₂, μ₂⟩
  dsimp only at hF
  subst hF
  obtain rfl : mF = mG := Functor.Monoidal.toLaxMonoidal_injective F <| by
    ext
    · exact ε₁.trans ε₂.symm
    · exact (μ₁ _ _).trans (μ₂ _ _).symm
  rfl

/-- The braiding on `C` given by a monoidal section of `Center.forget C`. Its naturality comes from
the naturality of the half-braidings and the functoriality of the section, its first hexagon from
the monoidality of each half-braiding, and its second hexagon from the monoidality of the
section. -/
@[instance_reducible]
def toBraidedCategory : BraidedCategory C where
  braiding := s.braiding
  braiding_naturality_right X _ _ f :=
    transportβ_naturality _ (s.toFunctor_obj_fst X) f
  braiding_naturality_left f U :=
    transportβ_naturality_left f _ _ (s.toFunctor_obj_fst _) (s.toFunctor_obj_fst _)
      (s.toFunctor.map f).f (s.toFunctor_map_f f) (s.toFunctor.map f).comm U
  hexagon_forward X Y Z :=
    transportβ_hexagon_forward _ (s.toFunctor_obj_fst X) Y Z
  hexagon_reverse X Y Z :=
    transportβ_hexagon_reverse _ _ _ (s.toFunctor_obj_fst X) (s.toFunctor_obj_fst Y)
      (s.toFunctor_obj_fst (X ⊗ Y)) (μ s.toFunctor X Y).f (s.μ_f X Y) (μ s.toFunctor X Y).comm Z

@[simp]
theorem toBraidedCategory_braiding (X Y : C) :
    s.toBraidedCategory.braiding X Y = s.braiding X Y :=
  (rfl)

/-- The monoidal section `Center.ofBraided C` of `Center.forget C` given by a braiding on `C`: it
sends `X` to `X` with the half-braiding `β_ X -`. -/
def ofBraidedCategory (B : BraidedCategory C) : MonoidalSection C where
  toFunctor := @ofBraided _ _ _ B
  toFunctor_comp_forget := by rfl
  ε_f := (eqToHom_refl _ _).symm
  μ_f _ _ := (eqToHom_refl _ _).symm

@[simp]
theorem ofBraidedCategory_toFunctor (B : BraidedCategory C) :
    (ofBraidedCategory B).toFunctor = ofBraided C :=
  (rfl)

@[simp]
theorem ofBraidedCategory_braiding [B : BraidedCategory C] (X Y : C) :
    (ofBraidedCategory B).braiding X Y = β_ X Y :=
  transportβ_rfl _ Y

/-- The monoidal section given by the reverse braiding `(β_ Y X)⁻¹` of a braided category is
`Center.ofBraidedRev C`, which sends `X` to `X` with the half-braiding `(β_ - X)⁻¹`. -/
theorem ofBraidedCategory_reverseBraiding_toFunctor [BraidedCategory C] :
    (ofBraidedCategory (reverseBraiding C)).toFunctor = ofBraidedRev C :=
  (rfl)

/-- The braiding given by the section of a braiding `B` is `B`. -/
@[simp]
theorem toBraidedCategory_ofBraidedCategory (B : BraidedCategory C) :
    (ofBraidedCategory B).toBraidedCategory = B :=
  BraidedCategory.ext fun X Y ↦ by
    rw [toBraidedCategory_braiding, @ofBraidedCategory_braiding _ _ _ B]

/-- The section of the braiding given by a section `s` is `s`. -/
@[simp]
theorem ofBraidedCategory_toBraidedCategory :
    ofBraidedCategory s.toBraidedCategory = s :=
  ext fun X Y ↦ by
    rw [@ofBraidedCategory_braiding _ _ _ s.toBraidedCategory, toBraidedCategory_braiding]

end MonoidalSection

/-- **Braidings are monoidal sections of the centre.** For any monoidal category `C`, braidings on
`C` correspond bijectively to monoidal functors `s : C ⥤ Center C` with `s ⋙ Center.forget C = 𝟭 C`
as monoidal functors. A braiding `β` gives the section `Center.ofBraided C`, `X ↦ (X, β_ X -)`, and
a section `s` gives the braiding whose component at `(X, Y)` is the half-braiding of `s.obj X`
at `Y`. -/
def braidedCategoryEquivMonoidalSection : BraidedCategory C ≃ MonoidalSection C where
  toFun := MonoidalSection.ofBraidedCategory
  invFun s := s.toBraidedCategory
  left_inv := MonoidalSection.toBraidedCategory_ofBraidedCategory
  right_inv := MonoidalSection.ofBraidedCategory_toBraidedCategory

@[simp]
theorem braidedCategoryEquivMonoidalSection_apply (B : BraidedCategory C) :
    braidedCategoryEquivMonoidalSection C B = MonoidalSection.ofBraidedCategory B :=
  (rfl)

@[simp]
theorem braidedCategoryEquivMonoidalSection_symm_apply (s : MonoidalSection C) :
    (braidedCategoryEquivMonoidalSection C).symm s = s.toBraidedCategory :=
  (rfl)

end CategoryTheory.Center

end
