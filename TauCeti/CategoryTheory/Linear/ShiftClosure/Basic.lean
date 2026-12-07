/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Grading

/-!
# Formal shifts in internally graded linear categories

`TauCeti.GradedShiftClosure G` adjoins objects `X{a}` to a category with morphism grading `G`.
Its morphisms are the degree-zero part of the shifted full morphism modules:

`Hom⁰(X{a}, Y{b}) = Hom^(a-b)(X, Y)`.

The full morphism module is regraded by
`Hom^d(X{a}, Y{b}) = Hom^(d+a-b)(X, Y)`. Composition is the original composition,
with no sign. This is the internal-grading convention `(M{a})_d = M_(d-a)`.
The inclusion of the original degree-zero category is fully faithful. Its composite with
forgetting formal shifts is the original inclusion into the category of all morphisms.

The full-module grading retains any compatible graded coefficient action; selecting degree zero
retains only the degree-zero scalars. Formal shifts do not require boundedness or finite
homogeneous bases.
-/

public section

namespace TauCeti

open CategoryTheory

universe v u w

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A formally shifted object `X{a}`. The category structure selects degree-zero morphisms
in the shifted full morphism module. -/
@[ext]
structure GradedShiftClosure (G : HomGrading k C) where
  /-- The underlying object `X`. -/
  obj : C
  /-- The internal grading shift `a`. -/
  shift : ℤ

namespace GradedShiftClosure

variable (G : HomGrading k C)

/-- The full morphism module from `X{a}` to `Y{b}`, regraded so that its degree-`d` part is
the original degree-`(d+a-b)` part. -/
def homGrading (X Y : GradedShiftClosure G) : InternalGrading k (X.obj ⟶ Y.obj) ℤ :=
  (G.hom X.obj Y.obj).shift (X.shift - Y.shift)

/-- The shift convention on the full morphism module. -/
@[simp] theorem homGrading_piece (X Y : GradedShiftClosure G) (d : ℤ) :
    (homGrading G X Y).piece d = (G.hom X.obj Y.obj).piece (d + X.shift - Y.shift) := by
  simp [homGrading, sub_eq_add_neg, add_assoc]

/-- The original composition adds degrees in the shifted full morphism modules. -/
theorem comp_mem {X Y Z : GradedShiftClosure G} {p q : ℤ}
    {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}
    (hf : f ∈ (homGrading G X Y).piece p) (hg : g ∈ (homGrading G Y Z).piece q) :
    f ≫ g ∈ (homGrading G X Z).piece (p + q) := by
  simp only [homGrading_piece] at hf hg ⊢
  convert G.comp_mem hf hg using 1; congr 1; omega

instance : Category (GradedShiftClosure G) where
  Hom X Y := (G.hom X.obj Y.obj).piece (X.shift - Y.shift)
  id X := ⟨𝟙 X.obj, by simpa using G.id_mem X.obj⟩
  comp {X Y Z} f g := ⟨f.val ≫ g.val, by
    convert G.comp_mem f.property g.property using 1; congr 1; omega⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Composition retains the original underlying morphism, with no sign. -/
@[simp] theorem val_comp {X Y Z : GradedShiftClosure G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := (rfl)

@[simp] theorem val_id (X : GradedShiftClosure G) : (𝟙 X : X ⟶ X).val = 𝟙 X.obj := (rfl)

/-- Transport of shifted objects retains just the transport of their underlying objects. -/
@[simp] theorem val_eqToHom {X Y : GradedShiftClosure G} (h : X = Y) :
    (eqToHom h).val = eqToHom (congrArg GradedShiftClosure.obj h) := by
  subst h
  rfl

instance : Preadditive (GradedShiftClosure G) where
  homGroup X Y := inferInstanceAs
    (AddCommGroup ((G.hom X.obj Y.obj).piece (X.shift - Y.shift)))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

instance : Linear k (GradedShiftClosure G) where
  homModule X Y := inferInstanceAs
    (Module k ((G.hom X.obj Y.obj).piece (X.shift - Y.shift)))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

/-- The underlying sum is addition in the full morphism module. -/
@[simp] theorem val_add {X Y : GradedShiftClosure G} (f g : X ⟶ Y) :
    (f + g).val = f.val + g.val := (rfl)

/-- Scalar multiplication in the degree-zero category uses the original degree-zero scalars. -/
@[simp] theorem val_smul {X Y : GradedShiftClosure G} (r : k) (f : X ⟶ Y) :
    (r • f).val = r • f.val := (rfl)

/-- Forget formal shifts and retain the underlying, possibly nonzero-degree morphism. -/
@[expose, implicit_reducible] def forget : GradedShiftClosure G ⥤ C where
  obj X := X.obj
  map f := f.val

@[simp] theorem forget_obj (X : GradedShiftClosure G) : (forget G).obj X = X.obj := (rfl)

@[simp] theorem forget_map {X Y : GradedShiftClosure G} (f : X ⟶ Y) :
    (forget G).map f = f.val := (rfl)

instance : (forget G).Faithful where
  map_injective h := Subtype.ext (by simpa [forget] using h)

instance : (forget G).Additive where
  map_add := rfl

instance : (forget G).Linear k where
  map_smul _ _ := rfl

/-- Degree-zero morphisms between shifted objects are exactly the specified original
homogeneous piece. -/
def homEquiv (X Y : GradedShiftClosure G) :
    (X ⟶ Y) ≃ₗ[k] (G.hom X.obj Y.obj).piece (X.shift - Y.shift) :=
  LinearEquiv.refl k _

@[simp] theorem homEquiv_apply_val {X Y : GradedShiftClosure G} (f : X ⟶ Y) :
    (homEquiv G X Y f).val = f.val := (rfl)

@[simp] theorem homEquiv_symm_apply_val {X Y : GradedShiftClosure G}
    (f : (G.hom X.obj Y.obj).piece (X.shift - Y.shift)) :
    ((homEquiv G X Y).symm f).val = f.val := (rfl)

/-- An underlying isomorphism whose maps have the prescribed opposite degrees gives an
isomorphism of formally shifted objects. -/
def isoMk {X Y : GradedShiftClosure G} (e : X.obj ≅ Y.obj)
    (he : e.hom ∈ (G.hom X.obj Y.obj).piece (X.shift - Y.shift))
    (he' : e.inv ∈ (G.hom Y.obj X.obj).piece (Y.shift - X.shift)) : X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, he'⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

@[simp] theorem isoMk_hom_val {X Y : GradedShiftClosure G} (e : X.obj ≅ Y.obj) (he he') :
    (isoMk G e he he').hom.val = e.hom := (rfl)

@[simp] theorem isoMk_inv_val {X Y : GradedShiftClosure G} (e : X.obj ≅ Y.obj) (he he') :
    (isoMk G e he he').inv.val = e.inv := (rfl)

/-- Place the degree-zero category at shift zero. -/
@[expose, implicit_reducible] def inclusion : G.DegreeZero ⥤ GradedShiftClosure G where
  obj X := ⟨X.obj, 0⟩
  map f := ⟨f.val, f.property⟩

@[simp] theorem inclusion_obj (X : G.DegreeZero) :
    (inclusion G).obj X = ⟨X.obj, 0⟩ := (rfl)

@[simp] theorem inclusion_map_val {X Y : G.DegreeZero} (f : X ⟶ Y) :
    ((inclusion G).map f).val = f.val := (rfl)

instance : (inclusion G).Faithful where
  map_injective h := Subtype.ext (congrArg Subtype.val h)

instance : (inclusion G).Full where
  map_surjective f := by
    dsimp [inclusion] at f
    exact ⟨⟨f.val, f.property⟩, rfl⟩

instance : (inclusion G).Additive where
  map_add := rfl

instance : (inclusion G).Linear k where
  map_smul _ _ := rfl

/-- Forgetting a zero formal shift recovers the original degree-zero inclusion. -/
theorem inclusion_comp_forget : inclusion G ⋙ forget G = G.forget := (rfl)

section Coefficients

variable {A : Type*} [Semiring A] [Module k A] [Linear A C]
  (𝒜 : ℤ → Submodule k A)
  [∀ X Y : C, SetLike.GradedSMul 𝒜 (G.hom X Y).piece]

/-- Graded coefficients still act on the full shifted morphism modules. A coefficient of
degree `r` raises the morphism degree by `r`. -/
instance gradedSMul_homGrading (X Y : GradedShiftClosure G) :
    SetLike.GradedSMul 𝒜 (homGrading G X Y).piece where
  smul_mem {i j} a f ha hf := by
    simp only [homGrading_piece, vadd_eq_add] at hf ⊢
    convert SetLike.GradedSMul.smul_mem (A := 𝒜) ha hf using 1
    congr 1
    simp only [vadd_eq_add]
    omega

end Coefficients

end GradedShiftClosure
end TauCeti
