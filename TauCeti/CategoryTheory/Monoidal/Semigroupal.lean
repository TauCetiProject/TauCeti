/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Semigroupal structures and the idempotent coherence theorem

A *semigroupal structure* on a category `C` (`TauCeti.SemigroupalStructure C`) is a unit-free
tensor category structure: a tensor product of objects and of pairs of morphisms that preserves
identities and composition, together with an associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` that is
natural in all three variables and satisfies the pentagon identity. No unit object, unitor or
symmetry is part of the data.

Every monoidal category forgets to a semigroupal structure
(`TauCeti.SemigroupalStructure.ofMonoidalCategory`). A semigroupal structure on `C` induces one on
`Cᵒᵖ`, with the inverse associator (`TauCeti.SemigroupalStructure.op`); along a fully faithful
functor `F : D ⥤ C`, given isomorphisms `F (X ⊗ Y) ≅ F X ⊗ F Y`
(`TauCeti.SemigroupalStructure.induced`); and along an equivalence `C ≌ D`
(`TauCeti.SemigroupalStructure.transport`). None of these constructions needs a unit; the last two
follow the unit-free part of Mathlib's `CategoryTheory.Monoidal.induced` and
`CategoryTheory.Monoidal.transport`.

The main result is the *idempotent coherence theorem*
(`TauCeti.SemigroupalStructure.eq_id_of_defect`). Let `θ : P ⊗ P ≅ P` be an invertible
multiplication on an object `P`, and let `a : P ⟶ P` be its *associativity defect*, the
endomorphism with `(θ ⊗ 𝟙) ≫ θ ≫ a = α ≫ (𝟙 ⊗ θ) ≫ θ`. If `θ` intertwines `a` on both sides,
`(a ⊗ 𝟙) ≫ θ = θ ≫ a = (𝟙 ⊗ a) ≫ θ`, then `a = 𝟙`, so `θ` is associative. The pentagon is what
forces this: after composing with the fourfold product `P ⊗ P ⊗ P ⊗ P ⟶ P`, its two sides become
`a ≫ a ≫ a` and `a ≫ a`. The intertwining hypotheses cannot be dropped: an arbitrary invertible
multiplication need not be associative, for instance Cantor pairing `ℕ × ℕ ≃ ℕ` in the category
of types.

The dual form (`TauCeti.SemigroupalStructure.eq_id_of_codefect`) treats an invertible
comultiplication `δ : P ≅ P ⊗ P`; it is the theorem applied in `Cᵒᵖ`.

The theorem is a tool for constructing associators: when an idempotent object is known to be
associative only up to an automorphism, it shows that the automorphism is trivial. It applies in
the absence of a unit, before any monoidal structure is available.

## References

* Shamgar Gurevich and Ronny Hadani, *The categorical Weil representation*, arXiv:1108.0351
  (2011), Theorem 3.1.2 and Appendix A.
* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, proof of Claim 3.58, which applies the theorem to an
  invertible comultiplication.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory Opposite

universe v u

/-- A *semigroupal structure* on a category `C`, also called a unit-free tensor category
structure: a tensor product of objects and morphisms preserving identities and composition, with
an associator natural in all three variables and satisfying the pentagon identity. Unlike
`CategoryTheory.MonoidalCategory`, there is no unit object and no unitor. -/
structure SemigroupalStructure (C : Type u) [Category.{v} C] where
  /-- The tensor product of two objects. -/
  tensorObj : C → C → C
  /-- The tensor product of two morphisms. -/
  tensorHom {X₁ Y₁ X₂ Y₂ : C} : (X₁ ⟶ Y₁) → (X₂ ⟶ Y₂) → (tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂)
  /-- The tensor product of two identities is an identity. -/
  id_tensorHom_id (X₁ X₂ : C) : tensorHom (𝟙 X₁) (𝟙 X₂) = 𝟙 (tensorObj X₁ X₂) := by cat_disch
  /-- The tensor product of morphisms is compatible with composition. -/
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
      (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
      tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by cat_disch
  /-- The associator `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`. -/
  associator (X Y Z : C) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z)
  /-- The associator is natural in all three variables. -/
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
      tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator Y₁ Y₂ Y₃).hom =
        (associator X₁ X₂ X₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by cat_disch
  /-- The pentagon identity. -/
  pentagon (W X Y Z : C) :
      tensorHom (associator W X Y).hom (𝟙 Z) ≫ (associator W (tensorObj X Y) Z).hom ≫
          tensorHom (𝟙 W) (associator X Y Z).hom =
        (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
    cat_disch

namespace SemigroupalStructure

attribute [simp] id_tensorHom_id
attribute [reassoc (attr := simp)] tensorHom_comp_tensorHom
attribute [reassoc] associator_naturality pentagon

open MonoidalCategory in
/-- The semigroupal structure underlying a monoidal category, forgetting the unit and the
unitors. -/
@[simps]
def ofMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    SemigroupalStructure C where
  tensorObj X Y := X ⊗ Y
  tensorHom f g := f ⊗ₘ g
  associator := MonoidalCategory.associator
  associator_naturality := MonoidalCategory.associator_naturality
  pentagon W X Y Z := by simp

variable {C : Type u} [Category.{v} C] (T : SemigroupalStructure C)

/-- The tensor product of two isomorphisms. -/
@[simps]
def tensorIso {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ≅ Y₁) (g : X₂ ≅ Y₂) :
    T.tensorObj X₁ X₂ ≅ T.tensorObj Y₁ Y₂ where
  hom := T.tensorHom f.hom g.hom
  inv := T.tensorHom f.inv g.inv

instance isIso_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsIso f] [IsIso g] :
    IsIso (T.tensorHom f g) :=
  (T.tensorIso (asIso f) (asIso g)).isIso_hom

/-- The pentagon identity for the inverse associator. -/
@[reassoc]
theorem pentagon_inv (W X Y Z : C) :
    T.tensorHom (𝟙 W) (T.associator X Y Z).inv ≫ (T.associator W (T.tensorObj X Y) Z).inv ≫
        T.tensorHom (T.associator W X Y).inv (𝟙 Z) =
      (T.associator W X (T.tensorObj Y Z)).inv ≫ (T.associator (T.tensorObj W X) Y Z).inv := by
  have := congrArg Iso.inv <| Iso.ext (α := T.tensorIso (T.associator W X Y) (Iso.refl Z) ≪≫
    T.associator W (T.tensorObj X Y) Z ≪≫ T.tensorIso (Iso.refl W) (T.associator X Y Z))
    (β := T.associator (T.tensorObj W X) Y Z ≪≫ T.associator W X (T.tensorObj Y Z))
    (by simpa using T.pentagon W X Y Z)
  simpa using this

/-- The semigroupal structure on the opposite category: the tensor product of `X` and `Y` is the
opposite of `X.unop ⊗ Y.unop`, and the associator is the opposite of the inverse associator. -/
-- Reducible, so that the tensor products of `T.op` unfold to opposites of objects of `C` when
-- morphisms between them are compared through `Quiver.Hom.unop`.
@[simps]
protected abbrev op : SemigroupalStructure Cᵒᵖ where
  tensorObj X Y := op (T.tensorObj X.unop Y.unop)
  tensorHom f g := (T.tensorHom f.unop g.unop).op
  id_tensorHom_id X Y := by simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Quiver.Hom.unop_inj (by simp)
  associator X Y Z := (T.associator X.unop Y.unop Z.unop).symm.op
  associator_naturality f₁ f₂ f₃ := Quiver.Hom.unop_inj <| by
    simp [Iso.inv_comp_eq, ← T.associator_naturality_assoc]
  pentagon W X Y Z := Quiver.Hom.unop_inj <| by
    simpa using T.pentagon_inv W.unop X.unop Y.unop Z.unop

section Induced

/-- Splitting a tensor product whose first factor is a composite. -/
private theorem tensorHom_comp_left {X₁ Y₁ Z₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : Y₁ ⟶ Z₁)
    (h : X₂ ⟶ Y₂) : T.tensorHom (f ≫ g) h = T.tensorHom f (𝟙 X₂) ≫ T.tensorHom g h := by
  simp

/-- Splitting a tensor product whose second factor is a composite. -/
private theorem tensorHom_comp_right {X₁ Y₁ X₂ Y₂ Z₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : Y₂ ⟶ Z₂) : T.tensorHom f (g ≫ h) = T.tensorHom f g ≫ T.tensorHom (𝟙 Y₁) h := by
  simp

universe v' u'

variable {D : Type u'} [Category.{v'} D] {F : D ⥤ C} (hF : F.FullyFaithful)
  (tensorObj : D → D → D) (μ : ∀ X Y, F.obj (tensorObj X Y) ≅ T.tensorObj (F.obj X) (F.obj Y))

/-- The semigroupal structure induced along a fully faithful functor `F : D ⥤ C`, given a tensor
product of objects of `D` and isomorphisms `μ X Y : F (X ⊗ Y) ≅ F X ⊗ F Y`. The tensor product
of morphisms and the associator of `D` are the unique ones that `F` sends to their conjugates by
`μ` (`TauCeti.SemigroupalStructure.map_induced_tensorHom`,
`TauCeti.SemigroupalStructure.map_induced_associator_hom`). -/
def induced : SemigroupalStructure D where
  tensorObj := tensorObj
  tensorHom f g := hF.preimage ((μ _ _).hom ≫ T.tensorHom (F.map f) (F.map g) ≫ (μ _ _).inv)
  id_tensorHom_id X Y := hF.map_injective (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hF.map_injective (by simp)
  associator X Y Z := hF.preimageIso (μ _ _ ≪≫ T.tensorIso (μ X Y) (Iso.refl _) ≪≫
    T.associator _ _ _ ≪≫ T.tensorIso (Iso.refl _) (μ Y Z).symm ≪≫ (μ _ _).symm)
  associator_naturality f₁ f₂ f₃ := hF.map_injective (by
    simp only [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.preimageIso_hom,
      Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp, Iso.cancel_iso_hom_left]
    rw [tensorHom_comp_left, Category.assoc, T.associator_naturality_assoc]
    simp)
  pentagon W X Y Z := hF.map_injective (by
    simp only [Functor.FullyFaithful.preimageIso_hom, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      Iso.symm_hom, Functor.FullyFaithful.map_preimage, Functor.map_id, Functor.map_comp,
      Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Iso.inv_hom_id, Category.id_comp, Iso.cancel_iso_hom_left]
    -- Moving the `μ`s through the associators by naturality, both sides become
    -- `(μ ⊗ 𝟙) ≫ ((μ ⊗ 𝟙) ⊗ 𝟙)`, then a side of the pentagon in `C`, then
    -- `(𝟙 ⊗ (𝟙 ⊗ μ⁻¹)) ≫ (𝟙 ⊗ μ⁻¹) ≫ μ⁻¹`.
    rw [tensorHom_comp_left, tensorHom_comp_left, tensorHom_comp_left, tensorHom_comp_right,
      tensorHom_comp_right, tensorHom_comp_right]
    simp only [Category.assoc]
    rw [T.associator_naturality_assoc (𝟙 _) (μ X Y).inv (𝟙 _),
      T.tensorHom_comp_tensorHom_assoc (𝟙 (F.obj W)) (T.tensorHom (μ X Y).inv (𝟙 (F.obj Z)))]
    simp only [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
    have : T.tensorHom (μ W X).hom (μ Y Z).inv =
        T.tensorHom (μ W X).hom (T.tensorHom (𝟙 (F.obj Y)) (𝟙 (F.obj Z))) ≫
          T.tensorHom (T.tensorHom (𝟙 (F.obj W)) (𝟙 (F.obj X))) (μ Y Z).inv := by
      simp
    rw [this, Category.assoc, ← T.associator_naturality_assoc,
      T.associator_naturality_assoc (𝟙 (F.obj W)) (𝟙 (F.obj X)) (μ Y Z).inv, T.pentagon_assoc])

@[simp]
theorem induced_tensorObj (X Y : D) : (T.induced hF tensorObj μ).tensorObj X Y = tensorObj X Y :=
  rfl

@[simp]
theorem map_induced_tensorHom {X₁ Y₁ X₂ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    F.map ((T.induced hF tensorObj μ).tensorHom f g) =
      (μ X₁ X₂).hom ≫ T.tensorHom (F.map f) (F.map g) ≫ (μ Y₁ Y₂).inv := by
  simp [induced]

@[simp]
theorem map_induced_associator_hom (X Y Z : D) :
    F.map ((T.induced hF tensorObj μ).associator X Y Z).hom =
      (μ (tensorObj X Y) Z).hom ≫ T.tensorHom (μ X Y).hom (𝟙 (F.obj Z)) ≫
        (T.associator (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
          T.tensorHom (𝟙 (F.obj X)) (μ Y Z).inv ≫ (μ X (tensorObj Y Z)).inv := by
  simp [induced]

/-- The semigroupal structure transported along an equivalence `e : C ≌ D`: the tensor product of
`X` and `Y` is `e.functor.obj (e.inverse.obj X ⊗ e.inverse.obj Y)`. -/
def transport (e : C ≌ D) : SemigroupalStructure D :=
  T.induced e.fullyFaithfulInverse
    (fun X Y ↦ e.functor.obj (T.tensorObj (e.inverse.obj X) (e.inverse.obj Y)))
    (fun _ _ ↦ (e.unitIso.app _).symm)

@[simp]
theorem transport_tensorObj (e : C ≌ D) (X Y : D) :
    (T.transport e).tensorObj X Y =
      e.functor.obj (T.tensorObj (e.inverse.obj X) (e.inverse.obj Y)) :=
  rfl

@[simp]
theorem transport_tensorHom (e : C ≌ D) {X₁ Y₁ X₂ Y₂ : D} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (T.transport e).tensorHom f g =
      e.functor.map (T.tensorHom (e.inverse.map f) (e.inverse.map g)) :=
  e.inverse.map_injective (by dsimp only [transport]; rw [map_induced_tensorHom]; simp)

@[simp]
theorem transport_associator_hom (e : C ≌ D) (X Y Z : D) :
    ((T.transport e).associator X Y Z).hom = e.functor.map
      (T.tensorHom (e.unitInv.app (T.tensorObj (e.inverse.obj X) (e.inverse.obj Y)))
          (𝟙 (e.inverse.obj Z)) ≫
        (T.associator (e.inverse.obj X) (e.inverse.obj Y) (e.inverse.obj Z)).hom ≫
          T.tensorHom (𝟙 (e.inverse.obj X))
            (e.unit.app (T.tensorObj (e.inverse.obj Y) (e.inverse.obj Z)))) :=
  e.inverse.map_injective (by dsimp only [transport]; rw [map_induced_associator_hom]; simp)

end Induced

section IdempotentCoherence

variable {P : C}

/-- The **idempotent coherence theorem**. Let `θ : P ⊗ P ≅ P` be an invertible multiplication and
`a : P ⟶ P` its associativity defect, `(θ ⊗ 𝟙) ≫ θ ≫ a = α ≫ (𝟙 ⊗ θ) ≫ θ`. If `θ` intertwines `a`
on the left and on the right, `(a ⊗ 𝟙) ≫ θ = θ ≫ a = (𝟙 ⊗ a) ≫ θ`, then `a` is the identity, so
`θ` is associative.

This is Theorem 3.1.2 of Gurevich and Hadani, *The categorical Weil representation*. -/
theorem eq_id_of_defect (θ : T.tensorObj P P ≅ P) (a : P ⟶ P)
    (h : T.tensorHom θ.hom (𝟙 P) ≫ θ.hom ≫ a =
      (T.associator P P P).hom ≫ T.tensorHom (𝟙 P) θ.hom ≫ θ.hom)
    (hl : T.tensorHom a (𝟙 P) ≫ θ.hom = θ.hom ≫ a)
    (hr : T.tensorHom (𝟙 P) a ≫ θ.hom = θ.hom ≫ a) :
    a = 𝟙 P := by
  set m := θ.hom
  -- The five products `P⁴ ⟶ P` attached to the five bracketings, linked by the pentagon edges.
  have e₁ : (T.associator (T.tensorObj P P) P P).hom ≫ T.tensorHom m m ≫ m =
      T.tensorHom (T.tensorHom m (𝟙 P)) (𝟙 P) ≫ T.tensorHom m (𝟙 P) ≫ m ≫ a := by
    have : T.tensorHom m m = T.tensorHom m (T.tensorHom (𝟙 P) (𝟙 P)) ≫ T.tensorHom (𝟙 P) m := by
      simp
    rw [this, Category.assoc, ← T.associator_naturality_assoc, ← h]
  have e₂ : (T.associator P P (T.tensorObj P P)).hom ≫ T.tensorHom (𝟙 P) (T.tensorHom (𝟙 P) m) ≫
      T.tensorHom (𝟙 P) m ≫ m = T.tensorHom m m ≫ m ≫ a := by
    rw [← T.associator_naturality_assoc, ← h]
    simp
  have e₃ : T.tensorHom (T.associator P P P).hom (𝟙 P) ≫ T.tensorHom (T.tensorHom (𝟙 P) m) (𝟙 P) ≫
      T.tensorHom m (𝟙 P) ≫ m =
      T.tensorHom (T.tensorHom m (𝟙 P)) (𝟙 P) ≫ T.tensorHom m (𝟙 P) ≫ m ≫ a := by
    rw [← hl]
    simp [h]
  have e₄ : (T.associator P (T.tensorObj P P) P).hom ≫ T.tensorHom (𝟙 P) (T.tensorHom m (𝟙 P)) ≫
      T.tensorHom (𝟙 P) m ≫ m =
      T.tensorHom (T.tensorHom (𝟙 P) m) (𝟙 P) ≫ T.tensorHom m (𝟙 P) ≫ m ≫ a := by
    rw [← T.associator_naturality_assoc, ← h]
  have e₅ : T.tensorHom (𝟙 P) (T.associator P P P).hom ≫ T.tensorHom (𝟙 P) (T.tensorHom (𝟙 P) m) ≫
      T.tensorHom (𝟙 P) m ≫ m =
      T.tensorHom (𝟙 P) (T.tensorHom m (𝟙 P)) ≫ T.tensorHom (𝟙 P) m ≫ m ≫ a := by
    rw [← hr]
    simp [h]
  -- Composing the pentagon with the fourfold product gives `a ≫ a ≫ a = a ≫ a` after it.
  have key : T.tensorHom (T.tensorHom m (𝟙 P)) (𝟙 P) ≫ T.tensorHom m (𝟙 P) ≫ m ≫ a ≫ a ≫ a =
      T.tensorHom (T.tensorHom m (𝟙 P)) (𝟙 P) ≫ T.tensorHom m (𝟙 P) ≫ m ≫ a ≫ a := by
    calc _ = T.tensorHom (T.associator P P P).hom (𝟙 P) ≫
          (T.associator P (T.tensorObj P P) P).hom ≫ T.tensorHom (𝟙 P) (T.associator P P P).hom ≫
          T.tensorHom (𝟙 P) (T.tensorHom (𝟙 P) m) ≫ T.tensorHom (𝟙 P) m ≫ m := by
          rw [e₅, reassoc_of% e₄, reassoc_of% e₃]
      _ = (T.associator (T.tensorObj P P) P P).hom ≫ (T.associator P P (T.tensorObj P P)).hom ≫
          T.tensorHom (𝟙 P) (T.tensorHom (𝟙 P) m) ≫ T.tensorHom (𝟙 P) m ≫ m := by
          rw [T.pentagon_assoc]
      _ = _ := by rw [e₂, reassoc_of% e₁]
  have : IsIso a := by
    have : a = inv (T.tensorHom m (𝟙 P) ≫ m) ≫ (T.associator P P P).hom ≫
        T.tensorHom (𝟙 P) m ≫ m := by
      rw [IsIso.eq_inv_comp]
      simpa using h
    rw [this]
    infer_instance
  simp only [cancel_epi] at key
  rw [← cancel_epi a, key, Category.comp_id]

/-- The **idempotent coherence theorem** for an invertible comultiplication. Let
`δ : P ≅ P ⊗ P` be an invertible comultiplication and `b : P ⟶ P` its coassociativity defect,
`b ≫ δ ≫ (δ ⊗ 𝟙) ≫ α = δ ≫ (𝟙 ⊗ δ)`. If `δ` intertwines `b` on the left and on the right,
`δ ≫ (b ⊗ 𝟙) = b ≫ δ = δ ≫ (𝟙 ⊗ b)`, then `b` is the identity, so `δ` is coassociative.

This is `TauCeti.SemigroupalStructure.eq_id_of_defect` in the opposite category. -/
theorem eq_id_of_codefect (δ : P ≅ T.tensorObj P P) (b : P ⟶ P)
    (h : b ≫ δ.hom ≫ T.tensorHom δ.hom (𝟙 P) ≫ (T.associator P P P).hom =
      δ.hom ≫ T.tensorHom (𝟙 P) δ.hom)
    (hl : δ.hom ≫ T.tensorHom b (𝟙 P) = b ≫ δ.hom)
    (hr : δ.hom ≫ T.tensorHom (𝟙 P) b = b ≫ δ.hom) :
    b = 𝟙 P := by
  refine Quiver.Hom.op_inj (T.op.eq_id_of_defect (P := op P) δ.op b.op ?_ ?_ ?_) <;>
    apply Quiver.Hom.unop_inj
  · simp [← h]
  · simpa using hl
  · simpa using hr

end IdempotentCoherence

end SemigroupalStructure

end TauCeti
