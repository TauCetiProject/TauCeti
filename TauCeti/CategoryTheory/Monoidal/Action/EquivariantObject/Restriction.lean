/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic

/-!
# Restriction of equivariant objects along a homomorphism

Let a monoid `H` act on a category `C`, and let `φ : K →* H` be a homomorphism of monoids. Then `K`
acts on `C` through `φ`, and an `H`-equivariant object is `K`-equivariant with the isomorphisms
`φ(k) ⊙ₗ X ≅ X`.

## Main definitions

* `MonoidHom.restrictEquivariantObject`: the functor from `H`-equivariant objects to `K`-equivariant
  objects. It is faithful, and it is full if `φ` is surjective.
-/

public section

namespace MonoidHom

open TauCeti EquivariantObject CategoryTheory MonoidalCategory MonoidalLeftAction Functor

variable {K H : Type*} [Monoid K] [Monoid H] (φ : K →* H) (C : Type*) [Category* C]
  [MonoidalLeftAction (Discrete H) C]

/-- **Restriction of equivariant objects** along a homomorphism `φ : K →* H`. The underlying object
does not change, and `k` acts by the isomorphism of `φ k`. -/
-- Expose the functor so that its object and map formulas reduce by definition.
@[expose]
def restrictEquivariantObject :
    letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
    EquivariantObject H C ⥤ EquivariantObject K C :=
  letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
  { obj X :=
      { obj := X.obj
        iso k := X.iso ((Discrete.monoidalFunctor φ).obj k)
        iso_tensor k k' := by
          let G := Discrete.monoidalFunctor φ
          have h : (X.iso (G.obj (k ⊗ k'))).hom =
              (OplaxMonoidal.δ G k k' ⊵ₗ X.obj ≫ (αₗ (G.obj k) (G.obj k') X.obj).hom) ≫
                G.obj k ⊴ₗ (X.iso (G.obj k')).hom ≫ (X.iso (G.obj k)).hom := by
            rw [Category.assoc, ← X.iso_tensor, X.iso_naturality]
          rw [restrictMonoidalLeftAction_actionAssocIso_hom]
          -- The restricted action of k is definitionally the action of φ k.
          exact h }
    map f :=
      { hom := f.hom
        comm k := f.comm ((Discrete.monoidalFunctor φ).obj k) } }

variable {C}

/-- The underlying object is unchanged. -/
@[simp]
theorem restrictEquivariantObject_obj_obj (X : EquivariantObject H C) :
    letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
    ((φ.restrictEquivariantObject C).obj X).obj = X.obj :=
  rfl

/-- The restricted structure at k is the original structure at the image of k. -/
@[simp]
theorem restrictEquivariantObject_obj_iso (X : EquivariantObject H C) (k : Discrete K) :
    letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
    ((φ.restrictEquivariantObject C).obj X).iso k = X.iso ((Discrete.monoidalFunctor φ).obj k) :=
  rfl

/-- The underlying morphism is unchanged. -/
@[simp]
theorem restrictEquivariantObject_map_hom {X Y : EquivariantObject H C} (f : X ⟶ Y) :
    letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
    ((φ.restrictEquivariantObject C).map f).hom = f.hom :=
  rfl

variable (C)

/-- Restriction does not change the underlying object. -/
theorem restrictEquivariantObject_comp_forget :
    letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
    φ.restrictEquivariantObject C ⋙ forget K C = forget H C :=
  rfl

/-- Restriction is faithful because it commutes with the faithful forgetful functors. -/
instance faithful_restrictEquivariantObject :
    letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
    (φ.restrictEquivariantObject C).Faithful :=
  Functor.Faithful.of_comp_eq (restrictEquivariantObject_comp_forget φ C)

/-- Restriction along a surjective homomorphism is full. -/
theorem full_restrictEquivariantObject (hφ : Function.Surjective φ) :
    letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
    (φ.restrictEquivariantObject C).Full :=
  letI := (Discrete.monoidalFunctor φ).restrictMonoidalLeftAction C
  { map_surjective {X Y} f := by
      refine ⟨{ hom := f.hom, comm := ?_ }, hom_ext rfl⟩
      rintro ⟨h⟩
      obtain ⟨k, rfl⟩ := hφ h
      -- The action of k in the restricted category is definitionally that of φ k.
      exact f.comm ⟨k⟩ }

end MonoidHom
