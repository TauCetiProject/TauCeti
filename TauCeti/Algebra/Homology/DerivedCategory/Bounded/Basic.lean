/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
public import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Lift
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Single objects and short exact triangles in the bounded derived category

The single functors into the derived category lift to its bounded subcategory in every degree.
In degree zero they take values in the heart of the t-structure `t.onBounded` that the canonical
t-structure `t` induces on the bounded derived category, and every object of the heart is isomorphic
to one of their values. A short exact sequence gives a distinguished triangle of bounded single
objects.

## References

* Mathlib's `Mathlib/Algebra/Homology/DerivedCategory/Plus.lean`, whose lift of the single
  functors to the bounded-below derived category supplies the pattern used here.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory.Bounded

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The functor sending an object to a complex concentrated in degree `n`. -/
noncomputable abbrev singleFunctor (n : ℤ) : A ⥤ DerivedCategory.Bounded A :=
  (DerivedCategory.TStructure.t (C := A)).bounded.lift (DerivedCategory.singleFunctor A n)
    (fun _ ↦ ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩)

/-- The single functors into the bounded derived category, with their shift compatibilities. -/
noncomputable def singleFunctors : SingleFunctors A (DerivedCategory.Bounded A) ℤ :=
  SingleFunctors.lift (DerivedCategory.singleFunctors A) DerivedCategory.Bounded.ι
    (singleFunctor A) (fun _ ↦ Iso.refl _)

variable {A}

/-- The `n`th bounded single functor is `singleFunctor A n`. -/
@[simp] lemma singleFunctors_functor (n : ℤ) :
    (singleFunctors A).functor n = singleFunctor A n :=
  rfl

/-- The bounded single functor is the derived single functor on underlying morphisms. -/
@[simp] lemma singleFunctor_map_hom (n : ℤ) {X Y : A} (f : X ⟶ Y) :
    ((singleFunctor A n).map f).hom = (DerivedCategory.singleFunctor A n).map f :=
  rfl

/-- The bounded single functors are additive, as the derived single functors are. -/
instance (n : ℤ) : (singleFunctor A n).Additive where
  map_add {_ _ f g} :=
    ObjectProperty.hom_ext _ ((DerivedCategory.singleFunctor A n).map_add (f := f) (g := g))

/-- The bounded single functors are faithful, as the derived single functors are. -/
instance (n : ℤ) : (singleFunctor A n).Faithful :=
  Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ (DerivedCategory.singleFunctor A n) _)

/-- An object placed in degree zero lies in the heart of the t-structure `t.onBounded` that the
canonical t-structure `t` of the derived category induces on the bounded derived category. -/
lemma singleFunctor_obj_mem_heart (X : A) :
    (DerivedCategory.TStructure.t (C := A)).onBounded.heart ((singleFunctor A 0).obj X) :=
  (Triangulated.TStructure.mem_heart_iff _ _).2
    ⟨(ObjectProperty.tStructure_isLE_iff _ _ _ _).2
        (inferInstanceAs (((DerivedCategory.singleFunctor A 0).obj X).IsLE 0)),
      (ObjectProperty.tStructure_isGE_iff _ _ _ _).2
        (inferInstanceAs (((DerivedCategory.singleFunctor A 0).obj X).IsGE 0))⟩

/-- An object of the heart of `t.onBounded` is isomorphic to an object placed in degree zero. -/
lemma exists_iso_singleFunctor_obj_of_mem_heart {X : DerivedCategory.Bounded A}
    (hX : (DerivedCategory.TStructure.t (C := A)).onBounded.heart X) :
    ∃ Y : A, Nonempty (X ≅ (singleFunctor A 0).obj Y) := by
  obtain ⟨hle, hge⟩ := (Triangulated.TStructure.mem_heart_iff _ _).1 hX
  have : X.obj.IsLE 0 := (ObjectProperty.tStructure_isLE_iff _ _ _ _).1 hle
  have : X.obj.IsGE 0 := (ObjectProperty.tStructure_isGE_iff _ _ _ _).1 hge
  obtain ⟨Y, ⟨e⟩⟩ := X.obj.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  -- `singleFunctor A 0` is a lift of the single functor to the derived category, with the same
  -- underlying objects by the definition of `ObjectProperty.lift`.
  exact ⟨Y, ⟨ObjectProperty.isoMk _ e⟩⟩

end DerivedCategory.Bounded

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {S : ShortComplex A}

/-- The triangle of bounded single objects associated with a short exact sequence: the lift
`CategoryTheory.ShortComplex.ShortExact.liftSingleTriangle` of the derived single triangle to the
bounded derived category. -/
@[simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
noncomputable abbrev _root_.CategoryTheory.ShortComplex.ShortExact.boundedSingleTriangle
    (hS : S.ShortExact) : Triangle (DerivedCategory.Bounded A) :=
  hS.liftSingleTriangle _ (fun _ ↦ ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩)

/-- The bounded single triangle of a short exact sequence is distinguished. -/
lemma _root_.CategoryTheory.ShortComplex.ShortExact.boundedSingleTriangle_distinguished
    (hS : S.ShortExact) :
    hS.boundedSingleTriangle ∈ distTriang (DerivedCategory.Bounded A) :=
  hS.liftSingleTriangle_distinguished _ _

/-- **The connecting morphism of the bounded single triangle is natural** in morphisms of short
exact sequences. -/
@[reassoc]
lemma _root_.CategoryTheory.ShortComplex.ShortExact.boundedSingleTriangle_mor₃_naturality
    {S₁ S₂ : ShortComplex A} (φ : S₁ ⟶ S₂) (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) :
    (DerivedCategory.Bounded.singleFunctor A 0).map φ.τ₃ ≫ h₂.boundedSingleTriangle.mor₃ =
      h₁.boundedSingleTriangle.mor₃ ≫
        ((DerivedCategory.Bounded.singleFunctor A 0).map φ.τ₁)⟦(1 : ℤ)⟧' :=
  ShortComplex.ShortExact.liftSingleTriangle_mor₃_naturality _ _ φ h₁ h₂

end TauCeti
