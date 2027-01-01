/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Preadditive.EndoFunctor
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Complex spaces with a conjugate-linear operator of prescribed square

The operator defines a coalgebra for the conjugation twist. The induced category has
complex-linear maps commuting with the operators as its morphisms. Square one gives
involutions and square minus one gives quaternionic structures.
Morphisms are added as complex-linear maps, which makes the category preadditive.
For every square parameter, `TauCeti.ConjLinearSpace.isFG` selects the objects with
finite-dimensional underlying complex space. This property is stable under isomorphisms.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti

/-- A complex vector space with a conjugate-linear operator of prescribed square. -/
structure ConjLinearSpace (c : ℝ) where
  /-- The underlying complex space. -/
  space : ModuleCat.{u} ℂ
  /-- The conjugate-linear operator. -/
  j : space →ₛₗ[starRingEnd ℂ] space
  /-- The operator squares to multiplication by the real parameter. -/
  j_sq : ∀ x, j (j x) = (c : ℂ) • x

namespace ConjLinearSpace

attribute [simp] j_sq

variable {c : ℝ} {X Y Z : ConjLinearSpace.{u} c}

/-- View the operator as a structure map into the conjugation twist. -/
def toCoalgebra (X : ConjLinearSpace.{u} c) :
    Endofunctor.Coalgebra (ModuleCat.restrictScalars (starRingEnd ℂ)) :=
  ⟨X.space, ModuleCat.semilinearMapAddEquiv _ _ _ X.j⟩

/-- The coalgebra has the original space and the operator viewed as a map into its twist. -/
theorem toCoalgebra_def (X : ConjLinearSpace.{u} c) :
    X.toCoalgebra = ⟨X.space, ModuleCat.semilinearMapAddEquiv _ _ _ X.j⟩ := (rfl)

/-- Morphisms are coalgebra maps for the conjugation twist. -/
instance : Category.{u} (ConjLinearSpace.{u} c) :=
  inferInstanceAs (Category (InducedCategory _ (toCoalgebra (c := c))))

/-- The underlying complex-linear map of a morphism. -/
def hom (f : X ⟶ Y) : X.space ⟶ Y.space := f.hom.f

/-- A morphism intertwines the operators. -/
@[simp] theorem comm (f : X ⟶ Y) (x : X.space) : hom f (X.j x) = Y.j (hom f x) :=
  ConcreteCategory.congr_hom f.hom.h x

/-- Lift a complex-linear map that intertwines the operators. -/
def homMk (f : X.space ⟶ Y.space) (h : ∀ x, f (X.j x) = Y.j (f x)) : X ⟶ Y :=
  InducedCategory.homMk (F := toCoalgebra (c := c))
    ⟨f, ModuleCat.hom_ext (LinearMap.ext h)⟩

/-- Morphisms are determined by their underlying maps. -/
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : hom f = hom g) : f = g :=
  InducedCategory.hom_ext (Endofunctor.Coalgebra.ext h)

/-- The lift has the supplied underlying map. -/
@[simp] theorem hom_homMk (f : X.space ⟶ Y.space) (h : ∀ x, f (X.j x) = Y.j (f x)) :
    hom (homMk (X := X) (Y := Y) f h) = f := (rfl)

/-- Forgetting the operator preserves identities. -/
@[simp] theorem hom_id (X : ConjLinearSpace c) : hom (𝟙 X) = 𝟙 X.space := (rfl)

/-- Forgetting the operator preserves composition. -/
@[simp] theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : hom (f ≫ g) = hom f ≫ hom g := (rfl)

/-- Lift an isomorphism by checking the forward intertwining equation. -/
def isoMk (e : X.space ≅ Y.space) (h : ∀ x, e.hom (X.j x) = Y.j (e.hom x)) : X ≅ Y :=
  InducedCategory.isoMk (F := toCoalgebra (c := c))
    (Endofunctor.Coalgebra.isoMk e (ModuleCat.hom_ext (LinearMap.ext h)))

/-- The lifted isomorphism has the original forward map. -/
@[simp] theorem hom_isoMk_hom (e : X.space ≅ Y.space) (h : ∀ x, e.hom (X.j x) = Y.j (e.hom x)) :
    hom (isoMk (X := X) (Y := Y) e h).hom = e.hom := (rfl)

/-- Morphisms are added on the underlying complex-linear maps. -/
instance : Preadditive (ConjLinearSpace.{u} c) :=
  inferInstanceAs (Preadditive (InducedCategory _ (toCoalgebra (c := c))))

/-- Forgetting the operator preserves the zero morphism. -/
@[simp] theorem hom_zero : hom (0 : X ⟶ Y) = 0 := (rfl)

/-- Forgetting the operator preserves sums of morphisms. -/
@[simp] theorem hom_add (f g : X ⟶ Y) : hom (f + g) = hom f + hom g := (rfl)

/-- Forgetting the operator preserves negatives of morphisms. -/
@[simp] theorem hom_neg (f : X ⟶ Y) : hom (-f) = -hom f := (rfl)

/-- Forgetting the operator preserves differences of morphisms. -/
@[simp] theorem hom_sub (f g : X ⟶ Y) : hom (f - g) = hom f - hom g := (rfl)

/-- Objects whose underlying complex vector space is finite-dimensional. -/
def isFG (c : ℝ) : ObjectProperty (ConjLinearSpace.{u} c) :=
  (ModuleCat.isFG ℂ).inverseImage
    (inducedFunctor (toCoalgebra (c := c)) ⋙ Endofunctor.Coalgebra.forget _)

/-- The finite generation condition concerns only the underlying vector space. -/
@[simp] theorem isFG_iff (X : ConjLinearSpace c) :
    isFG c X ↔ Module.Finite ℂ X.space := Iff.rfl

/-- Isomorphisms preserve finite dimension for every fixed square parameter. -/
instance (c : ℝ) : (isFG.{u} c).IsClosedUnderIsomorphisms := by
  unfold isFG
  infer_instance

end ConjLinearSpace

end TauCeti
