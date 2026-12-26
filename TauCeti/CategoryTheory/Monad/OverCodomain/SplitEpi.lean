/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import TauCeti.CategoryTheory.Monad.OverCodomain.Basic

/-!
# The monad for split epimorphisms

On a category with binary coproducts, sending a map `f : A ⟶ B` to `(f, 𝟙) : A ⨿ B ⟶ B` is a monad
over the codomain, whose algebras are the maps equipped with a chosen section, and whose maps of
algebras are the squares that commute with the sections. It is the right half of the algebraic weak
factorization system `A ⟶ A ⨿ B ⟶ B`, which in the category of types factors a map into an
injection followed by a surjection.

## References

* J. Bourke and R. Garner, *Algebraic weak factorisation systems I: accessible AWFS*,
  J. Pure Appl. Algebra 220 (2016), §4.1.
-/

public section

universe v u

namespace TauCeti

open CategoryTheory Limits

variable (C : Type u) [Category.{v} C] [HasBinaryCoproducts C]

/-- The monad on the arrow category of a category with binary coproducts that sends `f : A ⟶ B` to
`(f, 𝟙) : A ⨿ B ⟶ B`. Its algebras are the maps with a chosen section, see
`TauCeti.splitEpiMonad.algebraEquiv`. -/
@[expose, simps]
noncomputable def splitEpiMonad : Monad (Arrow C) where
  obj f := Arrow.mk (coprod.desc f.hom (𝟙 f.right))
  map φ := Arrow.homMk (coprod.map φ.left φ.right) φ.right
  η := { app f := Arrow.homMk coprod.inl (𝟙 f.right) }
  μ := { app f := Arrow.homMk (coprod.desc (𝟙 _) coprod.inr) (𝟙 f.right) }

namespace splitEpiMonad

/-- The monad for split epimorphisms is over the codomain. -/
lemma isOverCodomain : (splitEpiMonad C).IsOverCodomain where
  obj_right _ := rfl
  η_app_right _ := rfl

variable {C}

/-- The domain component `A ⨿ B ⟶ A` of the structure map of an algebra `A ⟶ B` for the monad
`splitEpiMonad C`. -/
noncomputable def algebraLeft (X : (splitEpiMonad C).Algebra) :
    X.A.left ⨿ X.A.right ⟶ X.A.left :=
  X.a.left

/-- The domain component of the structure map of an algebra for `splitEpiMonad C`. -/
lemma algebra_a_left (X : (splitEpiMonad C).Algebra) : X.a.left = algebraLeft X := (rfl)

/-- The structure map of an algebra for `splitEpiMonad C` is the identity on codomains. -/
lemma algebra_a_right (X : (splitEpiMonad C).Algebra) : X.a.right = 𝟙 X.A.right :=
  (isOverCodomain C).algebra_a_right X

/-- The structure map of an algebra for `splitEpiMonad C` is the identity on the first summand. -/
@[reassoc (attr := simp)]
lemma inl_comp_algebraLeft (X : (splitEpiMonad C).Algebra) :
    coprod.inl ≫ algebraLeft X = 𝟙 X.A.left :=
  congr(($X.unit).left)

@[reassoc (attr := simp)]
lemma algebraLeft_comp_hom (X : (splitEpiMonad C).Algebra) :
    algebraLeft X ≫ X.A.hom = coprod.desc X.A.hom (𝟙 _) := by
  have h : algebraLeft X ≫ X.A.hom = coprod.desc X.A.hom (𝟙 _) ≫ X.a.right := Arrow.w X.a
  rw [h, algebra_a_right, Category.comp_id]

/-- The section of an algebra for the monad `splitEpiMonad C`: the second component of the domain
part `A ⨿ B ⟶ A` of its structure map. -/
noncomputable def algebraSplitEpi (X : (splitEpiMonad C).Algebra) : SplitEpi X.A.hom where
  section_ := coprod.inr ≫ algebraLeft X

@[simp]
lemma algebraSplitEpi_section_ (X : (splitEpiMonad C).Algebra) :
    (algebraSplitEpi X).section_ = coprod.inr ≫ algebraLeft X := (rfl)

/-- The structure map of an algebra for `splitEpiMonad C` is determined by its section. -/
lemma algebraLeft_eq_desc (X : (splitEpiMonad C).Algebra) :
    algebraLeft X = coprod.desc (𝟙 _) (algebraSplitEpi X).section_ := by
  ext <;> simp

/-- The associativity law for the algebra of a split epimorphism, on domains. -/
private lemma desc_comp_desc {A B : C} (s : B ⟶ A) :
    coprod.desc (𝟙 (A ⨿ B)) coprod.inr ≫ coprod.desc (𝟙 A) s =
      coprod.map (coprod.desc (𝟙 A) s) (𝟙 B) ≫ coprod.desc (𝟙 A) s := by
  ext <;> simp

/-- The algebra for the monad `splitEpiMonad C` given by a map with a chosen section. -/
@[expose]
noncomputable def algebraOfSplitEpi {f : Arrow C} (s : SplitEpi f.hom) :
    (splitEpiMonad C).Algebra where
  A := f
  a := Arrow.homMk' (coprod.desc (𝟙 _) s.section_) (𝟙 _) (coprod.hom_ext (by simp) (by simp))
  unit := Arrow.hom_ext _ _ (coprod.inl_desc _ _) (Category.id_comp _)
  -- On domains the law is `desc_comp_desc`, with the values of `μ` and `map` of `splitEpiMonad C`
  -- unfolded. Rewriting with their `simps` lemmas fails, since the type of the structure map only
  -- matches `(splitEpiMonad C).obj f ⟶ f` after unfolding `obj`. On codomains both sides are `𝟙`.
  assoc := Arrow.hom_ext _ _ (by exact desc_comp_desc s.section_) rfl

@[simp]
lemma algebraOfSplitEpi_A {f : Arrow C} (s : SplitEpi f.hom) : (algebraOfSplitEpi s).A = f := rfl

@[simp]
lemma algebraLeft_algebraOfSplitEpi {f : Arrow C} (s : SplitEpi f.hom) :
    algebraLeft (algebraOfSplitEpi s) = coprod.desc (𝟙 _) s.section_ := (rfl)

@[simp]
lemma algebraSplitEpi_algebraOfSplitEpi {f : Arrow C} (s : SplitEpi f.hom) :
    algebraSplitEpi (algebraOfSplitEpi s) = s :=
  SplitEpi.ext (coprod.inr_desc _ _)

@[simp]
lemma algebraOfSplitEpi_algebraSplitEpi (X : (splitEpiMonad C).Algebra) :
    algebraOfSplitEpi (algebraSplitEpi X) = X := by
  have h : (algebraOfSplitEpi (algebraSplitEpi X)).a = X.a :=
    Arrow.hom_ext _ _ (algebraLeft_eq_desc X).symm (algebra_a_right X).symm
  obtain ⟨A, a, _, _⟩ := X
  exact (Monad.Algebra.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq h⟩

/-- The algebras for the monad `splitEpiMonad C` are the maps of `C` with a chosen section. -/
noncomputable def algebraEquiv :
    (splitEpiMonad C).Algebra ≃ Σ f : Arrow C, SplitEpi f.hom where
  toFun X := ⟨X.A, algebraSplitEpi X⟩
  invFun s := algebraOfSplitEpi s.2
  left_inv := algebraOfSplitEpi_algebraSplitEpi
  right_inv s := Sigma.ext rfl (heq_of_eq (algebraSplitEpi_algebraOfSplitEpi s.2))

@[simp]
lemma algebraEquiv_apply (X : (splitEpiMonad C).Algebra) :
    algebraEquiv X = ⟨X.A, algebraSplitEpi X⟩ := (rfl)

@[simp]
lemma algebraEquiv_symm_apply (s : Σ f : Arrow C, SplitEpi f.hom) :
    algebraEquiv.symm s = algebraOfSplitEpi s.2 := (rfl)

/-- A commutative square between maps with chosen sections is a map of algebras for the monad
`splitEpiMonad C` exactly when it commutes with the sections. -/
lemma map_comp_a_eq_iff {X Y : (splitEpiMonad C).Algebra} (φ : X.A ⟶ Y.A) :
    (splitEpiMonad C).map φ ≫ Y.a = X.a ≫ φ ↔
      (algebraSplitEpi X).section_ ≫ φ.left = φ.right ≫ (algebraSplitEpi Y).section_ := by
  have key : coprod.map φ.left φ.right ≫ algebraLeft Y = algebraLeft X ≫ φ.left ↔
      (algebraSplitEpi X).section_ ≫ φ.left = φ.right ≫ (algebraSplitEpi Y).section_ := by
    refine ⟨fun h => ?_, fun h => coprod.hom_ext (by simp) ?_⟩
    · simpa using (coprod.inr ≫= h).symm
    · simpa using h.symm
  refine ⟨fun h => key.1 congr(($h).left), fun h => Arrow.hom_ext _ _ (key.2 h) ?_⟩
  rw [Arrow.comp_right, Arrow.comp_right, algebra_a_right, algebra_a_right]
  -- The codomain component of `(splitEpiMonad C).map φ` is `φ.right` by definition, and its
  -- codomain only matches `Y.A.right` after unfolding `(splitEpiMonad C).obj`.
  exact (Category.comp_id φ.right).trans (Category.id_comp φ.right).symm

end splitEpiMonad

end TauCeti
