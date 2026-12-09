/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# Morphisms of the `R`-linearization of a thin category

For a commutative ring `R` and a category `C`, Mathlib's `CategoryTheory.Free R C` has the objects
of `C` and the formal `R`-linear combinations of morphisms of `C` as morphisms, with `C` embedded
by `CategoryTheory.Free.embedding R C`. A scalar multiple `r • g` of an embedded morphism `g`
vanishes only when `r = 0` (`CategoryTheory.Free.smul_embedding_map_eq_zero_iff`), and if `C` has
no morphisms `X ⟶ Y`, then neither does `Free R C` apart from zero; for a preorder, a nonzero
morphism `X ⟶ Y` thus forces `X ≤ Y` (`CategoryTheory.Free.le_of_ne_zero`).

When `C` is thin, for instance a preorder, each morphism of `Free R C` is a scalar multiple of the
unique morphism of `C` between its endpoints
(`CategoryTheory.Free.exists_eq_smul_embedding_map`), so each morphism group is zero or a copy of
`R`. In particular the structure map `R → End X` is an isomorphism of `R`-algebras
(`CategoryTheory.Free.endAlgEquiv`). This description of the morphisms computes the radical of
`Free k α` for a field `k` and a preorder `α` in
`TauCeti.CategoryTheory.Preadditive.LeftPerfect.Free`.
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory.Free

variable (R : Type*) [CommRing R] {C : Type u} [Category.{v} C]

/-- A scalar multiple of an embedded morphism of `C` vanishes in `Free R C` exactly when the scalar
is zero. -/
theorem smul_embedding_map_eq_zero_iff {X Y : C} (g : X ⟶ Y) (r : R) :
    r • (embedding R C).map g = 0 ↔ r = 0 := by
  rw [embedding_map]
  -- Morphisms of `Free R C` are finitely supported functions on morphisms of `C`.
  exact (congrArg (· = (0 : (X ⟶ Y) →₀ R)) (Finsupp.smul_single_one g r)).to_iff.trans
    Finsupp.single_eq_zero

/-- Over a nontrivial ring, the embedded morphisms of `C` are nonzero in `Free R C`. -/
theorem embedding_map_ne_zero [Nontrivial R] {X Y : C} (g : X ⟶ Y) :
    (embedding R C).map g ≠ 0 := by
  rw [← one_smul R ((embedding R C).map g)]
  exact (smul_embedding_map_eq_zero_iff R g 1).not.2 one_ne_zero

/-- If `C` has no morphisms `X ⟶ Y`, then `Free R C` has only the zero morphism `X ⟶ Y`. -/
instance subsingleton_hom_of_isEmpty {X Y : C} [IsEmpty (X ⟶ Y)] :
    Subsingleton ((embedding R C).obj X ⟶ (embedding R C).obj Y) :=
  inferInstanceAs (Subsingleton ((X ⟶ Y) →₀ R))

/-- The structure map into the endomorphism algebra of an object of `Free R C` sends a scalar to
the corresponding multiple of the identity of `C`. -/
theorem algebraMap_asHom (X : C) (r : R) :
    (algebraMap R (End ((embedding R C).obj X)) r).asHom = r • (embedding R C).map (𝟙 X) := by
  rw [(embedding R C).map_id, Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom]

/-- A nonzero morphism `X ⟶ Y` of the linearization of a preorder forces `X ≤ Y`. -/
theorem le_of_ne_zero {β : Type*} [Preorder β] {X Y : β}
    {f : (embedding R β).obj X ⟶ (embedding R β).obj Y} (hf : f ≠ 0) : X ≤ Y := by
  by_contra h
  have : IsEmpty (X ⟶ Y) := ⟨fun g ↦ h g.le⟩
  exact hf (Subsingleton.elim _ _)

variable [Quiver.IsThin C]

/-- **Morphisms of the linearization of a thin category.** Every morphism `X ⟶ Y` of `Free R C`
is a scalar multiple of the unique morphism `g : X ⟶ Y` of `C`. -/
theorem exists_eq_smul_embedding_map {X Y : C}
    (f : (embedding R C).obj X ⟶ (embedding R C).obj Y) (g : X ⟶ Y) :
    ∃ r : R, f = r • (embedding R C).map g := by
  let : Unique (X ⟶ Y) := uniqueOfSubsingleton g
  -- The scalar is the coefficient of `g` in the finitely supported function `f`.
  let r := DFunLike.coe (F := (X ⟶ Y) →₀ R) f g
  refine ⟨r, ?_⟩
  rw [embedding_map]
  exact (Finsupp.unique_single (α := X ⟶ Y) f).trans (Finsupp.smul_single_one g r).symm

/-- In the linearization of a thin category, the structure map `R → End X` is bijective: every
endomorphism is a unique scalar multiple of the identity. -/
theorem bijective_algebraMap (X : C) :
    Function.Bijective (algebraMap R (End ((embedding R C).obj X))) := by
  refine ⟨fun r s h ↦ ?_, fun f ↦ ?_⟩
  · have h' := congrArg End.asHom h
    rw [algebraMap_asHom, algebraMap_asHom] at h'
    rw [← sub_eq_zero, ← smul_embedding_map_eq_zero_iff R (𝟙 X), sub_smul, h', sub_self]
  · obtain ⟨r, hr⟩ := exists_eq_smul_embedding_map R f.asHom (𝟙 X)
    exact ⟨r, End.ext (by rw [algebraMap_asHom, hr])⟩

/-- **The endomorphism algebra of an object of the linearization of a thin category is the ring
of scalars**: the structure map `R → End X` is an isomorphism of `R`-algebras. -/
noncomputable def endAlgEquiv (X : C) : R ≃ₐ[R] End ((embedding R C).obj X) :=
  AlgEquiv.ofBijective (Algebra.ofId R _) (bijective_algebraMap R X)

@[simp]
theorem endAlgEquiv_apply (X : C) (r : R) : endAlgEquiv R X r = algebraMap R _ r :=
  (rfl)

end CategoryTheory.Free
