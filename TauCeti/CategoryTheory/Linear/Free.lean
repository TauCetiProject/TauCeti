/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import TauCeti.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Morphisms of the `R`-linearization of a thin category

For a commutative ring `R` and a category `C`, Mathlib's `CategoryTheory.Free R C` has the objects
of `C` and the formal `R`-linear combinations of morphisms of `C` as morphisms, with `C` embedded
by `CategoryTheory.Free.embedding R C`. A scalar multiple `r • g` of an embedded morphism `g`
vanishes only when `r = 0` (`CategoryTheory.Free.smul_embedding_map_eq_zero_iff`), and if `C` has
no morphisms `X ⟶ Y`, then neither does `Free R C` apart from zero; for a preorder, a nonzero
morphism `X ⟶ Y` thus forces `X ≤ Y` (`CategoryTheory.Free.le_of_ne_zero`). Over a nontrivial
ring, no composite of embedded morphisms vanishes, which we record for the transitions of sequence
functors and their opposites (`CategoryTheory.Free.ofSequence_embedding_map_ne_zero`,
`CategoryTheory.Free.ofSequence_op_embedding_map_ne_zero`).

When `C` is thin, for instance a preorder, and `C` has a (unique) morphism `g : X ⟶ Y`, each
morphism `X ⟶ Y` of `Free R C` is a scalar multiple of `g`
(`CategoryTheory.Free.exists_eq_smul_embedding_map`); when `C` has no morphism `X ⟶ Y`, the
morphism group `X ⟶ Y` of `Free R C` is zero. So each morphism group is zero or a copy of `R`. In
particular the structure map `R → End X` is an isomorphism of `R`-algebras
(`CategoryTheory.Free.endAlgEquiv`), and every embedded morphism is both a monomorphism and an
epimorphism (`CategoryTheory.Free.mono_embedding_map`, `CategoryTheory.Free.epi_embedding_map`).
This description of the morphisms computes the radical of `Free k α` for a field `k` and a
preorder `α` in `TauCeti.CategoryTheory.Preadditive.Radical.Free`.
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

/-- Over a nontrivial ring, the transitions of the sequence functor of embedded morphisms of `C`
are nonzero in `Free R C`, being themselves embedded morphisms. -/
theorem ofSequence_embedding_map_ne_zero [Nontrivial R] {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1))
    {i j : ℕ} (φ : i ⟶ j) :
    (Functor.ofSequence fun n ↦ (embedding R C).map (f n)).map φ ≠ 0 := fun h ↦
  embedding_map_ne_zero R _ (((embedding R C).map_ofSequence_map f φ).trans h)

/-- Over a nontrivial ring, the transitions of the sequence functor in `(Free R C)ᵒᵖ` of the
opposites of embedded morphisms `X (n + 1) ⟶ X n` of `C` are nonzero. -/
theorem ofSequence_op_embedding_map_ne_zero [Nontrivial R] {X : ℕ → C}
    (f : ∀ n, X (n + 1) ⟶ X n) {i j : ℕ} (φ : i ⟶ j) :
    (Functor.ofSequence fun n ↦ ((embedding R C).map (f n)).op).map φ ≠ 0 := fun h ↦
  -- The arrows are the images under `(embedding R C).op` of the arrows `(f n).op` of `Cᵒᵖ`.
  embedding_map_ne_zero R _ <| Quiver.Hom.op_inj <|
    ((embedding R C).op.map_ofSequence_map (fun n ↦ (f n).op) φ).trans
      (h.trans (Limits.op_zero _ _).symm)

/-- If `C` has no morphisms `X ⟶ Y`, then `Free R C` has only the zero morphism `X ⟶ Y`. -/
instance subsingleton_hom_of_isEmpty {X Y : C} [IsEmpty (X ⟶ Y)] :
    Subsingleton ((embedding R C).obj X ⟶ (embedding R C).obj Y) :=
  inferInstanceAs (Subsingleton ((X ⟶ Y) →₀ R))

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

/-- Over a field, the embedded morphism `g : X ⟶ Y` of a thin category is a scalar multiple of
every nonzero morphism `X ⟶ Y` of `Free k C`. -/
theorem exists_embedding_map_eq_smul (k : Type*) [Field k] {X Y : C}
    {f : (embedding k C).obj X ⟶ (embedding k C).obj Y} (hf : f ≠ 0) (g : X ⟶ Y) :
    ∃ r : k, (embedding k C).map g = r • f := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_embedding_map k f g
  have hr : r ≠ 0 := mt (smul_embedding_map_eq_zero_iff k g r).2 hf
  exact ⟨r⁻¹, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

/-- In the linearization of a thin category, the structure map `R → End X` is bijective: every
endomorphism is a unique scalar multiple of the identity. -/
theorem bijective_algebraMap (X : C) :
    Function.Bijective (algebraMap R (End ((embedding R C).obj X))) := by
  refine ⟨fun r s h ↦ ?_, fun f ↦ ?_⟩
  · have h' := congrArg End.asHom h
    rw [End.algebraMap_asHom, End.algebraMap_asHom, ← (embedding R C).map_id] at h'
    rw [← sub_eq_zero, ← smul_embedding_map_eq_zero_iff R (𝟙 X), sub_smul, h', sub_self]
  · obtain ⟨r, hr⟩ := exists_eq_smul_embedding_map R f.asHom (𝟙 X)
    exact ⟨r, End.ext (by rw [End.algebraMap_asHom, hr, (embedding R C).map_id])⟩

/-- In the linearization of a thin category, every embedded morphism is a monomorphism: a morphism
`W ⟶ X` is a scalar multiple `r • h` of an embedded morphism, and its composite with the embedded
`g : X ⟶ Y` is the multiple `r • (h ≫ g)`, which vanishes only when `r = 0`. -/
instance mono_embedding_map {X Y : C} (g : X ⟶ Y) : Mono ((embedding R C).map g) := by
  refine Preadditive.mono_of_cancel_zero _ fun {W} f hf ↦ ?_
  -- The objects of `Free R C` are those of `C`.
  obtain ⟨W, rfl⟩ : ∃ W' : C, (embedding R C).obj W' = W := ⟨W, rfl⟩
  by_cases hW : Nonempty (W ⟶ X)
  · obtain ⟨h⟩ := hW
    obtain ⟨r, rfl⟩ := exists_eq_smul_embedding_map R f h
    rw [Linear.smul_comp, ← Functor.map_comp, smul_embedding_map_eq_zero_iff] at hf
    rw [hf, zero_smul]
  · have : IsEmpty (W ⟶ X) := not_nonempty_iff.1 hW
    exact Subsingleton.elim _ _

/-- In the linearization of a thin category, every embedded morphism is an epimorphism. -/
instance epi_embedding_map {X Y : C} (g : X ⟶ Y) : Epi ((embedding R C).map g) := by
  refine Preadditive.epi_of_cancel_zero _ fun {Z} f hf ↦ ?_
  obtain ⟨Z, rfl⟩ : ∃ Z' : C, (embedding R C).obj Z' = Z := ⟨Z, rfl⟩
  by_cases hZ : Nonempty (Y ⟶ Z)
  · obtain ⟨h⟩ := hZ
    obtain ⟨r, rfl⟩ := exists_eq_smul_embedding_map R f h
    rw [Linear.comp_smul, ← Functor.map_comp, smul_embedding_map_eq_zero_iff] at hf
    rw [hf, zero_smul]
  · have : IsEmpty (Y ⟶ Z) := not_nonempty_iff.1 hZ
    exact Subsingleton.elim _ _

/-- **The endomorphism algebra of an object of the linearization of a thin category is the ring
of scalars**: the structure map `R → End X` is an isomorphism of `R`-algebras. -/
noncomputable def endAlgEquiv (X : C) : R ≃ₐ[R] End ((embedding R C).obj X) :=
  AlgEquiv.ofBijective (Algebra.ofId R _) (bijective_algebraMap R X)

@[simp]
theorem endAlgEquiv_apply (X : C) (r : R) : endAlgEquiv R X r = algebraMap R _ r :=
  (rfl)

end CategoryTheory.Free
