/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Logic.Embedding.Basic

/-!
# The category of finite sets and injections

The objects are indexed by their cardinalities, including zero. Morphisms are embeddings
between the standard finite sets, with composition given by composition of embeddings.
Contravariant functors to types on this category are augmented symmetric Δ-complexes
(Chan, Galatius and Payne, §3.2), used in Tau Ceti as `TauCeti.BranchComplex`.
-/

public section

namespace TauCeti

/-- The category of finite sets `Fin n` and injections `Fin m ↪ Fin n`. -/
@[ext]
structure FinInj : Type where
  /-- Cardinality of the finite set `Fin len`. -/
  len : ℕ

instance : CategoryTheory.SmallCategory FinInj where
  Hom m n := Fin m.len ↪ Fin n.len
  id m := Function.Embedding.refl (Fin m.len)
  comp f g := f.trans g
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

namespace FinInj

open CategoryTheory

/-- An injection of finite sets regarded as a morphism. -/
def homMk {m n : ℕ} (f : Fin m ↪ Fin n) : (⟨m⟩ : FinInj) ⟶ ⟨n⟩ := f

/-- The underlying injection of a morphism. -/
def toEmbedding {X Y : FinInj} (f : X ⟶ Y) : Fin X.len ↪ Fin Y.len := f

@[ext]
theorem hom_ext {X Y : FinInj} {f g : X ⟶ Y}
    (h : ∀ i, toEmbedding f i = toEmbedding g i) : f = g :=
  Function.Embedding.ext h

@[simp]
theorem toEmbedding_homMk {m n : ℕ} (f : Fin m ↪ Fin n) : toEmbedding (homMk f) = f := by rfl

@[simp]
theorem homMk_toEmbedding {X Y : FinInj} (f : X ⟶ Y) : homMk (toEmbedding f) = f := by rfl

@[simp]
theorem homMk_refl (n : ℕ) : homMk (Function.Embedding.refl (Fin n)) = 𝟙 (⟨n⟩ : FinInj) := by rfl

@[simp]
theorem homMk_trans {k m n : ℕ} (f : Fin k ↪ Fin m) (g : Fin m ↪ Fin n) :
    homMk (f.trans g) = homMk f ≫ homMk g := by rfl

@[simp]
theorem id_apply (X : FinInj) (i : Fin X.len) : toEmbedding (𝟙 X) i = i := by rfl

@[simp]
theorem comp_apply {X Y Z : FinInj} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.len) :
    toEmbedding (f ≫ g) i = toEmbedding g (toEmbedding f i) := by rfl

end FinInj

end TauCeti
