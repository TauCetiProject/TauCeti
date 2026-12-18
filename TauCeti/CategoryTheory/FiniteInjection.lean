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

end TauCeti
