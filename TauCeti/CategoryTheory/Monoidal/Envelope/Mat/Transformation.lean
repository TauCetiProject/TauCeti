/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
import TauCeti.CategoryTheory.Monoidal.Functor.Restriction

/-!
# Monoidal transformations on the matrix category

Every object of the matrix category `Mat_ C` is a finite direct sum of objects of `C`. So a natural
transformation between lax monoidal functors from `Mat_ C` to a monoidal preadditive category `D`,
the first of them additive, is monoidal if its restriction to `C` is monoidal. Here `D` is monoidal
preadditive if its tensor product is additive in both variables. This is the analogue of
`CategoryTheory.NatTrans.isMonoidal_whiskerLeft_toKaroubi_iff` for the idempotent completion.

## Main result

* `CategoryTheory.NatTrans.isMonoidal_whiskerLeft_embedding_iff`: the criterion.
-/

public section

namespace CategoryTheory

open Mat_ MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Let `F` and `G` be lax monoidal functors from `Mat_ C` to a monoidal preadditive category `D`,
that is, one whose tensor product is additive in both variables, and let `F` be additive. A natural
transformation from `F` to `G` is monoidal exactly when its restriction to `C` is monoidal. -/
@[simp]
theorem NatTrans.isMonoidal_whiskerLeft_embedding_iff {F G : Mat_ C ⥤ D} [F.LaxMonoidal]
    [G.LaxMonoidal] [F.Additive] (τ : F ⟶ G) :
    NatTrans.IsMonoidal (Functor.whiskerLeft (embedding C) τ) ↔ NatTrans.IsMonoidal τ :=
  NatTrans.isMonoidal_whiskerLeft_iff_of_map_tensorHom_map_hom_ext
    (fun _ _ _ _ h ↦ F.map_tensor_map_hom_ext fun _ _ ↦ h _ _ _ _) τ

end CategoryTheory
