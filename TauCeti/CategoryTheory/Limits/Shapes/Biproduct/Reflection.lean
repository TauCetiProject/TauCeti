/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Triangular

/-!
# Reflection of a sequence of objects with a two-term recurrence

Let `T 0, T 1, …, T m` be objects of a category with zero morphisms and binary biproducts, and let
`F` be an endofunctor with `F (T (a + 1)) ≅ T (a + 2) ⊞ T a`. An endofunctor `G` that commutes with
`F` on these objects, preserves binary coproducts, and satisfies `G (T 0) ≅ T m` and
`G (T 1) ≅ T (m - 1)` then reverses the sequence: `G (T a) ≅ T (m - a)` for `a ≤ m`
(`CategoryTheory.Functor.nonempty_obj_iso_of_biprod_recurrence`).

In the induction step, `F (G (T (a + 1)))` is both `G (T (a + 2)) ⊞ G (T a)` and
`T (m - a) ⊞ T (m - a - 2)`, and the summand `G (T a) ≅ T (m - a)` has to be cancelled. This is
possible if there are no nonzero morphisms `T (k + 2) ⟶ T k` and one-sided inverses in
`End (T (k + 2))` are two-sided, for `k + 2 ≤ m`.
-/

public section

universe v u

namespace CategoryTheory.Functor

open Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- **Reflection of a two-term recurrence**: let `F (T (a + 1)) ≅ T (a + 2) ⊞ T a` for `a + 2 ≤ m`.
Let `G` commute with `F` on these objects and preserve binary coproducts, with `G (T 0) ≅ T m` and,
if `1 ≤ m`, `G (T 1) ≅ T (m - 1)`. If there are no nonzero morphisms `T (k + 2) ⟶ T k` and one-sided
inverses in `End (T (k + 2))` are two-sided, for `k + 2 ≤ m`, then `G (T a) ≅ T (m - a)` for every
`a ≤ m`. -/
theorem nonempty_obj_iso_of_biprod_recurrence (G F : C ⥤ C)
    [PreservesColimitsOfShape (Discrete WalkingPair) G] {m : ℕ} {T : ℕ → C}
    (comm : ∀ a, a + 2 ≤ m → Nonempty (F.obj (G.obj (T (a + 1))) ≅ G.obj (F.obj (T (a + 1)))))
    (step : ∀ a, a + 2 ≤ m → Nonempty (F.obj (T (a + 1)) ≅ T (a + 2) ⊞ T a))
    (h0 : Nonempty (G.obj (T 0) ≅ T m)) (h1 : 1 ≤ m → Nonempty (G.obj (T 1) ≅ T (m - 1)))
    (hom : ∀ k, k + 2 ≤ m → Subsingleton (T (k + 2) ⟶ T k))
    (fin : ∀ k, k + 2 ≤ m → IsDedekindFiniteMonoid (End (T (k + 2)))) :
    ∀ a ≤ m, Nonempty (G.obj (T a) ≅ T (m - a))
  | 0, _ => h0
  | 1, h => h1 h
  | a + 2, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e₀⟩ := nonempty_obj_iso_of_biprod_recurrence G F comm step h0 h1 hom fin a (by lia)
    obtain ⟨e₁⟩ :=
      nonempty_obj_iso_of_biprod_recurrence G F comm step h0 h1 hom fin (a + 1) (by lia)
    obtain ⟨c⟩ := comm a h
    obtain ⟨i⟩ := step a h
    obtain ⟨j⟩ := step k (by lia)
    rw [show a + 2 + k - a = k + 2 by lia] at e₀
    rw [show a + 2 + k - (a + 1) = k + 1 by lia] at e₁
    rw [show a + 2 + k - (a + 2) = k by lia]
    have := fin k (by lia)
    -- `G` preserves the biproduct `T (a + 2) ⊞ T a`, because it is also the coproduct.
    let d : G.obj (T (a + 2)) ⊞ G.obj (T a) ≅ G.obj (T (a + 2) ⊞ T a) :=
      biprod.isoCoprod _ _ ≪≫ PreservesColimitPair.iso G _ _ ≪≫
        G.mapIso (biprod.isoCoprod _ _).symm
    exact ⟨biprod.cancelRightOfSubsingleton (hom k (by lia)) <|
      biprod.mapIso (Iso.refl _) e₀.symm ≪≫ d ≪≫ G.mapIso i.symm ≪≫ c.symm ≪≫ F.mapIso e₁ ≪≫ j ≪≫
        biprod.braiding _ _⟩

end CategoryTheory.Functor
