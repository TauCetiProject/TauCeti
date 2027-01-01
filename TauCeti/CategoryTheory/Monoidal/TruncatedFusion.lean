/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.FinTwo
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Triangular

/-!
# Truncated fusion rules

Let `T 0, T 1, …, T m` be objects of a preadditive monoidal category that satisfy the fusion rule
of the representations of `SL₂`, `T a ⊗ T b ≅ ⨁_j T (a + b - 2 j)` over `0 ≤ j ≤ min a b`, as long
as `a + b ≤ m + 1`, where `T (m + 1)` is a zero object. This file determines the remaining tensor
products: for all `a, b ≤ m`,

`T a ⊗ T b ≅ ⨁ T c` over `c = |a - b|, |a - b| + 2, …, min (a + b) (2 m - a - b)`.

These are the truncated fusion rules, the fusion rules of type `A_(m + 1)`. The only further
assumptions are that there are no nonzero morphisms `T (k + 2) ⟶ T k`, and that one-sided inverses
in `End (T (k + 2))` are two-sided, for `k + 2 ≤ m`. It is not assumed that `T 0` is the tensor
unit: the given rule contains `T 0 ⊗ T b ≅ T b ≅ T b ⊗ T 0`, which is all that is used.

The proof is by reflection. The object `T m` satisfies `T m ⊗ T a ≅ T (m - a)` and
`T a ⊗ T m ≅ T (m - a)`, by induction on `a`: tensoring with `T 1` gives
`T m ⊗ T (a + 2) ⊞ T (m - a) ≅ T (m - a - 2) ⊞ T (m - a)`, and the common summand cancels. In
particular `T m ⊗ T m ≅ T 0`. If `a + b > m`, then `T a ⊗ T b ≅ T (m - a) ⊗ T (m - b)`, to which
the given rule applies.

## Main results

* `TauCeti.nonempty_last_tensor_iso`,
  `TauCeti.nonempty_tensor_last_iso`: the reflection isomorphisms.
* `TauCeti.nonempty_tensor_iso_biproduct`: the truncated fusion rules.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The fusion rule for `T (a + 1)` and `T 1`, in either order, has two summands. -/
private theorem nonempty_biproduct_iso_biprod (T : ℕ → C) (a : ℕ) {c s : ℕ} (hc : c = 2)
    (hs : s = a + 2) : Nonempty (⨁ (fun j : Fin c ↦ T (s - 2 * j)) ≅ T (a + 2) ⊞ T a) := by
  subst hc hs
  exact ⟨biproductFinTwoIso _ ≪≫ biprod.mapIso (eqToIso (by simp)) (eqToIso (by simp))⟩

/-- The fusion rule for `T s` and `T 0`, in either order, has one summand. -/
private theorem nonempty_biproduct_iso_self (T : ℕ → C) {c s t : ℕ} (hc : c = 1) (hs : s = t) :
    Nonempty (⨁ (fun j : Fin c ↦ T (s - 2 * j)) ≅ T t) := by
  subst hc hs
  exact ⟨biproductUniqueIso _ ≪≫ eqToIso (by simp)⟩

/-- The induction behind the reflection isomorphisms. If a functor `F` sends `T (a + 1)` to
`T (a + 2) ⊞ T a` and commutes with an additive functor `G` such that `G (T 0) ≅ T m` and
`G (T 1) ≅ T (m - 1)`, then `G (T a) ≅ T (m - a)`. -/
private theorem nonempty_iso_reflect {m : ℕ} {T : ℕ → C} (F G : C ⥤ C)
    [G.PreservesZeroMorphisms] [PreservesBinaryBiproducts G]
    (comm : ∀ X, F.obj (G.obj X) ≅ G.obj (F.obj X))
    (hT : ∀ a, a + 1 ≤ m → Nonempty (F.obj (T (a + 1)) ≅ T (a + 2) ⊞ T a))
    (h0 : Nonempty (G.obj (T 0) ≅ T m)) (h1 : 1 ≤ m → Nonempty (G.obj (T 1) ≅ T (m - 1)))
    (hom : ∀ k, k + 2 ≤ m → Subsingleton (T (k + 2) ⟶ T k))
    (fin : ∀ k, k + 2 ≤ m → IsDedekindFiniteMonoid (End (T (k + 2)))) :
    ∀ a ≤ m, Nonempty (G.obj (T a) ≅ T (m - a))
  | 0, _ => h0
  | 1, h => h1 h
  | a + 2, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e₀⟩ := nonempty_iso_reflect F G comm hT h0 h1 hom fin a (by lia)
    obtain ⟨e₁⟩ := nonempty_iso_reflect F G comm hT h0 h1 hom fin (a + 1) (by lia)
    obtain ⟨i⟩ := hT a (by lia)
    obtain ⟨j⟩ := hT k (by lia)
    rw [show a + 2 + k - a = k + 2 by lia] at e₀
    rw [show a + 2 + k - (a + 1) = k + 1 by lia] at e₁
    rw [show a + 2 + k - (a + 2) = k by lia]
    have := fin k (by lia)
    exact ⟨biprod.cancelRightOfSubsingleton (hom k (by lia)) <|
      biprod.mapIso (Iso.refl _) e₀.symm ≪≫ (G.mapBiprod _ _).symm ≪≫ G.mapIso i.symm ≪≫
        (comm _).symm ≪≫ F.mapIso e₁ ≪≫ j ≪≫ biprod.braiding _ _⟩

variable [MonoidalCategory C] {m : ℕ} {T : ℕ → C}
  (fusion : ∀ a b, a + b ≤ m + 1 →
    Nonempty (T a ⊗ T b ≅ ⨁ fun j : Fin (min a b + 1) ↦ T (a + b - 2 * j)))

include fusion

private theorem nonempty_tensor_one_iso {a : ℕ} (ha : a + 1 ≤ m) :
    Nonempty (T (a + 1) ⊗ T 1 ≅ T (a + 2) ⊞ T a) := by
  obtain ⟨e⟩ := fusion (a + 1) 1 (by lia)
  obtain ⟨i⟩ := nonempty_biproduct_iso_biprod T a (c := min (a + 1) 1 + 1) (by lia) rfl
  exact ⟨e ≪≫ i⟩

private theorem nonempty_one_tensor_iso {a : ℕ} (ha : a + 1 ≤ m) :
    Nonempty (T 1 ⊗ T (a + 1) ≅ T (a + 2) ⊞ T a) := by
  obtain ⟨e⟩ := fusion 1 (a + 1) (by lia)
  obtain ⟨i⟩ := nonempty_biproduct_iso_biprod T a (c := min 1 (a + 1) + 1) (s := 1 + (a + 1))
    (by lia) (by lia)
  exact ⟨e ≪≫ i⟩

private theorem nonempty_tensor_zero_iso {a : ℕ} (ha : a ≤ m + 1) : Nonempty (T a ⊗ T 0 ≅ T a) := by
  obtain ⟨e⟩ := fusion a 0 (by lia)
  obtain ⟨i⟩ := nonempty_biproduct_iso_self T (c := min a 0 + 1) (by lia) (add_zero a)
  exact ⟨e ≪≫ i⟩

private theorem nonempty_zero_tensor_iso {a : ℕ} (ha : a ≤ m + 1) : Nonempty (T 0 ⊗ T a ≅ T a) := by
  obtain ⟨e⟩ := fusion 0 a (by lia)
  obtain ⟨i⟩ := nonempty_biproduct_iso_self T (c := min 0 a + 1) (by lia) (zero_add a)
  exact ⟨e ≪≫ i⟩

variable [MonoidalPreadditive C] (zero : IsZero (T (m + 1)))
  (hom : ∀ k, k + 2 ≤ m → Subsingleton (T (k + 2) ⟶ T k))
  (fin : ∀ k, k + 2 ≤ m → IsDedekindFiniteMonoid (End (T (k + 2))))

include zero hom fin

/-- **Reflection by the last object, on the left**: `T m ⊗ T a ≅ T (m - a)` for `a ≤ m`. -/
theorem nonempty_last_tensor_iso {a : ℕ} (ha : a ≤ m) : Nonempty (T m ⊗ T a ≅ T (m - a)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft (T m))
  -- By definition `(tensorRight Y).obj X` is `X ⊗ Y` (`tensorRight_obj`) and `(tensorLeft X).obj Y`
  -- is `X ⊗ Y` (`tensorLeft_obj`). The terms below are stated in the second form.
  refine nonempty_iso_reflect (tensorRight (T 1)) (tensorLeft (T m)) (fun X ↦ α_ (T m) X (T 1))
    (fun a ↦ nonempty_tensor_one_iso fusion) (nonempty_tensor_zero_iso fusion m.le_succ)
    (fun h ↦ ?_) hom fin a ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨e⟩ := nonempty_tensor_one_iso fusion le_rfl
  exact ⟨e ≪≫ (isoZeroBiprod zero).symm⟩

/-- **Reflection by the last object, on the right**: `T a ⊗ T m ≅ T (m - a)` for `a ≤ m`. -/
theorem nonempty_tensor_last_iso {a : ℕ} (ha : a ≤ m) : Nonempty (T a ⊗ T m ≅ T (m - a)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight (T m))
  -- As in `nonempty_last_tensor_iso`, the values of `tensorLeft` and `tensorRight` are tensor
  -- products by definition (`tensorLeft_obj`, `tensorRight_obj`).
  refine nonempty_iso_reflect (tensorLeft (T 1)) (tensorRight (T m))
    (fun X ↦ (α_ (T 1) X (T m)).symm) (fun a ↦ nonempty_one_tensor_iso fusion)
    (nonempty_zero_tensor_iso fusion m.le_succ) (fun h ↦ ?_) hom fin a ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨e⟩ := nonempty_one_tensor_iso fusion le_rfl
  exact ⟨e ≪≫ (isoZeroBiprod zero).symm⟩

/-- **The truncated fusion rules**: for `a, b ≤ m`, the tensor product `T a ⊗ T b` is the biproduct
of the objects `T c` over `c = |a - b|, |a - b| + 2, …, min (a + b) (2 m - a - b)`. Here `|a - b|`
is written `max a b - min a b`, and the last index is `|a - b| + 2 min (min a b) (m - max a b)`. -/
theorem nonempty_tensor_iso_biproduct {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    Nonempty (T a ⊗ T b ≅
      ⨁ fun k : Fin (min (min a b) (m - max a b) + 1) ↦ T (max a b - min a b + 2 * k)) := by
  obtain hab | hab := le_or_gt (a + b) m
  · -- The given rule, with the summands in the opposite order.
    obtain ⟨e⟩ := fusion a b (by lia)
    exact ⟨e ≪≫ biproduct.whiskerEquiv (Fin.revPerm.trans (finCongr (by lia)))
      fun j ↦ eqToIso (congrArg T (by simp; lia))⟩
  · -- Insert `T m ⊗ T m ≅ T 0` and use the given rule for `T (m - a) ⊗ T (m - b)`.
    obtain ⟨u⟩ := nonempty_zero_tensor_iso (a := m - b) fusion (by lia)
    obtain ⟨d⟩ := nonempty_last_tensor_iso fusion zero hom fin le_rfl
    obtain ⟨i⟩ := nonempty_tensor_last_iso fusion zero hom fin (Nat.sub_le m a)
    obtain ⟨j⟩ := nonempty_last_tensor_iso fusion zero hom fin (Nat.sub_le m b)
    obtain ⟨e⟩ := fusion (m - a) (m - b) (by lia)
    rw [Nat.sub_self] at d
    rw [Nat.sub_sub_self ha] at i
    rw [Nat.sub_sub_self hb] at j
    exact ⟨(i.symm ⊗ᵢ j.symm) ≪≫ α_ _ _ _ ≪≫
      (Iso.refl _ ⊗ᵢ ((α_ _ _ _).symm ≪≫ (d ⊗ᵢ Iso.refl _) ≪≫ u)) ≪≫ e ≪≫
      biproduct.whiskerEquiv (Fin.revPerm.trans (finCongr (by lia)))
        fun j ↦ eqToIso (congrArg T (by simp; lia))⟩

end TauCeti
