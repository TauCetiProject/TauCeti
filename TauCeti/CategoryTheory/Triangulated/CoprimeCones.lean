/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic
public import TauCeti.CategoryTheory.Triangulated.Center

/-!
# Cones of coprime multiples of identities

The tensor product of cones of multiplication by coprime natural numbers vanishes. This gives
the mechanism behind the example of the derived tensor product of cyclic groups of
distinct prime orders over the integers, using their two-term free resolutions.
Neither exactness of tensoring nor compatibility of the tensor product with shifts is needed.
-/

public section

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace TauCeti

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable [MonoidalCategory C] [MonoidalPreadditive C] {m n : ℕ}

/-- Cones of coprime multiples of identities tensor to zero, even when the identities
are on different objects. -/
theorem _root_.Nat.Coprime.isZero_tensor_of_distTriang {X Y Z W : C}
    {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} {i : Y ⟶ W} {j : W ⟶ Y⟦(1 : ℤ)⟧}
    (hmn : m.Coprime n) (ht : Triangle.mk (m • 𝟙 X) g h ∈ distTriang C)
    (hu : Triangle.mk (n • 𝟙 Y) i j ∈ distTriang C) : IsZero (Z ⊗ W) :=
  isZero_tensor_of_coprime ((hmn.pow_left 2).pow_right 2)
    (sq_nsmul_id_eq_zero_of_distTriang ht)
    (sq_nsmul_id_eq_zero_of_distTriang hu)

/-- In the absence of tensor zero-divisors, one of any two coprime natural numbers
acts invertibly on every object. -/
theorem NoTensorZeroDivisors.forall_isIso_nsmul_id_or_forall_isIso_nsmul_id
    (hc : NoTensorZeroDivisors C)
    (hmn : m.Coprime n) : (∀ X : C, IsIso (m • 𝟙 X)) ∨ ∀ Y : C, IsIso (n • 𝟙 Y) := by
  by_cases hm : ∀ X : C, IsIso (m • 𝟙 X)
  · exact Or.inl hm
  push Not at hm
  obtain ⟨X, hx⟩ := hm
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle (m • 𝟙 X)
  right
  intro Y
  obtain ⟨W, i, j, hu⟩ := distinguished_cocone_triangle (n • 𝟙 Y)
  have hz := noTensorZeroDivisors_iff.mp hc Z W (hmn.isZero_tensor_of_distTriang ht hu)
  exact (Triangle.isZero₃_iff_isIso₁ _ hu).mp
    (hz.resolve_left (mt (Triangle.isZero₃_iff_isIso₁ _ ht).mp hx))

end TauCeti
