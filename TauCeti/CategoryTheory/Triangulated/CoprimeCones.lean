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

The tensor product of cones of multiplication by coprime integers vanishes. This gives
the mechanism behind the example of the derived tensor product of cyclic groups of
distinct prime orders over the integers, using their two-term free resolutions.
Neither exactness of tensoring nor compatibility of the tensor product with shifts is needed.
-/

public section

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace TauCeti

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private theorem sq_kills_cone {X Z : C} {m : ℕ} {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (m • 𝟙 X) g h ∈ distTriang C) : m ^ 2 • 𝟙 Z = 0 := by
  let z : CatCenter C := m • (1 : CatCenter C)
  have hz (A : C) : z.app A = m • 𝟙 A := rfl
  let : NatTrans.CommShift z.asHom ℤ := by
    constructor
    intro a
    ext A
    simpa using (show (shiftFunctor C a).map (z.app A) = z.app (A⟦a⟧) by
      simp [hz])
  have he := z.sq_app_eq_zero_of_distTriang (X := X) (g := g) (h := h) (by rwa [hz])
  simpa only [pow_two, CatCenter.mul_app, hz, Preadditive.nsmul_comp,
    Category.id_comp, mul_smul] using he

variable [MonoidalCategory C] [MonoidalPreadditive C] {m n : ℕ}

/-- Cones of coprime multiples of identities tensor to zero, even when the identities
are on different objects. -/
theorem isZero_tensor_cones_of_coprime {X Y Z W : C}
    {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} {i : Y ⟶ W} {j : W ⟶ Y⟦(1 : ℤ)⟧}
    (hmn : m.Coprime n) (ht : Triangle.mk (m • 𝟙 X) g h ∈ distTriang C)
    (hu : Triangle.mk (n • 𝟙 Y) i j ∈ distTriang C) : IsZero (Z ⊗ W) :=
  isZero_tensor_of_coprime ((hmn.pow_left 2).pow_right 2) (sq_kills_cone ht) (sq_kills_cone hu)

/-- In the absence of tensor zero-divisors, one of any two coprime natural numbers
acts invertibly on every object. -/
theorem NoTensorZeroDivisors.isIso_nsmul_id_or (hc : NoTensorZeroDivisors C)
    (hmn : m.Coprime n) : (∀ X : C, IsIso (m • 𝟙 X)) ∨ ∀ Y : C, IsIso (n • 𝟙 Y) := by
  by_cases hm : ∀ X : C, IsIso (m • 𝟙 X)
  · exact Or.inl hm
  push Not at hm
  obtain ⟨X, hx⟩ := hm
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle (m • 𝟙 X)
  right
  intro Y
  obtain ⟨W, i, j, hu⟩ := distinguished_cocone_triangle (n • 𝟙 Y)
  have hz := noTensorZeroDivisors_iff.mp hc Z W (isZero_tensor_cones_of_coprime hmn ht hu)
  exact (Triangle.isZero₃_iff_isIso₁ _ hu).mp
    (hz.resolve_left (mt (Triangle.isZero₃_iff_isIso₁ _ ht).mp hx))

end TauCeti
