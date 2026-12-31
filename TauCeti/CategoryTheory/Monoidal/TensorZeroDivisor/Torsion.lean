/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic

/-!
# Tensor zero-divisors from torsion

Objects killed by coprime natural numbers have zero tensor product. For morphisms, even
a single nonzero torsion map supplies a witness against the corresponding multiple of
the identity of the tensor unit, provided that multiple is nonzero.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- A nonzero multiple of the unit identity is a tensor zero-divisor precisely when
some hom group has a nonzero element annihilated by that multiple. -/
theorem isTensorZeroDivisorHom_nsmul_id_unit_iff (n : ℕ) :
    IsTensorZeroDivisorHom (n • 𝟙 (𝟙_ C)) ↔
      n • 𝟙 (𝟙_ C) ≠ 0 ∧ ∃ (X Y : C) (f : X ⟶ Y), f ≠ 0 ∧ n • f = 0 := by
  simp only [isTensorZeroDivisorHom_iff, nsmul_id_unit_tensorHom_eq_zero_iff]

/-- Given nonzero objects killed by coprime numbers `m` and `n`, the first identity
witnesses that multiplication by `m` on the tensor unit is a tensor zero-divisor.
The second object ensures that multiplication by `m` is itself nonzero. -/
theorem isTensorZeroDivisorHom_nsmul_id_unit_of_coprime {X Y : C} {m n : ℕ}
    (h : m.Coprime n) (hx : m • 𝟙 X = 0) (hy : n • 𝟙 Y = 0)
    (hx' : ¬ IsZero X) (hy' : ¬ IsZero Y) :
    IsTensorZeroDivisorHom (m • 𝟙 (𝟙_ C)) := by
  rw [isTensorZeroDivisorHom_nsmul_id_unit_iff]
  exact ⟨fun hm ↦ hy' ((isZero_tensor_of_coprime h hm hy).of_iso (λ_ Y).symm),
    X, X, 𝟙 X, mt (IsZero.iff_id_eq_zero X).mpr hx', hx⟩

end TauCeti
