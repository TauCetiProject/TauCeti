/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Module.Primitive.Basic

/-!
# Integral vectors on rays after scalar extension

Two integral vectors point in the same direction after extending scalars to an ordered field
exactly when they have a common positive natural multiple.
-/

public section

open scoped TensorProduct

namespace TensorProduct

/-- Two lattice vectors, the second nonzero, lie on the same positive ray after scalar
extension exactly when they have a common positive natural multiple. -/
theorem exists_pos_smul_one_tmul_iff {R N : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup N] [Module.Free ℤ N] {n y : N} (hn : n ≠ 0) :
    (∃ r : R, 0 < r ∧ (1 ⊗ₜ[ℤ] y : R ⊗[ℤ] N) = r • (1 ⊗ₜ[ℤ] n)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • y = a • n := by
  let i := TensorProduct.mk ℤ R N (1 : R)
  have hi (k : ℕ) (v : N) : i (k • v) = (k : R) • i v := by
    rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨b, p, hb, hp, hnp⟩ := TauCeti.exists_eq_nsmul_isPrimitive hn
    obtain ⟨φ, hφ⟩ := TauCeti.isPrimitive_def.mp hp
    let f := ((Algebra.linearMap ℤ R).comp φ).liftBaseChange R
    have hf (v : N) : f (i v) = (φ v : R) := by
      simp [f, i]
    have h' : (φ y : R) = r * (b : R) := by
      calc
        (φ y : R) = f (i y) := (hf y).symm
        _ = f (r • i n) := congrArg f h
        _ = r * (b : R) := by simp [hf, hnp, hφ, smul_eq_mul]
    have ha : 0 < φ y := Int.cast_pos.mp (h' ▸ mul_pos hr (Nat.cast_pos.mpr hb))
    have ha' : (↑(φ y).toNat : R) = r * (b : R) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le, h']
    refine ⟨(φ y).toNat, b, Int.lt_toNat.mpr ha, hb,
      Module.Flat.tensorProduct_mk_injective ℤ N R ?_⟩
    rw [hi, hi, ha']
    change i y = r • i n at h
    rw [h, smul_smul, mul_comm (b : R) r]
  · rintro ⟨a, b, ha, hb, hab⟩
    have hbR : (0 : R) < b := Nat.cast_pos.mpr hb
    refine ⟨(a : R) / b, div_pos (Nat.cast_pos.mpr ha) hbR,
      smul_right_injective (R ⊗[ℤ] N) hbR.ne' ?_⟩
    change (b : R) • i y = (b : R) • (((a : R) / b) • i n)
    rw [smul_smul, mul_div_cancel₀ _ hbR.ne', ← hi, ← hi, hab]

end TensorProduct
