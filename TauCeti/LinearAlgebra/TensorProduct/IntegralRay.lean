/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.Module.Primitive.Basic

/-!
# Integral vectors on rays after scalar extension

Two integral vectors point in the same direction after extending scalars to an ordered field
exactly when they have a common positive natural multiple.
-/

public section

open scoped TensorProduct

namespace TensorProduct

/-- Scalar multiples of the base change of a nonzero vector in a flat module distinguish
the scalars over a field with faithful action of the base ring. -/
theorem smul_one_tmul_injective {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [AddCommGroup M] [Module R M] [Module.Flat R M] {m : M} (hm : m ≠ 0) :
    Function.Injective (fun c : K ↦ c • ((1 : K) ⊗ₜ[R] m)) :=
  smul_left_injective K (by
    simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero] using
      (Module.Flat.tensorProduct_mk_injective R M K).ne hm)

/-- Two lattice vectors, the second nonzero, lie on the same positive ray after scalar
extension exactly when they have a common positive natural multiple. -/
theorem exists_pos_smul_one_tmul_iff {R N : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup N] [Module.Free ℤ N] {n y : N} (hn : n ≠ 0) :
    (∃ r : R, 0 < r ∧ (1 ⊗ₜ[ℤ] y : R ⊗[ℤ] N) = r • (1 ⊗ₜ[ℤ] n)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • y = a • n := by
  have hi (k : ℕ) (v : N) :
      (1 ⊗ₜ[ℤ] (k • v) : R ⊗[ℤ] N) = (k : R) • (1 ⊗ₜ[ℤ] v) := by
    rw [Nat.cast_smul_eq_nsmul R]
    exact map_nsmul (TensorProduct.mk ℤ R N 1) k v
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨b, p, hb, hp, hnp⟩ := TauCeti.exists_eq_nsmul_isPrimitive hn
    obtain ⟨φ, hφ⟩ := TauCeti.isPrimitive_def.mp hp
    let f := ((Algebra.linearMap ℤ R).comp φ).liftBaseChange R
    have hf (v : N) : f (1 ⊗ₜ[ℤ] v) = (φ v : R) := by
      simp [f]
    have h' : (φ y : R) = r * (b : R) := by
      calc
        (φ y : R) = f (1 ⊗ₜ[ℤ] y) := (hf y).symm
        _ = f (r • (1 ⊗ₜ[ℤ] n)) := congrArg f h
        _ = r * (b : R) := by simp [hf, hnp, hφ, smul_eq_mul]
    have ha : 0 < φ y := Int.cast_pos.mp (h' ▸ mul_pos hr (Nat.cast_pos.mpr hb))
    have ha' : (↑(φ y).toNat : R) = r * (b : R) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le, h']
    have hmul : (1 ⊗ₜ[ℤ] (b • y) : R ⊗[ℤ] N) = 1 ⊗ₜ[ℤ] ((φ y).toNat • n) := by
      rw [hi, hi, ha', h, smul_smul, mul_comm (b : R) r]
    exact ⟨(φ y).toNat, b, Int.lt_toNat.mpr ha, hb,
      Module.Flat.tensorProduct_mk_injective ℤ N R hmul⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    have hbR : (0 : R) < b := Nat.cast_pos.mpr hb
    refine ⟨(a : R) / b, div_pos (Nat.cast_pos.mpr ha) hbR,
      smul_right_injective (R ⊗[ℤ] N) hbR.ne' ?_⟩
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hbR.ne', ← hi, ← hi, hab]

end TensorProduct
