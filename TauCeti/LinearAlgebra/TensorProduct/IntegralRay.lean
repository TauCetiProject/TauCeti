/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Integral vectors on rays after scalar extension

For a torsion-free integer module, two vectors point in the same direction after extending
scalars to an ordered field exactly when they have a common positive natural multiple.
-/

public section

open scoped TensorProduct

namespace TensorProduct

/-- In a torsion-free integer module, a vector lies on the positive ray of a vector
after scalar extension exactly when they have a common positive natural multiple. -/
theorem exists_pos_smul_one_tmul_iff {R N : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup N] [Module.IsTorsionFree ℤ N] {n y : N} :
    (∃ r : R, 0 < r ∧ (1 ⊗ₜ[ℤ] y : R ⊗[ℤ] N) = r • (1 ⊗ₜ[ℤ] n)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b • y = a • n := by
  constructor
  · rintro ⟨r, hr, h⟩
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨1, 1, one_pos, one_pos, ?_⟩
      rw [Module.Flat.tensorProduct_mk_injective ℤ N R (a₁ := y) (a₂ := 0) (by simpa using h)]
    let v : Fin 2 → N := ![y, n]
    have hdep : ¬ LinearIndependent ℤ v := by
      intro hi
      have hR := linearIndependent_fin2.mp (Module.Flat.linearIndependent_one_tmul
        (S := R) hi)
      exact hR.2 r h.symm
    obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc0 : c 0 ≠ 0 := by
      intro h0
      have h1 : c 1 = 0 := (smul_eq_zero.mp (by simpa only [h0, zero_smul, zero_add]
        using hc)).resolve_right hn
      fin_cases i <;> contradiction
    have hrel : c 0 • y = (-c 1) • n := by
      rw [neg_smul, ← add_eq_zero_iff_eq_neg]
      exact hc
    have hscalar : (c 0 : R) * r = -(c 1 : R) := by
      refine TensorProduct.smul_one_tmul_injective (R := ℤ) hn ?_
      calc
        ((c 0 : R) * r) • (1 ⊗ₜ[ℤ] n : R ⊗[ℤ] N) = (c 0 : R) • (1 ⊗ₜ[ℤ] y) := by
          rw [mul_smul, h]
        _ = (-(c 1 : R)) • (1 ⊗ₜ[ℤ] n) := by
          simpa only [map_zsmul, TensorProduct.mk_apply, ← Int.cast_smul_eq_zsmul R,
            Int.cast_neg] using congrArg (TensorProduct.mk ℤ R N 1) hrel
    have habs : ((c 0).natAbs : R) * r = ((c 1).natAbs : R) := by
      simpa only [abs_mul, abs_of_pos hr, Nat.cast_natAbs, abs_neg, Int.cast_abs] using
        congrArg abs hscalar
    have hb : 0 < (c 0).natAbs := Int.natAbs_pos.mpr hc0
    have ha : 0 < (c 1).natAbs := Nat.cast_pos.mp (habs ▸ mul_pos (Nat.cast_pos.mpr hb) hr)
    refine ⟨_, _, ha, hb, Module.Flat.tensorProduct_mk_injective ℤ N R ?_⟩
    simp only [TensorProduct.mk_apply, one_tmul_nsmul, h, smul_smul, habs]
  · rintro ⟨a, b, ha, hb, hab⟩
    have hbR : (0 : R) < b := Nat.cast_pos.mpr hb
    refine ⟨(a : R) / b, div_pos (Nat.cast_pos.mpr ha) hbR,
      smul_right_injective (R ⊗[ℤ] N) hbR.ne' ?_⟩
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hbR.ne']
    exact natCast_smul_one_tmul_eq_of_nsmul_eq ℤ R hab

end TensorProduct
