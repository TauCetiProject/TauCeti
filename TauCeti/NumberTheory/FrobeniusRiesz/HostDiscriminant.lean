/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Compositum

/-!
# Root discriminants of hosts with two quadratic factors

The cyclic CM hosts in Levent Alpöge's `UpperTheory.Top.IsChiField` are composita of a
subfield of an even-level cyclotomic field and two quadratic fields of coprime discriminants.
Enlarging the cyclotomic part to the full cyclotomic field gives the bound needed for the
archimedean size estimates. The quadratic factors contribute the square root of the product
of their absolute discriminants, not their product.
-/

public section

open IntermediateField NumberField IsCyclotomicExtension Module

namespace TauCeti

/-- Adjoining an even-level cyclotomic field to two quadratic fields with mutually coprime
absolute discriminants `q` and `d`, both coprime to the level `N`, gives every subfield of the
resulting compositum root discriminant at most `(N / 2) * √(q * d)`. In a dyadic host one takes
`N = lcm (2^(n+2)) f`, where `f` is the conductor of the base character. -/
theorem rootDiscr_le_dyadic_host {Ω : Type*} [Field Ω] [CharZero Ω]
    {B C E : IntermediateField ℚ Ω} [NumberField B] [NumberField C] [NumberField E]
    [Algebra.IsQuadraticExtension ℚ B] [Algebra.IsQuadraticExtension ℚ C]
    {N : ℕ} [NeZero N] {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) (hN : 2 ∣ N)
    (hBC : (discr B).natAbs.Coprime (discr C).natAbs)
    (hcop : ((discr B).natAbs * (discr C).natAbs).Coprime N)
    (hE : E ≤ ℚ⟮ζ⟯ ⊔ (B ⊔ C)) :
    rootDiscr E ≤ (N : ℝ) / 2 * √((discr B).natAbs * (discr C).natAbs : ℝ) := by
  let M : IntermediateField ℚ Ω := B ⊔ C
  have : NumberField M := { to_finiteDimensional := finiteDimensional_sup B C }
  have hBC' : IsCoprime (discr B) (discr C) := Int.isCoprime_iff_nat_coprime.mpr hBC
  have hB := Algebra.IsQuadraticExtension.finrank_eq_two ℚ B
  have hC := Algebra.IsQuadraticExtension.finrank_eq_two ℚ C
  have hd : (discr M).natAbs = ((discr B).natAbs * (discr C).natAbs) ^ 2 := by
    simpa only [hB, hC, mul_pow] using B.natAbs_discr_sup_eq_of_isCoprime_discr C hBC'
  have hM : finrank ℚ M = 4 := by
    have hld := B.linearDisjoint_of_isCoprime_discr C hBC'
    simpa only [hB, hC, Nat.reduceMul] using hld.finrank_sup
  have hroot : rootDiscr M = √((discr B).natAbs * (discr C).natAbs : ℝ) := by
    rw [rootDiscr_def, ← Int.natCast_natAbs, Int.cast_natCast, hd, Nat.cast_pow, Nat.cast_mul, hM,
      ← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  let T := M⟮ζ⟯
  have : IsCyclotomicExtension {N} M T := hζ.intermediateField_adjoin_isCyclotomicExtension M
  have : NumberField T := IsCyclotomicExtension.numberField {N} M T
  have hET : E ≤ T.restrictScalars ℚ := by
    rw [restrictScalars_adjoin_eq_sup, sup_comm]
    exact hE
  -- Restricting scalars changes the base field but not the elements of the compositum.
  let f : E →+* T := (inclusion hET).toRingHom
  have : Algebra E T := f.toAlgebra
  have hT := rootDiscr_eq_mul_of_coprime_level M T N (hd ▸ hcop.pow_left 2)
  have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  have hhalf := @Rat.rootDiscr_le_half N _ (CyclotomicField N ℚ) _ _
    (CyclotomicField.isCyclotomicExtension N ℚ) hN
  calc
    rootDiscr E ≤ rootDiscr T := TauCeti.NumberField.rootDiscr_le_of_extension E T
    _ = rootDiscr (CyclotomicField N ℚ) * √((discr B).natAbs * (discr C).natAbs : ℝ) := by
      rw [hT, hroot, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg _)

end TauCeti
