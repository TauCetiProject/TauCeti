/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Analysis.Complex.Norm

/-!
# Absolute norms of number-field ideals

In a Galois number field, the product of the complex absolute values of the conjugates of
an algebraic integer is the absolute norm of its principal ideal. This combines
`Algebra.norm_eq_prod_automorphisms` with `Ideal.absNorm_span_singleton`.

In degree at most two, a nonzero absolute ideal norm below `2 ^ [K : ℚ]` forces the ideal to
contain `2` or `3`.
-/

public section

open NumberField

namespace RingHom

/-- In a Galois number field, the product of the absolute values of the conjugates of an
algebraic integer is the absolute norm of its principal ideal, at any complex embedding. -/
theorem prod_norm_automorphisms_eq_absNorm {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (φ : K →+* ℂ) (α : 𝓞 K) :
    (∏ σ : Gal(K/ℚ), ‖φ (σ (α : K))‖) = (Ideal.absNorm (Ideal.span {α}) : ℝ) := by
  classical
  calc
    _ = ‖φ (algebraMap ℚ K (Algebra.norm ℚ (α : K)))‖ := by
      rw [Algebra.norm_eq_prod_automorphisms, map_prod, Complex.norm_prod]
    _ = ‖(Algebra.norm ℤ α : ℂ)‖ := by
      rw [← Algebra.coe_norm_int]
      simp
    _ = (Ideal.absNorm (Ideal.span {α}) : ℝ) := by
      rw [Ideal.absNorm_span_singleton, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

end RingHom

namespace Ideal

/-- In a number field of degree at most two, an ideal containing neither `2` nor `3` has
absolute norm zero or at least `2 ^ [K : ℚ]`. -/
theorem absNorm_eq_zero_or_pow_finrank_le_of_finrank_le_two {K : Type*} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hK : Module.finrank ℚ K ≤ 2) (h₂ : (2 : 𝓞 K) ∉ I) (h₃ : (3 : 𝓞 K) ∉ I) :
    I.absNorm = 0 ∨ 2 ^ Module.finrank ℚ K ≤ I.absNorm := by
  by_cases hzero : I.absNorm = 0
  · exact Or.inl hzero
  right
  by_contra! hlt
  have hpos := Nat.pos_of_ne_zero hzero
  have hb : I.absNorm < 4 := hlt.trans_le (Nat.pow_le_pow_right (by decide) hK)
  have hm := I.absNorm_mem
  interval_cases h : I.absNorm
  · exact h₂ (by simp [Ideal.absNorm_eq_one_iff.mp h])
  · exact h₂ (by simpa [h] using hm)
  · exact h₃ (by simpa [h] using hm)

end Ideal
