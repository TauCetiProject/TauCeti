/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Lattice
public import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli

/-!
# Quadratic periods and integrality of fractional ideal invariants

Normalizing an embedded ideal lattice preserves both its elliptic invariant and its
multiplier ring. A nonreal element of the order then gives an integral quadratic
equation for the normalized period. Cox’s Theorem 11.1(i) follows: the elliptic invariant of a
nonzero fractional ideal (`NumberFieldOrder.isIntegral_jInvariant`) and the induced invariant of
its ideal class (`IdealClassMonoid.isIntegral_jInvariant`) are algebraic integers. The companion
module `TauCeti.NumberTheory.ComplexMultiplication.Ideal.IndexEquation` uses the same normalized
period to obtain the cyclic modular equation for an order element of squarefree norm.

## Provenance

The ideal-lattice and singular-modulus steps are based on Xiangmiao Yin’s
[ideal-class argument](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Orders.lean#L1308)
and [proof of Cox’s Theorem 11.1](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L40-L77).

## References

* D. A. Cox, *Primes of the Form x² + ny²*, second edition, §11.A.
-/

public section

open NumberField UpperHalfPlane

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
variable {σ : K →+* ℂ}

/-- The elliptic invariant of every nonzero fractional ideal of an imaginary quadratic order is
`j(τ)` for a period satisfying an integral quadratic equation. -/
theorem exists_jInvariant_eq_j_and_quadratic_period (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) :
    ∃ (τ : ℍ) (a b c : ℤ), O.jInvariant hK hσ I = TauCeti.ModularForm.j τ ∧
      a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + b * τ + c = 0 := by
  obtain ⟨τ, hj, hmul⟩ := exists_jInvariant_eq_j_and_mem_leftOrder hK hσ I
  obtain ⟨v, hv⟩ :=
    TauCeti.NumberField.exists_im_algebraMap_ne_zero_of_not_isReal O.toSubalgebra hσ
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp
    (Submodule.mem_leftOrder_iff.mp (hmul v) _ τ.periodPair.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp
    (Submodule.mem_leftOrder_iff.mp (hmul v) _ τ.periodPair.ω₂_mem_lattice)
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hab hcd
  refine ⟨τ, c, d - a, -b, hj, ?_, ?_⟩
  · rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add] at hcd
    simp [← hcd] at hv
  · push_cast
    linear_combination τ * hcd - hab

/-- The elliptic invariant of any nonzero fractional ideal of an imaginary quadratic
order is an algebraic integer (Cox, Theorem 11.1(i)). -/
theorem isIntegral_jInvariant (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.nonzeroFractionalIdeals) :
    IsIntegral ℤ (O.jInvariant hK hσ I) := by
  obtain ⟨τ, a, b, c, hj, ha, hτ⟩ := exists_jInvariant_eq_j_and_quadratic_period hK hσ I
  rw [hj]
  exact TauCeti.ModularForm.isIntegral_j_of_quadratic ha hτ

end TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.GlobalNumberFields.IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
variable {σ : K →+* ℂ}

/-- The elliptic invariant of an ideal class is an algebraic integer. -/
theorem isIntegral_jInvariant (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : IdealClassMonoid O) :
    IsIntegral ℤ (c.jInvariant hK hσ) := by
  obtain ⟨I, rfl⟩ := mk_surjective O c
  rw [jInvariant_mk]
  exact NumberFieldOrder.isIntegral_jInvariant hK hσ I

end TauCeti.GlobalNumberFields.IdealClassMonoid
