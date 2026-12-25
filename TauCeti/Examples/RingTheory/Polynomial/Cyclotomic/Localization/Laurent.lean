/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete.Ext

/-!
# Checks for the localization of Laurent polynomials at all `1 - q ^ m`

The differential of the free resolution multiplies by the single factor `1 - q ^ (n + 1)`, and the
augmentation divides by the product of the first `n` factors. The localization at all `1 - q ^ m` is
not the zero ring over a nonzero ring, and it is not Habiro-complete: the identity is a nonzero
map out of it. By contrast, `R[q]/(q - 1)` is Habiro-complete, so it receives no nonzero map from
the localization of `R[q]` at all `q ^ m - 1`.
-/

universe u

open LaurentPolynomial Polynomial CategoryTheory

namespace TauCeti.Examples

open LaurentLocalization

section Resolution

variable (R : Type*) [CommRing R] (L : Type*) [CommRing L] [Algebra R[T;T⁻¹] L]
  [IsLocalization (denominators R) L]

-- The differential sends `e₂` to `e₂ - (1 - q³) e₃`, with the single factor `1 - q³` and not the
-- product `(1 - q) (1 - q²) (1 - q³)`.
example : differential R (Finsupp.single 2 1) =
    Finsupp.single 2 1 - Finsupp.single 3 (1 - T 3) := by
  simp

-- `(1 - q)²` is a denominator, and it divides `P₂ = (1 - q) (1 - q²)`.
example : (1 - T 1 : R[T;T⁻¹]) ^ 2 ∈ denominators R := by
  simpa using pow_mem (one_sub_T_mem_denominators R 0) 2

example : (1 - T 1 : R[T;T⁻¹]) ^ 2 ∣ (1 - T 1) * (1 - T 2) :=
  ⟨1 + T 1, by rw [show (T 2 : R[T;T⁻¹]) = T 1 * T 1 by rw [← T_add]; rfl]; ring⟩

-- The augmentation sends `e₀` to `1`.
example : augmentation R L (Finsupp.single 0 1) = 1 := by
  simp [IsLocalization.mk'_one]

-- The composite of the two maps vanishes: `1 / P₁ - (1 - q²) / P₂ = 0`.
example : augmentation R L (differential R (Finsupp.single 1 1)) = 0 :=
  (exact_differential_augmentation R L).apply_apply_eq_zero _

-- Over a nonzero ring no denominator is zero, and the localization is not zero.
example [Nontrivial R] : Nontrivial L :=
  (IsLocalization.injective L (denominators_le_nonZeroDivisors R)).nontrivial

end Resolution

section HabiroComplete

variable (R : Type u) [CommRing R]

-- The localization itself is not Habiro-complete: the identity is a nonzero endomorphism.
example (L : Type u) [CommRing L] [Algebra R[T;T⁻¹] L] [IsLocalization (denominators R) L]
    [Module R[X] L] [IsScalarTower R[X] R[T;T⁻¹] L] [Nontrivial R] : ¬IsHabiroComplete R L := by
  have := (IsLocalization.injective L (denominators_le_nonZeroDivisors R)).nontrivial
  rw [isHabiroComplete_iff_subsingleton_hom_and_subsingleton_ext_one_laurent L]
  exact fun h ↦ not_subsingleton (L →ₗ[R[T;T⁻¹]] L) h.1

-- The quotient `R[q]/(q - 1)` is Habiro-complete, so it receives no nonzero map from the
-- localization of `R[q]`.
example (L : Type u) [CommRing L] [Algebra R[X] L] [IsLocalization (xPowSubOneSubmonoid R) L] :
    Subsingleton (L →ₗ[R[X]] R[X] ⧸ Ideal.span {(X - 1 : R[X])}) := by
  refine ((isHabiroComplete_iff_subsingleton_hom_and_subsingleton_ext_one L _).1
    (.of_smul_eq_zero one_pos fun y ↦ ?_)).1
  induction y using Submodule.Quotient.induction_on with
  | H p =>
    rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end HabiroComplete

end TauCeti.Examples
