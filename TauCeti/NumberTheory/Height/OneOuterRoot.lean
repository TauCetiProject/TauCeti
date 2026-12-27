/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.House

import TauCeti.FieldTheory.Minpoly.IsConjRoot

/-!
# Mahler measure and house with one outer conjugate

For a real algebraic integer at least one, if every other conjugate lies in the closed unit
disc, both the Mahler measure and the house recover the number itself. This applies to both
Pisot and Salem numbers. In the product for the Mahler measure the distinguished conjugate
occurs exactly once by separability.

See C. Smyth, *The Mahler measure of algebraic numbers: a survey* (2008), §§5.1 and 8.1.
-/

public section

open Polynomial

namespace TauCeti

variable {x : ℝ}

/-- A real algebraic integer at least one is its own Mahler measure if every other conjugate
has modulus at most one. -/
theorem mahlerMeasure_eq_of_forall_ne_norm_le_one (hx : IsIntegral ℤ x) (h1 : 1 ≤ x)
    (h : ∀ z ∈ (minpoly ℤ x).aroots ℂ, z ≠ x → ‖z‖ ≤ 1) : mahlerMeasure x = x := by
  classical
  have hmem : (x : ℂ) ∈ (minpoly ℤ x).aroots ℂ :=
    (isConjRoot_algebraMap_iff_mem_minpoly_aroots_of_isIntegrallyClosed (K := ℚ) hx).mp .refl
  have hnd := nodup_aroots_minpoly_of_isIntegrallyClosed (K := ℚ) (T := ℂ) hx
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod, primitiveMinpoly_eq_minpoly_int hx,
    (minpoly.monic hx).leadingCoeff, Int.cast_one, one_mul,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx, aroots_map]
  rw [Multiset.prod_map_eq_pow_single (x : ℂ), Multiset.count_eq_one_of_mem hnd hmem, pow_one,
    Complex.norm_of_nonneg (zero_le_one.trans h1), max_eq_right h1]
  exact fun z hne hz ↦ max_eq_left (h z hz hne)

/-- Under the same conjugate bound the house also equals the distinguished real number. -/
theorem house_eq_of_forall_ne_norm_le_one (hx : IsIntegral ℤ x) (h1 : 1 ≤ x)
    (h : ∀ z ∈ (minpoly ℤ x).aroots ℂ, z ≠ x → ‖z‖ ≤ 1) : house x = x := by
  refine le_antisymm ((house_le_mahlerMeasure x).trans_eq
    (mahlerMeasure_eq_of_forall_ne_norm_le_one hx h1 h)) ?_
  have hle := norm_le_house (x := (x : ℂ)) (hx.algebraMap.tower_top (A := ℚ)).isAlgebraic
  rw [Complex.norm_of_nonneg (zero_le_one.trans h1), ← Complex.ofRealHom_eq_coe,
    house_map] at hle
  exact hle

end TauCeti
