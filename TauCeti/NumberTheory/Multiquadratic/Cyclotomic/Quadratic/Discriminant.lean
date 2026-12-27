/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.FundamentalDiscriminant
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Realizing a fundamental discriminant inside a number field

A primitive root of order `|D|` produces a square root of the fundamental discriminant `D`.
For `D ≠ 1`, adjoining the corresponding squarefree radicand's square root gives a quadratic
subfield with exactly that discriminant. The ambient field need not itself be cyclotomic.
-/

public section

open NumberField

namespace TauCeti.Multiquadratic

/-- A number field containing a primitive root of unity of order `|D|` has a
quadratic subfield of discriminant `D` for every fundamental discriminant `D ≠ 1`. -/
theorem exists_quadratic_subfield_of_isPrimitiveRoot {K : Type*} [Field K] [NumberField K]
    {D : ℤ} (hD : D.IsFundamentalDiscr) (hne : D ≠ 1) {ζ : K} (hζ : IsPrimitiveRoot ζ D.natAbs) :
    ∃ E : IntermediateField ℚ K, Module.finrank ℚ E = 2 ∧ discr E = D := by
  obtain ⟨y, -, hy⟩ := exists_mem_sq_eq_of_isFundamentalDiscr
    (Int.natAbs_pos.mpr hD.ne_zero) hζ IntermediateField.mem_top hD dvd_rfl
  obtain ⟨d, hd, rfl⟩ := isFundamentalDiscr_iff_exists_squarefree.mp hD
  have hnsq := hd.isSquare_intCast_rat_iff_eq_one.not.mpr
    (mt fundamentalDiscriminant_eq_one_iff.mpr hne)
  -- The fundamental discriminant is d or 4d. Rescale its root to a root of d.
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant d
  have hc0 : (c : K) ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hx : (y / c) ^ 2 = algebraMap ℤ K d := by
    rw [div_pow, hy, ← hcd, div_eq_iff (by positivity), algebraMap_int_eq, eq_intCast,
      Int.cast_mul, Int.cast_pow, mul_comm]
  refine ⟨IntermediateField.adjoin ℚ {y / c}, ?_,
    discr_adjoin_singleton_eq_fundamentalDiscriminant hd hx hnsq⟩
  rw [IsScalarTower.algebraMap_apply ℤ ℚ K] at hx
  exact IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hnsq

end TauCeti.Multiquadratic
