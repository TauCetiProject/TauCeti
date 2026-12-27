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
# Realizing a fundamental discriminant in characteristic zero

A primitive root of order `|D|` produces a square root of the fundamental discriminant `D`.
For `D ≠ 1`, adjoining the corresponding squarefree radicand's square root gives a quadratic
subfield with exactly that discriminant. The ambient field need not itself be cyclotomic.
-/

public section

open NumberField TauCeti.Multiquadratic

namespace Int.IsFundamentalDiscr

/-- A characteristic-zero field containing a primitive root of unity of order `|D|` has a
quadratic subfield of discriminant `D` for every fundamental discriminant `D ≠ 1`. -/
theorem exists_quadratic_subfield_of_isPrimitiveRoot {K : Type*} [Field K] [CharZero K]
    {D : ℤ} (hD : D.IsFundamentalDiscr) (hne : D ≠ 1) {ζ : K} (hζ : IsPrimitiveRoot ζ D.natAbs) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E), Module.finrank ℚ E = 2 ∧ discr E = D := by
  obtain ⟨y, -, hy⟩ := exists_mem_sq_eq_of_isFundamentalDiscr
    (Int.natAbs_pos.mpr hD.ne_zero) hζ IntermediateField.mem_top hD dvd_rfl
  obtain ⟨d, hd, rfl⟩ := isFundamentalDiscr_iff_exists_squarefree.mp hD
  have hnsq := hd.isSquare_intCast_rat_iff_eq_one.not.mpr
    (mt fundamentalDiscriminant_eq_one_iff.mpr hne)
  have hdK : IsSquare (d : K) := by
    have h := isSquare_fundamentalDiscriminant_div_iff d (1 : K)
    rw [div_one, div_one] at h
    exact h.mp ((isSquare_iff_exists_sq _).mpr ⟨y, hy.symm⟩)
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp hdK
  have he : x ^ 2 = algebraMap ℤ K d := by simpa using hx.symm
  have hr := he
  rw [IsScalarTower.algebraMap_apply ℤ ℚ K] at hr
  have hi : IsIntegral ℚ x := IsIntegral.of_pow (n := 2) (by norm_num) (by
    rw [hr]
    exact isIntegral_algebraMap)
  let _ : NumberField (IntermediateField.adjoin ℚ {x}) :=
    { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hi }
  exact ⟨IntermediateField.adjoin ℚ {x}, inferInstance,
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr hnsq,
    discr_adjoin_singleton_eq_fundamentalDiscriminant hd he hnsq⟩

end Int.IsFundamentalDiscr
