/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The Galois character of the Dirichlet character of conductor `4`

The character `χ₄` of `(ℤ/4)ˣ` (Mathlib's `ZMod.χ₄`) read as a character of `G_ℚ` through
`DirichletCharacter.toGalois` sends an arithmetic Frobenius at a prime `p ≡ 1 mod 4` to `1`, one
at a prime `p ≡ 3 mod 4` to `-1`, and every complex conjugation to `χ₄(-1) = -1`. In particular
`Frob_5 ↦ 1` and `Frob_3 ↦ -1`. These are the values that fix the arithmetic normalisation of
`DirichletCharacter.toGalois`: the character of `ℚ(i)/ℚ` is trivial exactly at the primes that
split in `ℚ(i)`, and is odd. Since `χ₄` is stated as a `MulChar (ZMod 4) ℤ`, the Galois character
is written `DirichletCharacter.toGalois χ₄ ℚ` rather than with dot notation.
-/

public section

open NumberField IsDedekindDomain ZMod

namespace TauCeti.Examples.DirichletGaloisCharacter

variable {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))}
  {σ : Field.absoluteGaloisGroup ℚ}

/-- A prime `Q` of `O` above a place `v` of `ℚ` whose norm does not divide `N` does not contain
`N`. -/
private theorem natCast_notMem (hQv : Q.under (𝓞 ℚ) = v.asIdeal) {N : ℕ}
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) : (N : integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)) ∉ Q := by
  intro hN
  apply hv
  rw [← Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, ← hQv, Ideal.mem_comap,
    map_natCast]
  exact hN

/-- An odd norm of a place of `ℚ` does not divide `4`. -/
private theorem not_absNorm_dvd_four (hv : Ideal.absNorm v.asIdeal % 2 = 1) :
    ¬Ideal.absNorm v.asIdeal ∣ 4 := by
  intro h
  have hne : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
  have hle := Nat.le_of_dvd (by norm_num) h
  interval_cases Ideal.absNorm v.asIdeal <;> simp_all

/-- `χ₄(Frob_p) = 1` for `p ≡ 1 mod 4`; for instance `χ₄(Frob_5) = 1`. -/
theorem coe_toGalois_χ₄_of_mod_four_eq_one (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : Ideal.absNorm v.asIdeal % 4 = 1) (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q) :
    (DirichletCharacter.toGalois χ₄ ℚ σ : ℤ) = 1 := by
  rw [DirichletCharacter.coe_toGalois_eq_apply_absNorm χ₄ hσ
    (natCast_notMem hQv (not_absNorm_dvd_four (by omega))), hQv]
  exact χ₄_nat_one_mod_four hv

/-- `χ₄(Frob_p) = -1` for `p ≡ 3 mod 4`; for instance `χ₄(Frob_3) = -1`. -/
theorem coe_toGalois_χ₄_of_mod_four_eq_three (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : Ideal.absNorm v.asIdeal % 4 = 3) (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q) :
    (DirichletCharacter.toGalois χ₄ ℚ σ : ℤ) = -1 := by
  rw [DirichletCharacter.coe_toGalois_eq_apply_absNorm χ₄ hσ
    (natCast_notMem hQv (not_absNorm_dvd_four (by omega))), hQv]
  exact χ₄_nat_three_mod_four hv

/-- `χ₄(c) = -1` for every complex conjugation `c ∈ G_ℚ`. -/
theorem coe_toGalois_χ₄_of_isConj {ι : AlgebraicClosure ℚ →+* ℂ}
    (hσ : ComplexEmbedding.IsConj ι σ) : (DirichletCharacter.toGalois χ₄ ℚ σ : ℤ) = -1 := by
  rw [DirichletCharacter.coe_toGalois_eq_apply_neg_one_of_isConj χ₄ ℚ hσ]
  simpa using χ₄_int_three_mod_four (n := -1) (by decide)

end TauCeti.Examples.DirichletGaloisCharacter
