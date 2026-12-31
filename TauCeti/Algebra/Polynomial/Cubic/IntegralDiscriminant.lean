/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol.Discriminant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Prime divisors of integral binary cubic discriminants

When a prime divides the discriminant, lifting a determinant-one substitution
from the residue field moves a multiple root to infinity. In those coordinates
one can test divisibility by the square of the prime on the coefficients.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, §3.3, equations (23)–(24).
-/

public section

open Matrix

namespace Cubic

variable {P : Cubic ℤ} {p : ℕ} [Fact p.Prime]

/-- A prime divides the discriminant exactly when a unimodular integral substitution
makes the first two coefficients vanish modulo that prime. -/
theorem dvd_discr_iff_exists_smul :
    (p : ℤ) ∣ P.discr ↔ ∃ g : GL (Fin 2) ℤ, (p : ℤ) ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b := by
  let φ := Int.castRingHom (ZMod p)
  have hD : (p : ℤ) ∣ P.discr ↔ (P.map φ).discr = 0 := by
    rw [Cubic.discr_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hD]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Cubic.discr_eq_zero_iff_exists_specialLinearGroup_smul.mp h
    obtain ⟨g, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective s
    rw [SpecialLinearGroup.toGL_map, Cubic.smul_map] at hs
    exact ⟨_, by simpa only [Cubic.map_a, Cubic.map_b, φ, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd] using hs⟩
  · rintro ⟨g, ha, hb⟩
    rw [← Cubic.discr_smul_eq_zero_iff (GeneralLinearGroup.map φ g), Cubic.smul_map]
    rw [Cubic.discr, Cubic.map_a, Cubic.map_b, Int.coe_castRingHom,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb]
    ring

/-- With a multiple zero at infinity modulo a prime element `π`, the discriminant is
congruent to `-4 a c³` modulo `π²`. Thus the double-root case tests the leading
coefficient unless `π ∣ 2`. -/
theorem sq_dvd_discr_iff_of_dvd_a_of_dvd_b {R : Type*} [CommRing R] [IsDomain R]
    {P : Cubic R} {π : R} (hπ : Prime π) (ha : π ∣ P.a) (hb : π ∣ P.b) :
    π ^ 2 ∣ P.discr ↔ π ∣ 2 ∨ π ∣ P.c ∨ π ^ 2 ∣ P.a := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hmod : π ^ 2 ∣ P.discr - π * (-(2 ^ 2) * P.c ^ 3 * x) := by
    refine ⟨y ^ 2 * P.c ^ 2 - 4 * π * y ^ 3 * P.d - 27 * x ^ 2 * P.d ^ 2 +
      18 * x * y * P.c * P.d, ?_⟩
    rw [Cubic.discr, hx, hy]
    ring
  rw [dvd_iff_dvd_of_dvd_sub hmod, hx, sq π]
  simp only [mul_dvd_mul_iff_left hπ.ne_zero, hπ.dvd_mul, dvd_neg,
    hπ.dvd_pow_iff_dvd two_ne_zero, hπ.dvd_pow_iff_dvd three_ne_zero, or_assoc]

end Cubic
