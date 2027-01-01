/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.Singularity
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Prime divisors of integral binary cubic discriminants

When a prime divides the discriminant, lifting a determinant-one substitution
from the residue field moves a multiple root to infinity. This puts the form in
the coordinates required by `Cubic.sq_dvd_discr_iff_of_dvd_a_of_dvd_b`.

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
  constructor
  · intro h
    let φ := Int.castRingHom (ZMod p)
    have hD : (P.map φ).discr = 0 := by
      rwa [Cubic.discr_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨s, hs⟩ := Cubic.discr_eq_zero_iff_exists_specialLinearGroup_smul.mp hD
    obtain ⟨g, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective s
    rw [SpecialLinearGroup.toGL_map, Cubic.smul_map] at hs
    exact ⟨_, by simpa only [Cubic.map_a, Cubic.map_b, φ, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd] using hs⟩
  · rintro ⟨g, ha, hb⟩
    exact dvd_discr_of_dvd_smul_a_of_dvd_smul_b ha hb

end Cubic
