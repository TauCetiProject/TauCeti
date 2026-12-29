/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.NumberTheory.ModularForms.QExpansion.PolynomialRelation
import TauCeti.NumberTheory.ModularForms.QExpansion.Scale

/-!
# The formal modular equation

Let `j(q) = q⁻¹ + 744 + ⋯` be the `j`-invariant of the Tate curve over the Laurent series `R⸨q⸩`
of a commutative ring `R`. A polynomial relation with integer coefficients between the functions
`j(τ)` and `j(nτ)` on the upper half-plane is a relation between their `q`-expansions `j(q)` and
`j(q ^ n)`. These have integer coefficients, so the relation holds in `ℤ⸨q⸩`, and therefore in
`R⸨q⸩` for every `R`, whatever its characteristic.

The modular polynomial `Φ_n` gives `Φ_n(j(q), j(q ^ n)) = 0`. Since `Φ_n` is monic in its second
variable, `j(q ^ n)` is integral over every ring of coefficients containing `j(q)`.

## Main results

* `TauCeti.ModularForm.aevalAeval_tateCurveLaurent_j_eq_zero_of_forall`: integral relations between
  `j(τ)` and `j(nτ)` hold between `j(q)` and `j(q ^ n)` over every commutative ring.
* `TauCeti.ModularForm.aevalAeval_tateCurveLaurent_j_modularPolynomial`: the formal modular
  equation `Φ_n(j(q), j(q ^ n)) = 0`.
* `TauCeti.ModularForm.isIntegral_expand_tateCurveLaurent_j`: `j(q ^ n)` is integral over `j(q)`.
-/

public section

open Polynomial UpperHalfPlane
open scoped LaurentSeries MatrixGroups Polynomial.Bivariate

namespace TauCeti.ModularForm

variable (R : Type*) [CommRing R]

/-- Evaluation of an integral polynomial at `(j(q), j(q ^ n))` commutes with the change of
coefficients from `ℤ`. -/
private theorem mapRingHom_aevalAeval_tateCurveLaurent_j (n : ℕ+) (P : ℤ[X][Y]) :
    HahnSeries.mapRingHom (Int.castRingHom R)
      (aevalAeval (tateCurveLaurent ℤ).j (LaurentSeries.expand ℤ n (tateCurveLaurent ℤ).j) P) =
        aevalAeval (tateCurveLaurent R).j (LaurentSeries.expand R n (tateCurveLaurent R).j) P := by
  simpa only [mapRingHom_id, map_id, LaurentSeries.mapRingHom_expand,
    mapRingHom_tateCurveLaurent_j] using
    Polynomial.map_aevalAeval_eq_aevalAeval_map (φ := RingHom.id ℤ)
      (HahnSeries.mapRingHom (Int.castRingHom R)) (Subsingleton.elim _ _) (tateCurveLaurent ℤ).j
      (LaurentSeries.expand ℤ n (tateCurveLaurent ℤ).j) P

/-- **Integral relations between `j(τ)` and `j(nτ)` hold formally.** A polynomial with integer
coefficients that vanishes at `(j(τ), j(nτ))` for all `τ` in the upper half-plane vanishes at
`(j(q), j(q ^ n))` in the Laurent series over every commutative ring. -/
theorem aevalAeval_tateCurveLaurent_j_eq_zero_of_forall (n : ℕ+) {P : ℤ[X][Y]}
    (h : ∀ τ : ℍ, aevalAeval (j τ) (j (scaleGL (n : ℕ) • τ)) P = 0) :
    aevalAeval (tateCurveLaurent R).j (LaurentSeries.expand R n (tateCurveLaurent R).j) P = 0 := by
  -- Over `ℂ` the relation is the one between the `q`-expansions.
  have hC : aevalAeval (tateCurveLaurent ℂ).j
      (LaurentSeries.expand ℂ n (tateCurveLaurent ℂ).j) P = 0 := by
    have := UpperHalfPlane.aevalAeval_laurentQExpansion_eq_zero_of_forall
      meromorphicAt_cuspFunction_j
      (UpperHalfPlane.meromorphicAt_cuspFunction_scaleGL_of_mul_eq (d := n) (e := n) (h' := 1)
        periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j rfl)
      (P.map (mapRingHom (algebraMap ℤ ℂ))) fun τ ↦ by
        rw [Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _), h τ]
    rwa [Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _),
      UpperHalfPlane.laurentQExpansion_scaleGL_of_mul_eq one_pos periodic_j_comp_ofComplex
        meromorphicAt_cuspFunction_j rfl, ← tateCurveLaurent_j_eq_laurentQExpansion_j] at this
  have hZ := HahnSeries.mapRingHom_injective (Γ := ℤ) (f := Int.castRingHom ℂ) Int.cast_injective
    ((mapRingHom_aevalAeval_tateCurveLaurent_j ℂ n P).trans (hC.trans (map_zero _).symm))
  rw [← mapRingHom_aevalAeval_tateCurveLaurent_j, hZ, map_zero]

/-- **The formal modular equation** `Φ_n(j(q), j(q ^ n)) = 0`, over every commutative ring. -/
theorem aevalAeval_tateCurveLaurent_j_modularPolynomial (n : ℕ+) :
    aevalAeval (tateCurveLaurent R).j (LaurentSeries.expand R n (tateCurveLaurent R).j)
      (modularPolynomial n) = 0 :=
  aevalAeval_tateCurveLaurent_j_eq_zero_of_forall R n aevalAeval_j_scaleGL_smul_modularPolynomial

/-- **`j(q ^ n)` is integral over `j(q)`**: it is integral over every ring `A` of Laurent series
containing `j(q)`, as a root of the monic modular polynomial. -/
theorem isIntegral_expand_tateCurveLaurent_j {A : Type*} [CommRing A] [Algebra A R⸨X⸩] {a : A}
    (ha : algebraMap A R⸨X⸩ a = (tateCurveLaurent R).j) (n : ℕ+) :
    IsIntegral A (LaurentSeries.expand R n (tateCurveLaurent R).j) := by
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := A) (A := R⸨X⸩) fun _ ↦ by simp
  refine ⟨(modularPolynomial n).map (aeval a : ℤ[X] →ₐ[ℤ] A).toRingHom,
    (monic_modularPolynomial n).map _, ?_⟩
  rw [← aeval_def, aeval_map_aeval, ha, aevalAeval_tateCurveLaurent_j_modularPolynomial]

end TauCeti.ModularForm
