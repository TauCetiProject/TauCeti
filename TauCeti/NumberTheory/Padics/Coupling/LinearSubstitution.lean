/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Couplings under linear substitution

Frobenius expands a substituted coupling into contractions of powered and partner columns.
If all contractions vanish modulo a divisor of a prime, so does the substituted coupling.
Divisibility in the closed unit ball gives a coefficient norm bound in the ambient ring.

The expansion and pairing criterion adapt `New.dvd_subst_coupling` in
`grh/src/New/Derivatives/Divisibility/Count.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace MvPowerSeries

/-- Mapping the coefficients of a matrix substitution maps both the series and the matrix. -/
theorem map_subst_toMvPolynomial {σ η R S : Type*} [Finite σ] [Fintype η]
    [CommRing R] [CommRing S] (f : R →+* S) (F : MvPowerSeries σ R) (A : Matrix σ η R) :
    map f (F.subst (fun x ↦ (A.toMvPolynomial x : MvPowerSeries η R))) =
      (map f F).subst (fun x ↦ ((A.map f).toMvPolynomial x : MvPowerSeries η S)) := by
  rw [map_subst A.hasSubst_toMvPolynomial]
  congr 1
  funext x
  ext n
  simp only [Matrix.toMvPolynomial_map, coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

/-- In exponential characteristic `p`, the coefficients in the expansion of a coupling after
linear substitution are the contractions of the Frobenius-powered and partner columns.
The formula sums over ordered pairs of variables, even when their monomials coincide. -/
theorem subst_coupling_toMvPolynomial_eq_sum {Φ c η R : Type*} [Fintype Φ] [Fintype c]
    [Fintype η] [CommRing R] {p : ℕ} [ExpChar R p]
    (pr : ℕ → Φ → Φ) (e : ℕ) (A : Matrix (Φ × c) η R) :
    (coupling p pr e : MvPowerSeries (Φ × c) R).subst (fun x ↦ A.toMvPolynomial x) =
      ∑ i : η, ∑ j : η, C (∑ x : Φ × c, A x i ^ p ^ e * A (pr e x.1, x.2) j) *
        (X i ^ p ^ e * X j) := by
  let : ExpChar (MvPowerSeries η R) p := expChar_of_injective_ringHom C_injective p
  have hrow (x : Φ × c) : (A.toMvPolynomial x : MvPowerSeries η R) =
      ∑ i, C (A x i) * X i := by
    rw [A.toMvPolynomial_eq_sum_smul_X]
    simp only [MvPolynomial.smul_eq_C_mul]
    change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
    simp only [map_sum, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C, MvPolynomial.coe_X]
  rw [subst_coupling A.hasSubst_toMvPolynomial]
  calc
    _ = ∑ x : Φ × c, ∑ i : η, ∑ j : η,
        C (A x i ^ p ^ e) * X i ^ p ^ e * (C (A (pr e x.1, x.2) j) * X j) := by
      simp_rw [hrow, sum_pow_char_pow p e, mul_pow, ← map_pow, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : η, ∑ j : η, ∑ x : Φ × c,
        C (A x i ^ p ^ e) * X i ^ p ^ e * (C (A (pr e x.1, x.2) j) * X j) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Φ × c)))]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = _ := by
      simp only [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun x _ ↦ by rw [map_mul]; ring

/-- Divisibility of every contracted pair of columns gives coefficientwise divisibility of the
substituted coupling. The modulus may be any divisor of `p`, not just a maximal-ideal generator. -/
theorem C_dvd_subst_coupling_of_dvd_pairings {Φ c η R : Type*} [Fintype Φ] [Fintype c]
    [Fintype η] [CommRing R] {p : ℕ} (hp : p.Prime) {π : R}
    (hπ : π ∣ (p : R)) (pr : ℕ → Φ → Φ) (e : ℕ) (A : Matrix (Φ × c) η R)
    (hA : ∀ i j, π ∣ ∑ x : Φ × c, A x i ^ p ^ e * A (pr e x.1, x.2) j) :
    C π ∣ (coupling p pr e : MvPowerSeries (Φ × c) R).subst
      (fun x ↦ (A.toMvPolynomial x : MvPowerSeries η R)) := by
  refine C_dvd_of_map_mk_eq_zero_of_prime hp hπ ?_
  intro hchar
  let I : Ideal R := Ideal.span {π}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let : ExpChar (R ⧸ I) p := .prime hp
  have hpair (i j : η) : q (∑ x : Φ × c, A x i ^ p ^ e * A (pr e x.1, x.2) j) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (hA i j)
  change map q _ = 0
  rw [map_subst_toMvPolynomial, map_coupling, subst_coupling_toMvPolynomial_eq_sum]
  simp only [Matrix.map_apply, ← map_pow, ← map_mul, ← map_sum, hpair, map_zero, zero_mul,
    Finset.sum_const_zero]

/-- Divisibility by `C π` bounds the coefficients after mapping to a seminormed ring,
provided the coefficient homomorphism takes values in the closed unit ball. -/
theorem norm_coeff_map_le_of_C_dvd {η R K : Type*} [CommSemiring R] [SeminormedCommRing K]
    (f : R →+* K) (hf : ∀ u, ‖f u‖ ≤ 1) {π : R} {F : MvPowerSeries η R}
    (h : C π ∣ F) (d : η →₀ ℕ) : ‖coeff d (map f F)‖ ≤ ‖f π‖ := by
  obtain ⟨u, hu⟩ := (C_dvd_iff_dvd_coeff _ _).mp h d
  rw [coeff_map, hu, map_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hf u))

end MvPowerSeries
