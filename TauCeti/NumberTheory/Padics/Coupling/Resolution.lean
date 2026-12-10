/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Dvd

/-!
# Couplings from a resolution of the identity

In characteristic `p`, the Frobenius powers of a linear form are sums of powers of individual
variables. If the powered coefficients are those of the dual frame at the partner coordinates,
the resolution of the identity contracts the resulting sum to the coupling. Reduction modulo
a divisor of `p` gives the corresponding congruence of integral power series, including the
higher Frobenius powers that occur in the exponent of a product of theta functions.

The congruence comes from `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling` in
`grh/src/New/Derivatives/FormalGroup/ThetaProducts.lean` of lsernau/grh-lean at `72fead1`.

Summing over the exponents of a theta product, `TauCeti.Coupling.C_dvd_sum_subst_sub_couplingSum`
shows that the weighted sum of a one-variable exponent `G`, substituted along the linear forms of
the resolution, is congruent modulo `π` to the coupling sum. This needs `G` to agree with the
one-variable coupling exponent modulo `π`, and the resolution identity and Frobenius partner
congruences to hold modulo `π`. It is `New.dvd_sum_subst_sub_couplingSum` in the same file, and
is adapted from Tau Ceti PR #48930 by sqrt-of-2.
-/

public section

namespace MvPowerSeries

variable {Φ c ι : Type*} [Fintype Φ] [Fintype c] [Fintype ι] [DecidableEq (Φ × c)]

/-- In exponential characteristic `p`, a weighted resolution of the identity whose dual
coefficients are Frobenius partners turns the weighted sum of powers of the linear forms into a
coupling power. Here `a` consists of coefficients of the forms, `b` of the dual vectors, and `m`
of their multiplicities. -/
theorem sum_natCast_mul_linearForm_pow_eq_coupling_pow {R : Type*} [CommRing R] {p : ℕ}
    [ExpChar R p] {pr : ℕ → Φ → Φ} {e : ℕ} (j : ℕ)
    {a b : ι → Φ × c → R} {m : ι → ℕ}
    (hres : ∀ x y, ∑ i, (m i : R) * b i x * a i y = if x = y then 1 else 0)
    (hpartner : ∀ i x, a i x ^ p ^ e = b i (pr e x.1, x.2)) :
    ∑ i, (m i : MvPowerSeries (Φ × c) R) *
        ((∑ x, C (a i x) * X x) ^ p ^ e * (∑ x, C (a i x) * X x)) ^ p ^ j =
      coupling p pr e ^ p ^ j := by
  let L (i : ι) : MvPowerSeries (Φ × c) R := ∑ y, C (a i y) * X y
  have resolve (x : Φ × c) : ∑ i, C ((m i : R) * b i x) * L i = X x := by
    simp only [L, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, hres, apply_ite C, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have partner (i : ι) : L i ^ p ^ e = ∑ x, C (b i (pr e x.1, x.2)) * X x ^ p ^ e := by
    simp only [L, sum_pow_char_pow p e, mul_pow, ← map_pow, hpartner]
  have h : ∑ i, (m i : MvPowerSeries (Φ × c) R) * (L i ^ p ^ e * L i) = coupling p pr e := by
    simp only [partner, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, coupling_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← resolve (pr e x.1, x.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_natCast]
    ac_rfl
  have hpow := congrArg (iterateFrobenius (MvPowerSeries (Φ × c) R) p j) h
  rw [map_sum, iterateFrobenius_def] at hpow
  rw [← hpow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_natCast, iterateFrobenius_def]

/-- A weighted resolution with Frobenius partners modulo a divisor `π` of `p` gives the
coupling congruence modulo `π` in every coefficient. The identity only needs to be resolved
modulo `π`; no reduction modulo the maximal ideal is used. -/
theorem C_dvd_sum_sub_coupling_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {π : R} (hπ : π ∣ (p : R)) {pr : ℕ → Φ → Φ} {e : ℕ} (j : ℕ)
    {a b : ι → Φ × c → R} {m : ι → ℕ}
    (hres : ∀ x y, π ∣ (∑ i, (m i : R) * b i x * a i y) - (if x = y then 1 else 0))
    (hpartner : ∀ i x, π ∣ a i x ^ p ^ e - b i (pr e x.1, x.2)) :
    C π ∣ (∑ i, (m i : MvPowerSeries (Φ × c) R) *
      ((∑ x, C (a i x) * X x) ^ p ^ e * (∑ x, C (a i x) * X x)) ^ p ^ j) -
        coupling p pr e ^ p ^ j := by
  refine C_dvd_of_map_mk_eq_zero_of_prime hp hπ ?_
  intro hchar
  let I : Ideal R := Ideal.span {π}
  set q : R →+* R ⧸ I := Ideal.Quotient.mk (Ideal.span {π})
  let : ExpChar (R ⧸ I) p := .prime hp
  have hqres (x y : Φ × c) :
      ∑ i, (m i : R ⧸ I) * q (b i x) * q (a i y) = if x = y then 1 else 0 := by
    have h := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hres x y))
    simpa [q, apply_ite] using h
  have hqpartner (i : ι) (x : Φ × c) :
      q (a i x) ^ p ^ e = q (b i (pr e x.1, x.2)) := by
    have h := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hpartner i x))
    simpa [q] using h
  simp only [map_sub, map_sum, map_mul, map_pow, map_natCast, map_C, map_X, map_coupling,
    sum_natCast_mul_linearForm_pow_eq_coupling_pow j hqres hqpartner, sub_self]

end MvPowerSeries

namespace TauCeti.Coupling

open _root_.MvPowerSeries

/-- The weighted sum of exponents substituted along a resolution is congruent to the coupling
sum. It suffices that the resolution identity and the Frobenius partner congruences hold modulo
`π`, where `π` divides the prime `p`. The input exponent `G` need only agree with the
one-variable coupling exponent modulo `π`. -/
theorem C_dvd_sum_subst_sub_couplingSum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {Φ c ι : Type*} [Fintype Φ] [Fintype c] [Fintype ι] [DecidableEq (Φ × c)]
    {p : ℕ} (hp : p.Prime) {π : R} (hπ : π ∣ (p : R)) {S : Set ℕ} {pr : ℕ → Φ → Φ}
    {l : ℕ → ℕ → R} {a b : ι → Φ × c → R} {m : ι → ℕ} {G : PowerSeries R}
    (hG : PowerSeries.C π ∣ G - couplingExponent p S l)
    (hres : ∀ x y, π ∣ (∑ i, (m i : R) * b i x * a i y) - (if x = y then 1 else 0))
    (hpartner : ∀ e ∈ S, ∀ i x, π ∣ a i x ^ p ^ e - b i (pr e x.1, x.2)) :
    C π ∣ (∑ i, m i • G.subst (∑ x, C (a i x) * X x)) - couplingSum p S pr l := by
  classical
  let L (i : ι) : MvPowerSeries (Φ × c) R := ∑ x, C (a i x) * X x
  let E := couplingExponent p S l
  have hL (i : ι) : constantCoeff (L i) = 0 := by simp [L]
  have hsubst (i : ι) : C π ∣ G.subst (L i) - E.subst (L i) := by
    let hs := PowerSeries.HasSubst.of_constantCoeff_zero (hL i)
    simpa only [PowerSeries.coe_substAlgHom, PowerSeries.subst_sub hs, PowerSeries.subst_C]
      using map_dvd (PowerSeries.substAlgHom (R := R) hs) hG
  have hdiff : C π ∣ (∑ i, m i • G.subst (L i)) - ∑ i, m i • E.subst (L i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← nsmul_sub, nsmul_eq_mul]
    exact dvd_mul_of_dvd_right (hsubst i) _
  rw [← sub_add_sub_cancel (∑ i, m i • G.subst (L i)) (∑ i, m i • E.subst (L i))]
  refine dvd_add hdiff ?_
  rw [C_dvd_iff_dvd_coeff]
  intro d
  simp only [map_sub, map_sum, map_nsmul, E, coeff_subst_couplingExponent hp.one_lt (hL _),
    coeff_couplingSum hp.one_lt]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have h := (C_dvd_iff_dvd_coeff _ _).mp
    (C_dvd_sum_sub_coupling_pow hp hπ x.2 hres (hpartner x.1 x.1.property)) d
  simp only [map_sub, map_sum, ← nsmul_eq_mul, map_nsmul] at h
  simp only [coeff_smul, nsmul_eq_mul, mul_left_comm (↑(m _) : R), ← Finset.mul_sum, ← mul_sub]
  simpa only [nsmul_eq_mul, L] using dvd_mul_of_dvd_right h (l x.1 x.2)

end TauCeti.Coupling
