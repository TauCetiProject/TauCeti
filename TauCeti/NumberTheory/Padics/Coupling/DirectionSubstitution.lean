/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.NormalForm
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import TauCeti.Analysis.Normed.Ring.Ultra
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Coupling divisibility under charged direction substitutions

After a linear change of variables, reduce the coupling modulo a divisor of `p`. Frobenius
then turns each powered row into a sum of pure powers, so only the contractions between a
powered row and its partner matter. For a substitution that keeps places and rows separate,
these contractions are multiples of the modulus either by a direction congruence or by a
positive power of `p` attached to one of the two directions (a charge). This gives the
coupling hypothesis for integrality of a substituted series in normal form.

The charged congruence is the one used by `New.dvd_subst_coupling_directionSubst_of_charges`
in `grh/src/New/Derivatives/Divisibility/Count.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace MvPowerSeries

variable {Φ c η R : Type*} [Fintype Φ] [Fintype c] [Fintype η] [CommRing R]

/-- In exponential characteristic `p`, the coefficients in the expansion of a coupling after
linear substitution are the contractions of the Frobenius-powered and partner columns.
The formula sums over ordered pairs of variables, even when their monomials coincide. -/
theorem subst_coupling_toMvPolynomial_eq_sum {p : ℕ} [ExpChar R p]
    (pr : ℕ → Φ → Φ) (e : ℕ) (A : Matrix (Φ × c) η R) :
    (coupling p pr e : MvPowerSeries (Φ × c) R).subst (fun x ↦ A.toMvPolynomial x) =
      ∑ i : η, ∑ j : η, C (∑ x : Φ × c, A x i ^ p ^ e * A (pr e x.1, x.2) j) *
        (X i ^ p ^ e * X j) := by
  let : ExpChar (MvPowerSeries η R) p := expChar_of_injective_ringHom C_injective p
  rw [subst_coupling A.hasSubst_toMvPolynomial]
  simp_rw [A.toMvPolynomial_eq_sum_smul_X, MvPolynomial.smul_eq_C_mul,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_mul,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
  simp only [sum_pow_char_pow p e, mul_pow, ← map_pow, Finset.sum_mul, Finset.mul_sum]
  -- Put the source column first, then move the original coordinate sum inside.
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Φ × c)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Φ × c)))]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Mapping the coefficients of a substituted coupling maps the entries of the substitution
matrix, without changing the exponent or the partner rule. -/
theorem map_subst_coupling_toMvPolynomial {S : Type*} [CommRing S] (f : R →+* S)
    (p : ℕ) (pr : ℕ → Φ → Φ) (e : ℕ) (A : Matrix (Φ × c) η R) :
    map f ((coupling p pr e : MvPowerSeries (Φ × c) R).subst
      (fun x ↦ (A.toMvPolynomial x : MvPowerSeries η R))) =
    (coupling p pr e : MvPowerSeries (Φ × c) S).subst
      (fun x ↦ ((A.map f).toMvPolynomial x : MvPowerSeries η S)) := by
  rw [map_subst A.hasSubst_toMvPolynomial, map_coupling]
  congr 1
  funext x
  ext n
  simp only [Matrix.toMvPolynomial_map, coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

/-- Divisibility of every contracted pair of columns gives coefficientwise divisibility of the
substituted coupling. The modulus may be any divisor of `p`, not just a maximal-ideal generator. -/
theorem C_dvd_subst_coupling_of_dvd_pairings {p : ℕ} (hp : p.Prime) {π : R}
    (hπ : π ∣ (p : R)) (pr : ℕ → Φ → Φ) (e : ℕ) (A : Matrix (Φ × c) η R)
    (hA : ∀ i j, π ∣ ∑ x : Φ × c, A x i ^ p ^ e * A (pr e x.1, x.2) j) :
    C π ∣ (coupling p pr e : MvPowerSeries (Φ × c) R).subst
      (fun x ↦ (A.toMvPolynomial x : MvPowerSeries η R)) := by
  by_cases hu : IsUnit π
  · exact (hu.map C).dvd
  let I : Ideal R := Ideal.span {π}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (fun h ↦ hu (Ideal.span_singleton_eq_top.mp h))
  have hqp : (p : R ⧸ I) = 0 := by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr hπ
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hqp
  have hpair (i j : η) : q (∑ x : Φ × c, A x i ^ p ^ e * A (pr e x.1, x.2) j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hA i j))
  rw [C_dvd_iff_dvd_coeff]
  intro d
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (?_ : q _ = 0))
  rw [← coeff_map, map_subst_coupling_toMvPolynomial]
  simp only [subst_coupling_toMvPolynomial_eq_sum, Matrix.map_apply, ← map_pow, ← map_mul,
    ← map_sum, hpair, map_zero, zero_mul, Finset.sum_const_zero]

end MvPowerSeries

namespace TauCeti

variable {Φ ρ κ ι R : Type*} [DecidableEq Φ] [DecidableEq ρ] [CommSemiring R]

/-- The rectangular substitution matrix for a family of directions `b`. The form at place `τ`,
row `r` and original coordinate `a` uses only variables in the same place and row. Its coefficient
at direction `i` is `p ^ (w τ r i)` times the `a`-coordinate of that direction. -/
def chargedDirectionMatrix (p : ℕ) (w : Φ → ρ → ι → ℕ) (b : Φ → ι → κ → R) :
    Matrix (Φ × (ρ × κ)) (Φ × (ρ × ι)) R :=
  Matrix.of fun x y ↦ if x.1 = y.1 ∧ x.2.1 = y.2.1 then
    (p : R) ^ w x.1 x.2.1 y.2.2 * b x.1 y.2.2 x.2.2 else 0

/-- The entry of the charged direction substitution vanishes off its place and row. -/
@[simp] theorem chargedDirectionMatrix_apply (p : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R) (x : Φ × (ρ × κ)) (y : Φ × (ρ × ι)) :
    chargedDirectionMatrix p w b x y = if x.1 = y.1 ∧ x.2.1 = y.2.1 then
      (p : R) ^ w x.1 x.2.1 y.2.2 * b x.1 y.2.2 x.2.2 else 0 := (rfl)

/-- Changing coefficient rings maps the direction entries and preserves the charges. -/
@[simp] theorem chargedDirectionMatrix_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (p : ℕ) (w : Φ → ρ → ι → ℕ) (b : Φ → ι → κ → R) :
    (chargedDirectionMatrix p w b).map f =
      chargedDirectionMatrix p w (fun τ i a ↦ f (b τ i a)) := by
  ext x y
  simp only [Matrix.map_apply, chargedDirectionMatrix_apply, apply_ite f, map_mul, map_pow,
    map_natCast, map_zero]

end TauCeti

namespace MvPowerSeries

open TauCeti

/-- Under the charged direction substitution, a coupling is divisible by the modulus `π` if
all direction pairings for which both charges are zero are divisible by `π`. Positive charges
supply divisibility automatically since `π` divides `p`. -/
theorem C_dvd_subst_coupling_of_charges {Φ ρ κ ι R : Type*} [Fintype Φ] [Fintype ρ] [Fintype κ]
    [Fintype ι] [DecidableEq Φ] [DecidableEq ρ] [CommRing R] {p : ℕ} (hp : p.Prime) {π : R}
    (hπ : π ∣ (p : R)) (pr : ℕ → Φ → Φ) (e : ℕ) (w : Φ → ρ → ι → ℕ)
    (b : Φ → ι → κ → R)
    (hb : ∀ τ r i j, w τ r i = 0 → w (pr e τ) r j = 0 →
      π ∣ ∑ a, b τ i a ^ p ^ e * b (pr e τ) j a) :
    C π ∣ (coupling p pr e : MvPowerSeries (Φ × (ρ × κ)) R).subst
      (fun x ↦ ((chargedDirectionMatrix p w b).toMvPolynomial x :
        MvPowerSeries (Φ × (ρ × ι)) R)) := by
  classical
  apply C_dvd_subst_coupling_of_dvd_pairings hp hπ
  rintro ⟨τ, r, i⟩ ⟨σ, s, j⟩
  simp only [Fintype.sum_prod_type, chargedDirectionMatrix_apply]
  -- Only the source block `(τ,r)` contributes, and the partner must be `(σ,s)`.
  simp only [ite_pow, zero_pow (pow_ne_zero _ hp.ne_zero), ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  by_cases h₁ : pr e τ = σ <;> by_cases h₂ : r = s <;>
    simp only [h₁, h₂, ite_true, ite_false, mul_zero, Finset.sum_const_zero, dvd_zero, mul_pow]
  subst σ
  subst s
  have hfactor : (∑ a, ((p : R) ^ w τ r i) ^ p ^ e * b τ i a ^ p ^ e *
      ((p : R) ^ w (pr e τ) r j * b (pr e τ) j a)) =
      (((p : R) ^ w τ r i) ^ p ^ e * (p : R) ^ w (pr e τ) r j) *
        ∑ a, b τ i a ^ p ^ e * b (pr e τ) j a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfactor]
  by_cases hi : w τ r i = 0
  · by_cases hj : w (pr e τ) r j = 0
    · exact (hb τ r i j hi hj).mul_left _
    · exact ((hπ.trans (dvd_pow_self _ hj)).mul_left _).mul_right _
  · exact (((hπ.trans (dvd_pow_self _ hi)).trans
      (dvd_pow_self _ (pow_ne_zero _ hp.ne_zero))).mul_right _).mul_right _

/-- Divisibility in the closed unit ball bounds the coefficients of the same substituted
coupling over the ambient normed ring. This is the norm bound used for theta jets. -/
theorem norm_coeff_subst_coupling_le_of_dvd {Φ c η K : Type*} [Fintype Φ] [Fintype c]
    [Fintype η] [SeminormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    {p : ℕ} {pr : ℕ → Φ → Φ} {e : ℕ} {π : Subring.unitClosedBall K}
    {A : Matrix (Φ × c) η (Subring.unitClosedBall K)}
    (h : C π ∣ (coupling p pr e : MvPowerSeries (Φ × c) (Subring.unitClosedBall K)).subst
      (fun x ↦ (A.toMvPolynomial x : MvPowerSeries η (Subring.unitClosedBall K))))
    (d : η →₀ ℕ) :
    ‖coeff d ((coupling p pr e : MvPowerSeries (Φ × c) K).subst (fun x ↦
      ((A.map (Subring.unitClosedBall K).subtype).toMvPolynomial x : MvPowerSeries η K)))‖ ≤
      ‖(π : K)‖ := by
  let f := (Subring.unitClosedBall K).subtype
  obtain ⟨u, hu⟩ := (C_dvd_iff_dvd_coeff _ _).mp h d
  have hmap := congrArg f hu
  rw [← coeff_map, map_subst_coupling_toMvPolynomial, map_mul] at hmap
  rw [hmap]
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Subring.mem_unitClosedBall.mp u.property))

end MvPowerSeries
