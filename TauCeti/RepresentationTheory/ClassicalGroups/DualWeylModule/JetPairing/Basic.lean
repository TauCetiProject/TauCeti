/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Data.Finsupp.Factorial
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# Positivity and factorial upper bound for the jet (Fock) self-pairing of bideterminants

On the polynomial model of dual Weyl modules, `MvPolynomial.jetPairing` serves as the Fock
(contravariant) pairing. Positivity and explicit size bounds for the self-pairing of bideterminants
supply the denominator positivity and growth estimates needed in Gram-matrix and integrality bounds
for dual Weyl modules.

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, the highest-weight
bideterminant `v_μ := bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))` is
nonzero over any nontrivial commutative ring (`bideterminant_highestWeight_ne_zero`), so its jet
self-pairing is strictly positive over any commutative linearly ordered strict ordered ring
(`TauCeti.DualWeylModule.jetPairing_bideterminant_highestWeight_pos`). Moreover, expanding the
column minors of any filling `T` over permutations (`bideterminant_eq_sum_monomial`) bounds the jet
self-pairing of `bideterminant R μ hμ T` by `(μ.card ! : R) ^ 3`
(`TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_factorial_cube`), and hence by
`((L : R) ^ L) ^ 3` whenever `μ.card ≤ L`
(`TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_pow_three`).

## Main definitions

* `TauCeti.DualWeylModule.jetPairingMatrix`: the matrix of jet pairings of the standard
  bideterminant basis.
* `TauCeti.DualWeylModule.hookNumber`: the hook number, the jet self-pairing of the highest-weight
  standard bideterminant.

## Main results

* `TauCeti.DualWeylModule.jetPairing_bideterminant_highestWeight_pos`: `0 < jetPairing v_μ v_μ`.
* `TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_factorial_cube`: self-pairing
  `≤ (μ.card ! : R) ^ 3`.
* `TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_pow_three`: self-pairing
  `≤ ((L : R) ^ L) ^ 3` for `μ.card ≤ L`.
* `TauCeti.DualWeylModule.map_jetPairing_bideterminant`,
  `TauCeti.DualWeylModule.jetPairingMatrix_map`, and `TauCeti.DualWeylModule.hookNumber_map`:
  base change of bideterminant jet pairings, the jet-pairing matrix, and the hook number along any
  ring homomorphism.
* `TauCeti.DualWeylModule.hookNumber_ne_zero`: `hookNumber R μ hN hμ ≠ 0` in every commutative ring
  of characteristic zero.
* `TauCeti.DualWeylModule.jetPairingMatrix_mul_schurMatrix_transpose`: for a rectangular row map
  `g`, the jet-pairing matrices satisfy `F * (schurMatrix μ g)ᵀ = schurMatrix μ gᵀ * F'`.
* `TauCeti.DualWeylModule.star_dotProduct_jetPairingMatrix_mulVec`: the quadratic-form coordinates
  come from the jet pairing with the coefficients of the first polynomial conjugated.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): the contravariant form on Weyl modules.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/GLn/SchurModule/WeylKernel.lean` (`New.hookNumber_pos`,
`New.fockPairing_tableauPoly_le`, `New.hookNumber_le`), for multi-coloured tableaux over `ℤ`.
-/

public section

open MvPolynomial Finset Nat
open scoped Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} {N n : ℕ}

variable (R) in
/-- **Positivity of the jet self-pairing of the highest-weight bideterminant.** Over any
commutative linearly ordered strict ordered ring, `0 < jetPairing v_μ v_μ`. -/
theorem jetPairing_bideterminant_highestWeight_pos [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    0 < jetPairing (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
      (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)) :
        MvPowerSeries (Fin N × Fin n) R) :=
  jetPairing_self_pos (bideterminant_highestWeight_ne_zero R μ hN hμ)

variable (R) in
/-- **Factorial cube upper bound.** Over any commutative partially ordered ring, the jet
self-pairing of `bideterminant R μ hμ T` is at most `(μ.card ! : R) ^ 3`. -/
theorem jetPairing_bideterminant_self_le_factorial_cube [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T : MvPowerSeries (Fin N × Fin n) R) ≤ (μ.card ! : R) ^ 3 := by
  classical
  let S : Type := ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))
  -- Count the terms in the permutation expansion: `|S| = ∏ j, (μ.colLen j)! ≤ (μ.card)!`.
  have hS : (Fintype.card S : R) ≤ (μ.card ! : R) := Nat.mono_cast <| by
    simpa [S, Fintype.card_perm, YoungDiagram.sum_colLen_eq_card μ le_rfl] using
      Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.prod_factorial_dvd_factorial_sum Finset.univ fun j : Fin (μ.rowLen 0) ↦ μ.colLen j)
  -- Expand both factors and bound each monomial pair by `(μ.card)!`.
  rw [bideterminant_eq_sum_monomial R μ hμ T, map_sum, LinearMap.sum_apply]
  simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  calc ∑ s : S, ∑ t : S,
        jetPairing (monomial (bideterminantExponent μ hμ T s) ((bideterminantSign μ s : ℤ) : R))
          (MvPolynomial.coeToMvPowerSeries.ringHom
            (monomial (bideterminantExponent μ hμ T t) ((bideterminantSign μ t : ℤ) : R)))
    _ ≤ ∑ _s : S, ∑ _t : S, (μ.card ! : R) :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ by
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← degree_bideterminantExponent μ hμ T s]
        exact jetPairing_monomial_monomial_le _ _ _ _
    _ = (Fintype.card S : R) * (Fintype.card S : R) * (μ.card ! : R) := by simp [mul_assoc]
    _ ≤ (μ.card ! : R) ^ 3 := by
      rw [pow_three, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hS hS (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable (R) in
/-- **Polynomial-exponential upper bound.** If `μ.card ≤ L`, then for every filling `T` of `μ`, the
jet self-pairing of `bideterminant R μ hμ T` is at most `((L : R) ^ L) ^ 3`. -/
theorem jetPairing_bideterminant_self_le_pow_three [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) {L : ℕ} (hL : μ.card ≤ L) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T : MvPowerSeries (Fin N × Fin n) R) ≤ ((L : R) ^ L) ^ 3 := by
  have hfac : (μ.card ! : R) ≤ (L : R) ^ L := by
    rw [← Nat.cast_pow]
    exact Nat.mono_cast ((Nat.factorial_le hL).trans (Nat.factorial_le_pow L))
  exact (jetPairing_bideterminant_self_le_factorial_cube R μ hμ T).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 3)

/-- Base change of the jet pairing of two bideterminants along any ring homomorphism
`f : R →+* S`. -/
theorem map_jetPairing_bideterminant [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (T U : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    f (jetPairing (bideterminant R μ hμ T)
        (bideterminant R μ hμ U : MvPowerSeries (Fin N × Fin n) R)) =
      jetPairing (bideterminant S μ hμ T)
        (bideterminant S μ hμ U : MvPowerSeries (Fin N × Fin n) S) := by
  rw [map_jetPairing f, map_bideterminant]
  congr 1
  ext d
  rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    ← map_bideterminant R f, MvPolynomial.coeff_map]

/-- The **jet-pairing (Fock) matrix** of the standard bideterminant basis: its `(T, U)` entry is
`MvPolynomial.jetPairing b_T b_U`. -/
noncomputable def jetPairingMatrix (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n) : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R :=
  Matrix.of fun T U ↦
    jetPairing (bideterminant R μ hμ (ssytFilling T))
      (bideterminant R μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) R)

/-- Entry formula for `jetPairingMatrix`. -/
@[simp]
theorem jetPairingMatrix_apply [CommRing R] {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (T U : BoundedSSYT N μ) :
    jetPairingMatrix R N μ hμ T U =
      jetPairing (bideterminant R μ hμ (ssytFilling T))
        (bideterminant R μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) R) :=
  (rfl)

/-- Base change of `jetPairingMatrix` along any ring homomorphism `f : R →+* S`. -/
theorem jetPairingMatrix_map [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (jetPairingMatrix R N μ hμ).map f = jetPairingMatrix S N μ hμ :=
  Matrix.ext fun T U ↦ map_jetPairing_bideterminant f hμ (ssytFilling T) (ssytFilling U)

/-- The **hook number** `H(μ)` of a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`:
the jet self-pairing of the highest-weight standard bideterminant. -/
noncomputable def hookNumber (R : Type*) [CommRing R] {N n : ℕ} (μ : YoungDiagram)
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) : R :=
  jetPairing (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
    (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)) :
      MvPowerSeries (Fin N × Fin n) R)

/-- Defining formula of `hookNumber`. -/
theorem hookNumber_def [CommRing R] {μ : YoungDiagram} (hN : μ.colLen 0 ≤ N)
    (hμ : μ.colLen 0 ≤ n) :
    hookNumber R μ hN hμ =
      jetPairing (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
        (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)) :
          MvPowerSeries (Fin N × Fin n) R) :=
  (rfl)

/-- Base change of `hookNumber` along any ring homomorphism `f : R →+* S`. -/
theorem hookNumber_map [CommRing R] {S : Type*} [CommRing S] (f : R →+* S) {μ : YoungDiagram}
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    f (hookNumber R μ hN hμ) = hookNumber S μ hN hμ :=
  map_jetPairing_bideterminant f hμ _ _

/-- The hook number `hookNumber R μ hN hμ` is nonzero in every commutative ring of characteristic
zero. -/
theorem hookNumber_ne_zero [CommRing R] [CharZero R] {μ : YoungDiagram}
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    hookNumber R μ hN hμ ≠ 0 := by
  have hpos : (0 : ℤ) < hookNumber ℤ μ hN hμ := by
    rw [hookNumber_def]
    exact jetPairing_bideterminant_highestWeight_pos ℤ μ hN hμ
  rw [← hookNumber_map (Int.castRingHom R) hN hμ, eq_intCast]
  exact Int.cast_ne_zero.mpr hpos.ne'

/-- The jet-pairing matrices intertwine Schur matrices of rectangular row maps by transposition. -/
theorem jetPairingMatrix_mul_schurMatrix_transpose [CommRing R] {μ : YoungDiagram} {N' : ℕ}
    (hμ : μ.colLen 0 ≤ n) (g : Matrix (Fin N') (Fin N) R) :
    jetPairingMatrix R N μ hμ * (schurMatrix μ g)ᵀ =
      schurMatrix μ gᵀ * jetPairingMatrix R N' μ hμ := by
  ext T U
  have h := (bideterminant R μ hμ (ssytFilling T)).jetPairing_mvPolynomialMulLeft g
    (bideterminant R μ hμ (ssytFilling U))
  rw [mvPolynomialMulLeft_bideterminant μ hμ g U,
    mvPolynomialMulLeft_bideterminant μ hμ g.transpose T] at h
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    map_sum MvPolynomial.coeToMvPowerSeries.ringHom, map_sum (jetPairing _)] at h
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul, map_smul,
    map_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  simpa only [Matrix.mul_apply, jetPairingMatrix_apply, Matrix.transpose_apply,
    mul_comm (schurMatrix μ g U _)] using h

/-- The jet-pairing matrix is symmetric over any commutative ring. -/
@[simp]
theorem transpose_jetPairingMatrix [CommRing R] {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (jetPairingMatrix R N μ hμ)ᵀ = jetPairingMatrix R N μ hμ := by
  ext T U
  simp only [Matrix.transpose_apply, jetPairingMatrix_apply]
  exact jetPairing_comm _ _

/-- The jet-pairing matrix is Hermitian over a commutative star ring. -/
@[simp]
theorem conjTranspose_jetPairingMatrix [CommRing R] [StarRing R] {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) : (jetPairingMatrix R N μ hμ)ᴴ = jetPairingMatrix R N μ hμ := by
  rw [Matrix.conjTranspose, transpose_jetPairingMatrix]
  exact jetPairingMatrix_map (starRingEnd R) hμ

/-- The jet-pairing matrix evaluates the conjugate-linear pairing of the polynomials given by
its two coordinate vectors. -/
theorem star_dotProduct_jetPairingMatrix_mulVec [CommRing R] [StarRing R] {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (v w : BoundedSSYT N μ → R) :
    star v ⬝ᵥ (jetPairingMatrix R N μ hμ *ᵥ w) =
      jetPairing (map (starRingEnd R) (∑ T, v T • bideterminant R μ hμ (ssytFilling T)))
        ((∑ U, w U • bideterminant R μ hμ (ssytFilling U) :
          MvPolynomial (Fin N × Fin n) R) : MvPowerSeries _ R) := by
  have hreal (T : BoundedSSYT N μ) :
      map (starRingEnd R) (bideterminant R μ hμ (ssytFilling T)) =
        bideterminant R μ hμ (ssytFilling T) :=
    map_bideterminant R (starRingEnd R) μ hμ _
  have hmap : map (starRingEnd R) (∑ T, v T • bideterminant R μ hμ (ssytFilling T)) =
      ∑ T, star (v T) • bideterminant R μ hμ (ssytFilling T) := by
    simp [smul_eq_C_mul, hreal, starRingEnd_apply]
  rw [hmap]
  simp only [← coeToMvPowerSeries.ringHom_apply, map_sum]
  simp only [coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Pi.star_apply, jetPairingMatrix_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun U _ ↦ by ac_rfl

/-- Over any additively torsion-free commutative ring `R`, if `mvPolynomialMulLeft gᵀ` fixes
`monomial δ 1`, then `schurMatrix μ g` fixes the vector of `δ`-coefficients of the standard
bideterminants. Adapted from `New.schur_mulVec_coeff_nablaBasis` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of `grh-lean` (revision `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem schurMatrix_mulVec_coeff_bideterminant [CommRing R] [IsAddTorsionFree R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    {g : Matrix (Fin N) (Fin N) R} {δ : Fin N × Fin n →₀ ℕ}
    (hg : Matrix.mvPolynomialMulLeft gᵀ (monomial δ (1 : R)) = monomial δ (1 : R)) :
    schurMatrix μ g *ᵥ (fun T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ) =
      fun T ↦ (bideterminant R μ hμ (ssytFilling T)).coeff δ := by
  ext T
  have hpair : jetPairing (monomial δ (1 : R))
      (Matrix.mvPolynomialMulLeft g (bideterminant R μ hμ (ssytFilling T)) :
        MvPowerSeries (Fin N × Fin n) R) =
      jetPairing (monomial δ (1 : R))
        (bideterminant R μ hμ (ssytFilling T) : MvPowerSeries (Fin N × Fin n) R) := by
    rw [jetPairing_mvPolynomialMulLeft, hg]
  rw [mvPolynomialMulLeft_bideterminant μ hμ g T, jetPairing_monomial, jetPairing_monomial,
    one_mul, coeff_coe, coeff_coe, coeff_sum] at hpair
  have hfac_nat : (δ.prod fun _ k ↦ k !) ≠ 0 := Finsupp.prod_factorial_ne_zero (R := ℕ) δ
  have hcast : (δ.prod fun _ k ↦ (k ! : R)) = ((δ.prod fun _ k ↦ k ! : ℕ) : R) := by
    simp [Finsupp.prod]
  rw [hcast, ← nsmul_eq_mul, ← nsmul_eq_mul] at hpair
  have hsum : (∑ U : BoundedSSYT N μ,
      (schurMatrix μ g T U • bideterminant R μ hμ (ssytFilling U)).coeff δ) =
      (schurMatrix μ g *ᵥ fun U ↦ (bideterminant R μ hμ (ssytFilling U)).coeff δ) T := by
    simp [Matrix.mulVec, dotProduct, smul_eq_C_mul, coeff_C_mul]
  rw [hsum] at hpair
  exact ((AddCommute.all _ _).nsmul_right_inj hfac_nat).mp hpair

end DualWeylModule

end TauCeti
