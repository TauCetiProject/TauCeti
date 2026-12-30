/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Exponent
public import TauCeti.RingTheory.MvPowerSeries.TorusScale
public import TauCeti.RingTheory.QCalculus.Series
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.Data.Nat.Triangle
import TauCeti.LinearAlgebra.Matrix.Block.Diag
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# The formal Nahm series and its `q`-difference system

Let `A` be a symmetric integral matrix with index set `ι`, possibly singular or indefinite. Its
*formal Nahm series* is the power series

`F_A(t, q) = ∑ n, (-1) ^ (diag(A) ⬝ᵥ n) q ^ e(n) t ^ n / ∏ j, (q; q)_{n j}`,

where `e(n) = (nᵀ A n + diag(A) ⬝ᵥ n) / 2` and `n` runs over `ℕ^ι`,
in the variables `t j`. The exponents of `q` can be negative, so `q` is a unit of the coefficient
ring `R`; the main example is the variable `q` of `ℚ(q)`, where every `1 - q ^ n` with `n > 0` is a
unit. Nothing here refers to convergence, and no positivity of `A` is assumed.

Write `σ^a` for the `q`-shift `t i ↦ q ^ a i * t i` (`MvPowerSeries.torusScale`). The main result is
that `F_A` solves the system of `q`-difference equations

`F_A - σ_j F_A = (-q) ^ A j j * t j * σ^{A_{*, j}} F_A`, one for each `j`,

where `σ_j` shifts the variable `t j` alone and `A_{*, j}` is the whole `j`-th column of `A`, and
that it is the only solution with constant coefficient `1`.

For a modulus `m` and an exponent `k ∈ ℕ^ι` the terms with exponents `n ≡ k` modulo `m`, divided by
the term at `k`, form the *congruence series* `F_{A,m,k}`. It is defined here because `F_A` is the
case `m = 1`, `k = 0`: coefficient homomorphisms, permutations, block sums and the inversion of `q`
are treated for `F_{A,m,k}` and then specialized. Its `q`-difference system of order `m` is in
`TauCeti.NumberTheory.NahmSeries.FormalSeries.Congruence`.

The coefficients use `Ring.inverse` for the denominators, as in `TauCeti.qPochhammerInvSeries`. When
every `1 - q ^ n` with `n > 0` is a unit these are the exact inverses. The identities that need this
assume it; permutations, block sums, inversion of `q` and the product formulas do not.

## Main definitions

* `TauCeti.formalNahmSeries A q`: the formal Nahm series of `A`.
* `TauCeti.congruenceNahmSeries A q m k`: the congruence series `F_{A,m,k}` of `A`.

## Main results

* `TauCeti.formalNahmSeries_qDifference`: the `q`-difference system, when every `1 - q ^ n` with
  `n > 0` is a unit.
* `TauCeti.eq_formalNahmSeries_iff`: the system and the constant coefficient `1` characterize the
  formal Nahm series, under the same hypothesis.
* `TauCeti.qPochhammer_mul_coeff_single_add_formalNahmSeries`: the recursion of the coefficients in
  steps of any length `m` along one coordinate.
* `TauCeti.congruenceNahmSeries_one_zero`: for `m = 1` and `k = 0` the congruence series is `F_A`.
* `TauCeti.congruenceNahmSeries_inv`, `TauCeti.congruenceNahmSeries_submatrix`,
  `TauCeti.congruenceNahmSeries_fromBlocks`: inversion of `q`, permutations and block sums for the
  congruence series.
* `TauCeti.formalNahmSeries_inv`: inversion of `q` exchanges `A` and `1 - A`.
* `TauCeti.formalNahmSeries_submatrix`, `TauCeti.formalNahmSeries_fromBlocks`: a permutation of the
  coordinates renames the variables, and a block diagonal sum gives a product.
  `TauCeti.FormalNahmDatum.formalNahmSeries_reindex` and
  `TauCeti.FormalNahmDatum.formalNahmSeries_blockSum` state this for formal Nahm data.
* `TauCeti.formalNahmSeries_zero_left`, `TauCeti.formalNahmSeries_one_left`: for `A = 0` and
  `A = 1` the series is a product of the Euler series `1 / (t j; q)_∞` and `(q t j; q)_∞`
  respectively.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, (31)–(33), with (32) for the congruence series, and §2.4, (78).
-/

public section

open Matrix MvPowerSeries

namespace TauCeti

variable {ι κ R S : Type*} [Fintype ι] [Fintype κ] [CommRing R] [CommRing S]

/-- The formal Nahm series
`∑ n, (-1) ^ (diag(A) ⬝ᵥ n) q ^ ((nᵀ A n + diag(A) ⬝ᵥ n) / 2) t ^ n / ∏ j, (q; q)_{n j}` of a
symmetric integral matrix `A`, at a unit `q` of the coefficient ring. -/
noncomputable def formalNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) : MvPowerSeries ι R := fun n ↦
  (((-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) * q ^ formalExponent A (fun i ↦ (n i : ℤ)) : Rˣ) : R) *
    ∏ i, Ring.inverse (qPochhammer (q : R) q (n i))

/-- The coefficients of the formal Nahm series. -/
theorem coeff_formalNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) (n : ι →₀ ℕ) :
    coeff n (formalNahmSeries A q) =
      (((-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
        q ^ formalExponent A (fun i ↦ (n i : ℤ)) : Rˣ) : R) *
        ∏ i, Ring.inverse (qPochhammer (q : R) q (n i)) :=
  (rfl)

/-- The congruence series `F_{A,m,k}` of a symmetric integral matrix `A`, at a unit `q` of the
coefficient ring: the sum of the terms of the formal Nahm series whose exponents are `k + n` with
`m ∣ n j` for all `j`, divided by the term with exponent `k`. The factor
`(q; q)_{k j} / (q; q)_{k j + n j}` is written as the inverse of `(q ^ (k j + 1); q)_{n j}`. -/
noncomputable def congruenceNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) (m : ℕ) (k : ι →₀ ℕ) :
    MvPowerSeries ι R := fun n ↦
  if ∀ i, m ∣ n i then
    (((-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
      q ^ (formalExponent A (fun i ↦ ((k + n) i : ℤ)) - formalExponent A fun i ↦ (k i : ℤ)) :
        Rˣ) : R) * ∏ i, Ring.inverse (qPochhammer ((q : R) ^ (k i + 1)) q (n i))
  else 0

/-- The coefficients of the congruence series. -/
theorem coeff_congruenceNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) (m : ℕ) (k n : ι →₀ ℕ) :
    coeff n (congruenceNahmSeries A q m k) =
      if ∀ i, m ∣ n i then
        (((-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
          q ^ (formalExponent A (fun i ↦ ((k + n) i : ℤ)) - formalExponent A fun i ↦ (k i : ℤ)) :
            Rˣ) : R) * ∏ i, Ring.inverse (qPochhammer ((q : R) ^ (k i + 1)) q (n i))
      else 0 :=
  (rfl)

/-- The exponents of the congruence series are divisible by `m`. -/
theorem coeff_congruenceNahmSeries_of_not_dvd (A : Matrix ι ι ℤ) (q : Rˣ) {m : ℕ} (k : ι →₀ ℕ)
    {n : ι →₀ ℕ} {i : ι} (hi : ¬ m ∣ n i) : coeff n (congruenceNahmSeries A q m k) = 0 := by
  rw [coeff_congruenceNahmSeries, ite_eq_right fun h ↦ hi (h i)]

@[simp]
theorem constantCoeff_congruenceNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) (m : ℕ) (k : ι →₀ ℕ) :
    constantCoeff (congruenceNahmSeries A q m k) = 1 := by
  have h : (fun i ↦ (((0 : ι →₀ ℕ) i : ℕ) : ℤ)) = 0 := by ext; simp
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_congruenceNahmSeries, h]
  simp

/-- For `m = 1` and `k = 0` the congruence series is the formal Nahm series. -/
@[simp]
theorem congruenceNahmSeries_one_zero (A : Matrix ι ι ℤ) (q : Rˣ) :
    congruenceNahmSeries A q 1 0 = formalNahmSeries A q := by
  have h : (fun i ↦ (((0 : ι →₀ ℕ) i : ℕ) : ℤ)) = 0 := by ext; simp
  ext n
  rw [coeff_congruenceNahmSeries, coeff_formalNahmSeries, h]
  simp

/-- Without variables the congruence series is `1`. -/
@[simp]
theorem congruenceNahmSeries_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℤ) (q : Rˣ) (m : ℕ)
    (k : ι →₀ ℕ) : congruenceNahmSeries A q m k = 1 := by
  ext n
  obtain rfl : n = 0 := Subsingleton.elim _ _
  simp

@[simp]
theorem constantCoeff_formalNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) :
    constantCoeff (formalNahmSeries A q) = 1 := by
  rw [← congruenceNahmSeries_one_zero, constantCoeff_congruenceNahmSeries]

/-- The coefficients of the formal Nahm series are units when every `1 - q ^ n` with `n > 0` is a
unit. -/
theorem isUnit_coeff_formalNahmSeries (A : Matrix ι ι ℤ) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (n : ι →₀ ℕ) :
    IsUnit (coeff n (formalNahmSeries A q)) := by
  rw [coeff_formalNahmSeries]
  exact (Units.isUnit _).mul (IsUnit.prod_univ_iff.2 fun i ↦
    ((isUnit_qPochhammer_self_iff _ _).2 fun k _ ↦ hq k).ringInverse)

/-- If `1 - q` is not a unit, then the inverses in the coefficients are `0` by convention, and the
formal Nahm series is `1`. -/
theorem formalNahmSeries_eq_one_of_not_isUnit (A : Matrix ι ι ℤ) {q : Rˣ}
    (hq : ¬ IsUnit (1 - (q : R))) : formalNahmSeries A q = 1 := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn
  rw [coeff_one, ite_eq_right hn, coeff_formalNahmSeries, Finset.prod_eq_zero (Finset.mem_univ j),
    mul_zero]
  refine Ring.inverse_non_unit _ fun h ↦ hq ?_
  simpa using (isUnit_qPochhammer_self_iff _ _).1 h 0 (Nat.pos_of_ne_zero hj)

/-- Without variables the formal Nahm series is `1`. -/
@[simp]
theorem formalNahmSeries_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℤ) (q : Rˣ) :
    formalNahmSeries A q = 1 := by
  rw [← congruenceNahmSeries_one_zero, congruenceNahmSeries_of_isEmpty]

/-- The congruence series commutes with coefficient homomorphisms when every `1 - q ^ n` with
`n > 0` is a unit. -/
theorem map_congruenceNahmSeries (φ : R →+* S) (A : Matrix ι ι ℤ) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (m : ℕ) (k : ι →₀ ℕ) :
    map φ (congruenceNahmSeries A q m k) =
      congruenceNahmSeries A (Units.map (φ : R →* S) q) m k := by
  ext n
  have h (a b : ℕ) : φ (Ring.inverse (qPochhammer ((q : R) ^ (a + 1)) q b)) =
      Ring.inverse (qPochhammer (φ q ^ (a + 1)) (φ q) b) := by
    rw [← map_pow, ← map_qPochhammer]
    refine ((isUnit_qPochhammer_iff _ _ b).2 fun i _ ↦ ?_).map_ringInverse φ
    rw [← pow_add, add_right_comm]
    exact hq _
  have hu (u : Rˣ) : φ u = (Units.map (φ : R →* S) u : S) := (Units.coe_map _ u).symm
  have h1 : Units.map (φ : R →* S) (-1) = -1 := by ext; simp
  rw [coeff_map, coeff_congruenceNahmSeries, coeff_congruenceNahmSeries, apply_ite φ, map_mul,
    map_prod, hu, map_mul, map_zpow, map_zpow, map_zero, h1]
  simp only [h, ← hu]

/-- The formal Nahm series commutes with coefficient homomorphisms when every `1 - q ^ n` with
`n > 0` is a unit. -/
theorem map_formalNahmSeries (φ : R →+* S) (A : Matrix ι ι ℤ) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) :
    map φ (formalNahmSeries A q) = formalNahmSeries A (Units.map (φ : R →* S) q) := by
  simpa using map_congruenceNahmSeries φ A hq 1 0

/-! ### The `q`-difference system -/

/-- The recursion of the coefficients of the formal Nahm series in steps of `m` in the direction of
the variable `t j`. For `m = 1` this is the coefficientwise form of
`formalNahmSeries_qDifference`. -/
theorem qPochhammer_mul_coeff_single_add_formalNahmSeries {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (j : ι) (m : ℕ) (n : ι →₀ ℕ) :
    qPochhammer ((q : R) ^ (n j + 1)) q m *
        coeff (Finsupp.single j m + n) (formalNahmSeries A q) =
      ((((-1) ^ m * q ^ (m * (m + 1) / 2)) ^ A j j : Rˣ) : R) *
        (((q ^ (m * (A.col j ⬝ᵥ fun i ↦ (n i : ℤ))) : Rˣ) : R) *
          coeff n (formalNahmSeries A q)) := by
  classical
  have hn : (fun i ↦ (((Finsupp.single j m + n : ι →₀ ℕ) i : ℕ) : ℤ)) =
      Pi.single j (m : ℤ) + fun i ↦ (n i : ℤ) := by
    ext i
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h.symm]
  have hcol : Pi.single j (m : ℤ) ⬝ᵥ A *ᵥ (fun i ↦ (n i : ℤ)) =
      m * (A.col j ⬝ᵥ fun i ↦ (n i : ℤ)) := by
    rw [single_dotProduct, mulVec, dotProduct_comm, dotProduct_comm (A.col j)]
    simp only [dotProduct, col_apply, hA.apply]
  -- Only the factor of the denominator at `j` changes.
  have hprod : qPochhammer ((q : R) ^ (n j + 1)) q m *
      ∏ i, Ring.inverse (qPochhammer (q : R) q ((Finsupp.single j m + n : ι →₀ ℕ) i)) =
        ∏ i, Ring.inverse (qPochhammer (q : R) q (n i)) := by
    have hu := (isUnit_qPochhammer_self_iff (q : R) (n j + m)).2 fun i _ ↦ hq i
    rw [← qPochhammer_self_mul_qPochhammer_pow_succ] at hu
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ Ring.inverse (qPochhammer (q : R) q (n i)))
        (Finset.mem_univ j), ← mul_assoc]
    congr 1
    · rw [add_apply, Finsupp.single_eq_same, add_comm m (n j),
        ← qPochhammer_self_mul_qPochhammer_pow_succ, Ring.mul_inverse_rev, ← mul_assoc,
        Ring.mul_inverse_cancel _ (isUnit_of_mul_isUnit_right hu), one_mul]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.ne_of_mem_erase hi).symm]
  have hunit (d e c : ℤ) :
      (-1 : Rˣ) ^ (A j j * m + d) * q ^ (A j j * ((m : ℤ) * (m + 1) / 2) + e + c) =
        ((-1) ^ m * q ^ (m * (m + 1) / 2)) ^ A j j * (q ^ c * ((-1) ^ d * q ^ e)) := by
    rw [_root_.mul_zpow, _root_.zpow_add, _root_.zpow_add, _root_.zpow_add, mul_comm (A j j),
      mul_comm (A j j), _root_.zpow_mul, _root_.zpow_mul, zpow_natCast]
    norm_cast
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [coeff_formalNahmSeries, coeff_formalNahmSeries, hn, formalExponent_add_right hA, hcol,
    ← hprod]
  simp only [dotProduct_add, dotProduct_single, formalExponent_single, diag_apply, hunit,
    Units.val_mul]
  ring

/-- **The `q`-difference system of the formal Nahm series.** For a symmetric integral matrix `A`
and a unit `q` such that every `1 - q ^ n` with `n > 0` is a unit,
`F_A - σ_j F_A = (-q) ^ A j j * t j * σ^{A_{*, j}} F_A`, where `σ_j` multiplies `t j` by `q` and
`σ^{A_{*, j}}` multiplies every variable `t i` by `q ^ A i j`. -/
theorem formalNahmSeries_qDifference [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (j : ι) :
    formalNahmSeries A q - torusScale q (Pi.single j 1) (formalNahmSeries A q) =
      C (((-q) ^ A j j : Rˣ) : R) * X j * torusScale q (A.col j) (formalNahmSeries A q) := by
  refine sub_torusScale_single_eq_iff.2 fun m ↦ ?_
  rw [coeff_torusScale_eq_zpow_dotProduct]
  simpa using qPochhammer_mul_coeff_single_add_formalNahmSeries hA hq j 1 m

/-- **Characterization of the formal Nahm series.** For a symmetric integral matrix `A` and a unit
`q` such that every `1 - q ^ n` with `n > 0` is a unit, it is the only power series with constant
coefficient `1` that satisfies the `q`-difference system `formalNahmSeries_qDifference`. -/
theorem eq_formalNahmSeries_iff [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) {f : MvPowerSeries ι R} :
    f = formalNahmSeries A q ↔ constantCoeff f = 1 ∧
      ∀ j, f - torusScale q (Pi.single j 1) f =
        C (((-q) ^ A j j : Rˣ) : R) * X j * torusScale q (A.col j) f := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact ⟨constantCoeff_formalNahmSeries A q, formalNahmSeries_qDifference hA hq⟩
  · exact eq_of_sub_torusScale_single_eq (fun n ↦ (hq n).isRegular) h.2
      (formalNahmSeries_qDifference hA hq) (by simp [h.1])

/-! ### Permutations and block sums -/

/-- Permuting the coordinates of `A` and `k` renames the variables of the congruence series. -/
theorem congruenceNahmSeries_submatrix (A : Matrix ι ι ℤ) (e : ι ≃ κ) (q : Rˣ) (m : ℕ)
    (k : ι →₀ ℕ) :
    congruenceNahmSeries (A.submatrix e.symm e.symm) q m (k.equivMapDomain e) =
      rename e (congruenceNahmSeries A q m k) := by
  ext n
  obtain ⟨p, rfl⟩ : ∃ p : ι →₀ ℕ, n = p.equivMapDomain e :=
    ⟨n.equivMapDomain e.symm, by ext; simp⟩
  have h (p : ι →₀ ℕ) : (fun i ↦ ((p.equivMapDomain e) i : ℤ)) = (fun i ↦ (p i : ℤ)) ∘ e.symm := by
    ext; simp
  have hadd : (fun i ↦ ((k.equivMapDomain e + p.equivMapDomain e) i : ℤ)) =
      (fun i ↦ ((k + p) i : ℤ)) ∘ e.symm := by
    ext; simp
  rw [coeff_equivMapDomain_rename, coeff_congruenceNahmSeries, coeff_congruenceNahmSeries, h, h,
    hadd, formalExponent_submatrix, formalExponent_submatrix, diag_submatrix,
    comp_equiv_dotProduct_comp_equiv]
  refine if_congr (e.symm.forall_congr fun i ↦ by simp) ?_ rfl
  congr 1
  exact Fintype.prod_equiv e.symm _ _ fun i ↦ by simp

/-- Permuting the coordinates of `A` renames the variables of the formal Nahm series. -/
theorem formalNahmSeries_submatrix (A : Matrix ι ι ℤ) (e : ι ≃ κ) (q : Rˣ) :
    formalNahmSeries (A.submatrix e.symm e.symm) q = rename e (formalNahmSeries A q) := by
  simpa using congruenceNahmSeries_submatrix A e q 1 0

/-- The congruence series of a block diagonal sum is the product of the two congruence series, in
disjoint sets of variables. -/
theorem congruenceNahmSeries_fromBlocks {A : Matrix ι ι ℤ} (hA : A.IsSymm) (B : Matrix κ κ ℤ)
    (q : Rˣ) (m : ℕ) (k : ι →₀ ℕ) (l : κ →₀ ℕ) :
    congruenceNahmSeries (fromBlocks A 0 0 B) q m (k.sumElim l) =
      rename Function.Embedding.inl (congruenceNahmSeries A q m k) *
        rename Function.Embedding.inr (congruenceNahmSeries B q m l) := by
  ext n
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective n
  have h (a : ι →₀ ℕ) (b : κ →₀ ℕ) : (fun i ↦ ((a.sumElim b) i : ℤ)) =
      Sum.elim (fun i ↦ (a i : ℤ)) fun i ↦ (b i : ℤ) := by
    ext (i | i) <;> simp
  have hadd : (fun i ↦ ((k.sumElim l + a.sumElim b) i : ℤ)) =
      Sum.elim (fun i ↦ ((k + a) i : ℤ)) fun i ↦ ((l + b) i : ℤ) := by
    ext (i | i) <;> simp
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, coeff_sumElim_rename_inl_mul_rename_inr,
    coeff_congruenceNahmSeries, h, h, hadd, formalExponent_fromBlocks hA,
    formalExponent_fromBlocks hA, diag_fromBlocks, sumElim_dotProduct_sumElim, add_sub_add_comm]
  simp only [coeff_congruenceNahmSeries, Fintype.prod_sum_type, _root_.zpow_add, Units.val_mul,
    Finsupp.sumElim_inl, Finsupp.sumElim_inr, Sum.forall, ite_and, ite_mul, mul_ite, zero_mul,
    mul_zero]
  split_ifs <;> ring

/-- The formal Nahm series of a block diagonal sum is the product of the two formal Nahm series, in
disjoint sets of variables. -/
theorem formalNahmSeries_fromBlocks {A : Matrix ι ι ℤ} (hA : A.IsSymm) (B : Matrix κ κ ℤ)
    (q : Rˣ) :
    formalNahmSeries (fromBlocks A 0 0 B) q =
      rename Function.Embedding.inl (formalNahmSeries A q) *
        rename Function.Embedding.inr (formalNahmSeries B q) := by
  simpa using congruenceNahmSeries_fromBlocks hA B q 1 0 0

/-- Reindexing a formal Nahm datum renames the variables of its formal Nahm series. -/
theorem FormalNahmDatum.formalNahmSeries_reindex (e : ι ≃ κ) (F : FormalNahmDatum ι) (q : Rˣ) :
    formalNahmSeries (F.reindex e).A q = rename e (formalNahmSeries F.A q) :=
  formalNahmSeries_submatrix F.A e q

/-- The formal Nahm series of a block sum of formal Nahm data is the product of the two formal Nahm
series, in disjoint sets of variables. -/
theorem FormalNahmDatum.formalNahmSeries_blockSum (F : FormalNahmDatum ι) (F' : FormalNahmDatum κ)
    (q : Rˣ) :
    formalNahmSeries (F.blockSum F').A q =
      rename Function.Embedding.inl (formalNahmSeries F.A q) *
        rename Function.Embedding.inr (formalNahmSeries F'.A q) :=
  formalNahmSeries_fromBlocks F.isSymm F'.A q

/-! ### Inversion of `q` and Euler products -/

/-- The sign with exponent `diag(1 - A) ⬝ᵥ n` in terms of the sign with exponent `diag(A) ⬝ᵥ n`. -/
theorem _root_.Matrix.neg_one_zpow_diag_one_sub_dotProduct [DecidableEq ι] {G : Type*} [Group G]
    [HasDistribNeg G] (A : Matrix ι ι ℤ) (n : ι → ℕ) :
    (-1 : G) ^ ((1 - A).diag ⬝ᵥ fun i ↦ (n i : ℤ)) =
      (-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) * (-1) ^ ∑ i, n i := by
  have h : (1 - A).diag ⬝ᵥ (fun i ↦ (n i : ℤ)) =
      -(A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) + ((∑ i, n i : ℕ) : ℤ) := by
    rw [diag_sub, diag_one, sub_dotProduct, one_dotProduct]
    push_cast
    ring
  rw [h, _root_.zpow_add, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg_one, zpow_natCast]

/-- **Inversion of `q`** exchanges the matrices `A` and `1 - A`:
`F_{A,m,k}(t, q⁻¹) = F_{1 - A,m,k}(t, q)`. -/
theorem congruenceNahmSeries_inv [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ)
    (m : ℕ) (k : ι →₀ ℕ) :
    congruenceNahmSeries A q⁻¹ m k = congruenceNahmSeries (1 - A) q m k := by
  ext n
  have hadd : (fun i ↦ ((k + n) i : ℤ)) = (fun i ↦ (k i : ℤ)) + fun i ↦ (n i : ℤ) := by ext; simp
  have hexp : formalExponent (1 - A) (fun i ↦ ((k + n) i : ℤ)) -
      formalExponent (1 - A) (fun i ↦ (k i : ℤ)) =
        ((∑ i, ((k i + 1) * n i + n i * (n i - 1) / 2) : ℕ) : ℤ) +
          -(formalExponent A (fun i ↦ ((k + n) i : ℤ)) - formalExponent A fun i ↦ (k i : ℤ)) := by
    have h : ∑ i, ((k i + 1) * n i + n i * (n i - 1) / 2) =
        ∑ i, n i * (n i + 1) / 2 + ∑ i, k i * n i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.mul_succ_div_two]
      ring
    rw [formalExponent_sub_left 1 hA, formalExponent_sub_left 1 hA, h, Nat.cast_add,
      ← formalExponent_one_left, hadd, formalExponent_add_right isSymm_one, one_mulVec]
    simp only [dotProduct]
    push_cast
    ring
  have hinv (i : ι) : Ring.inverse (qPochhammer ((↑q⁻¹ : R) ^ (k i + 1)) ↑q⁻¹ (n i)) =
      (-1) ^ n i * (q : R) ^ ((k i + 1) * n i + n i * (n i - 1) / 2) *
        Ring.inverse (qPochhammer ((q : R) ^ (k i + 1)) q (n i)) := by
    have h := ringInverse_qPochhammer_inv (q ^ (k i + 1)) q (n i)
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
    rw [h, pow_add _ (_ * _), pow_mul, mul_assoc ((-1 : R) ^ n i)]
  rw [coeff_congruenceNahmSeries, coeff_congruenceNahmSeries, hexp,
    neg_one_zpow_diag_one_sub_dotProduct]
  refine if_congr .rfl ?_ rfl
  simp only [hinv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, _root_.zpow_add,
    zpow_natCast, _root_.inv_zpow', Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]
  ring

/-- **Inversion of `q`** exchanges the matrices `A` and `1 - A`: `F_A(t, q⁻¹) = F_{1 - A}(t, q)`. -/
theorem formalNahmSeries_inv [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ) :
    formalNahmSeries A q⁻¹ = formalNahmSeries (1 - A) q := by
  simpa using congruenceNahmSeries_inv hA q 1 0

/-- For `A = 0` the formal Nahm series is the product of the Euler series `1 / (t j; q)_∞`. -/
theorem formalNahmSeries_zero_left (q : Rˣ) :
    formalNahmSeries (0 : Matrix ι ι ℤ) q =
      ∏ j, PowerSeries.toMvPowerSeries j (qPochhammerInvSeries (q : R)) := by
  ext n
  simp [coeff_formalNahmSeries]

/-- For `A = 1` the formal Nahm series is the product of the Euler series `(q t j; q)_∞`. -/
theorem formalNahmSeries_one_left [DecidableEq ι] (q : Rˣ) :
    formalNahmSeries (1 : Matrix ι ι ℤ) q =
      ∏ j, PowerSeries.toMvPowerSeries j
        (PowerSeries.rescale (q : R) (qPochhammerSeries (q : R))) := by
  rw [← sub_zero (1 : Matrix ι ι ℤ), ← formalNahmSeries_inv isSymm_zero,
    formalNahmSeries_zero_left]
  simp only [qPochhammerInvSeries_inv]

end TauCeti
