/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand
import TauCeti.Data.Nat.Triangle
import TauCeti.LinearAlgebra.Matrix.Block.Diag
import TauCeti.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# The congruence series of a formal Nahm series

Let `A` be a symmetric integral matrix with index set `ι` and let
`F_A(t, q) = ∑ n, (-1) ^ (diag(A) ⬝ᵥ n) q ^ e(n) t ^ n / ∏ j, (q; q)_{n j}` be its formal Nahm
series, with `e(n) = (nᵀ A n + diag(A) ⬝ᵥ n) / 2`. For a modulus `m` and an exponent `k ∈ ℕ^ι` this
file studies the part of `F_A` with exponents `n ≡ k` modulo `m`, divided by its term at `k`:

`F_{A,m,k}(t, q) = ∑ n ≡ k mod m, (-1) ^ (diag(A) ⬝ᵥ (n - k)) q ^ (e(n) - e(k)) t ^ (n - k)
  ∏ j, (q; q)_{k j} / (q; q)_{n j}`, where `n ≥ k`.

It has constant coefficient `1`, and its exponents lie in `m ℕ^ι`. The sum `F_A` is recovered from
the series with `0 ≤ k j < m`. For these `k` the series `H = t ^ k F_{A,m,k}` satisfies the system
of `q`-difference equations of order `m`

`∏ s < m, (1 - q ^ (-s) σ_j) H =
  (-1) ^ (m A j j) q ^ (A j j m (m + 1) / 2) t_j ^ m σ^{m A_{*, j}} H`,

one for each `j`, where `σ_j` is the `q`-shift of the variable `t j` and `A_{*, j}` is the `j`-th
column of `A`. It is the only solution with exponents in `k + m ℕ^ι` and coefficient `1` at `t ^ k`.
For `m = 1` this is the first order system of `F_A`.

The quotient `(q; q)_{k j} / (q; q)_{k j + p}` is `1 / (q ^ (k j + 1); q)_p`, and the definition
uses `Ring.inverse` of this product. So the constant coefficient is `1` for every unit `q`. When
every `1 - q ^ n` with `n > 0` is a unit, these are the exact inverses. This holds for the variable
`q` of `ℚ(q)`, and for `q = ζ + x` in the Laurent series in `x` over a field of characteristic zero
that contains the root of unity `ζ`.

## Main definitions

* `TauCeti.congruenceNahmSeries A q m k`: the series `F_{A,m,k}`.

## Main results

* `TauCeti.coeff_monomial_mul_congruenceNahmSeries`,
  `TauCeti.sum_monomial_mul_congruenceNahmSeries`: the part of `F_A` in one residue class, and `F_A`
  as the sum of these parts.
* `TauCeti.aeval_torusScaleAlgHom_monomial_mul_congruenceNahmSeries`: the system of order `m`.
* `TauCeti.eq_monomial_mul_congruenceNahmSeries_iff`: the system, the support and the initial
  coefficient characterize `t ^ k F_{A,m,k}`.
* `TauCeti.exists_expand_eq_congruenceNahmSeries`: `F_{A,m,k}` is a power series in the `t j ^ m`.
* `TauCeti.congruenceNahmSeries_one_zero`: for `m = 1` and `k = 0` the series is `F_A`.
* `TauCeti.congruenceNahmSeries_inv`, `TauCeti.congruenceNahmSeries_submatrix`,
  `TauCeti.congruenceNahmSeries_fromBlocks`: inversion of `q`, permutations and block sums.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, (32), for the series, and Theorem 8 with (165) for the system of order
  `m` and the uniqueness argument. In rank one (165) prints the sign `(-1) ^ (A m (m + 1) / 2)`. The
  sign proved here is `(-1) ^ (m A)`, which is different for `A = 1` and `m = 2`.
-/

public section

open Matrix MvPowerSeries

namespace TauCeti

variable {ι κ R S : Type*} [Fintype ι] [Fintype κ] [CommRing R] [CommRing S]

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

/-- The congruence series is a power series in the `m`-th powers of the variables. -/
theorem exists_expand_eq_congruenceNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) {m : ℕ} (hm : m ≠ 0)
    (k : ι →₀ ℕ) : ∃ f : MvPowerSeries ι R, expand m hm f = congruenceNahmSeries A q m k :=
  (exists_expand_eq_iff m hm).2 fun _ _ ↦ coeff_congruenceNahmSeries_of_not_dvd A q k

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

/-! ### The parts of the formal Nahm series -/

/-- The terms of the formal Nahm series with exponents `k + n`, where `m ∣ n j` for all `j`, are the
products of the term at `k` and the terms of the congruence series. -/
theorem coeff_add_formalNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) {m : ℕ} (k : ι →₀ ℕ) {n : ι →₀ ℕ}
    (hn : ∀ i, m ∣ n i) :
    coeff (k + n) (formalNahmSeries A q) =
      coeff k (formalNahmSeries A q) * coeff n (congruenceNahmSeries A q m k) := by
  have hsign : (-1 : Rˣ) ^ (A.diag ⬝ᵥ fun i ↦ ((k + n) i : ℤ)) =
      (-1) ^ (A.diag ⬝ᵥ fun i ↦ (k i : ℤ)) * (-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) := by
    have hadd : (fun i ↦ ((k + n) i : ℤ)) = (fun i ↦ (k i : ℤ)) + fun i ↦ (n i : ℤ) := by
      ext; simp
    rw [hadd, dotProduct_add, _root_.zpow_add]
  have hexp : q ^ formalExponent A (fun i ↦ ((k + n) i : ℤ)) =
      q ^ formalExponent A (fun i ↦ (k i : ℤ)) *
        q ^ (formalExponent A (fun i ↦ ((k + n) i : ℤ)) - formalExponent A fun i ↦ (k i : ℤ)) := by
    rw [← _root_.zpow_add, add_sub_cancel]
  rw [coeff_congruenceNahmSeries, ite_eq_left hn, coeff_formalNahmSeries, coeff_formalNahmSeries,
    hsign, hexp]
  simp only [add_apply, ← qPochhammer_self_mul_qPochhammer_pow_succ, Ring.mul_inverse_rev,
    Finset.prod_mul_distrib, Units.val_mul]
  ring

/-- Multiplied by the term of the formal Nahm series at `k`, the congruence series is the part of
the formal Nahm series with exponents `n ≥ k` congruent to `k` modulo `m`. -/
theorem coeff_monomial_mul_congruenceNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) (m : ℕ)
    (k n : ι →₀ ℕ) :
    coeff n (monomial k (coeff k (formalNahmSeries A q)) * congruenceNahmSeries A q m k) =
      if k ≤ n ∧ ∀ i, k i ≡ n i [MOD m] then coeff n (formalNahmSeries A q) else 0 := by
  rw [coeff_monomial_mul]
  by_cases hkn : k ≤ n
  · obtain ⟨p, rfl⟩ := le_iff_exists_add.1 hkn
    have hp (i : ι) : k i ≡ (k + p) i [MOD m] ↔ m ∣ p i := by
      rw [Nat.modEq_iff_dvd' (hkn i), add_apply, add_tsub_cancel_left]
    simp only [hkn, true_and, ite_true, add_tsub_cancel_left, hp]
    split_ifs with h
    · rw [coeff_add_formalNahmSeries A q k h]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      rw [coeff_congruenceNahmSeries_of_not_dvd A q k hi, mul_zero]
  · simp [hkn]

/-- **Decomposition into residue classes.** The formal Nahm series is the sum of its terms at the
exponents `k` with `0 ≤ k j < m`, each multiplied by the congruence series `F_{A,m,k}`. -/
theorem sum_monomial_mul_congruenceNahmSeries [DecidableEq ι] (A : Matrix ι ι ℤ) (q : Rˣ) {m : ℕ}
    (hm : m ≠ 0) :
    ∑ ν : ι → Fin m, monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν))
        (coeff (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) (formalNahmSeries A q)) *
          congruenceNahmSeries A q m (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) =
      formalNahmSeries A q := by
  ext n
  simp only [map_sum, coeff_monomial_mul_congruenceNahmSeries]
  rw [Finset.sum_eq_single fun i ↦ ⟨n i % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩]
  · exact ite_eq_left ⟨fun i ↦ Nat.mod_le _ _, fun i ↦ Nat.mod_modEq _ _⟩
  · refine fun ν _ hν ↦ ite_eq_right fun h ↦ hν ?_
    ext i
    exact (Nat.mod_eq_of_lt (ν i).isLt).symm.trans (h.2 i)
  · simp

/-! ### The system of order `m` -/

/-- **The `q`-difference system of order `m`.** For a symmetric integral matrix `A`, a unit `q` such
that every `1 - q ^ n` with `n > 0` is a unit, and an exponent `k` with `k j < m`, the series
`H = t ^ k F_{A,m,k}` satisfies
`∏ s < m, (1 - q ^ (-s) σ_j) H = ((-1) ^ m q ^ (m (m + 1) / 2)) ^ A j j t_j ^ m σ^{m A_{*, j}} H`,
where `σ_j` multiplies `t j` by `q` and `σ^{m A_{*, j}}` multiplies every `t i` by `q ^ (m A i j)`.
The operator on the left is the polynomial `(X; q⁻¹)_m` at `X = σ_j`. -/
theorem aeval_torusScaleAlgHom_monomial_mul_congruenceNahmSeries [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1)))
    {m : ℕ} {k : ι →₀ ℕ} {j : ι} (hk : k j < m) :
    Polynomial.aeval (torusScaleAlgHom q (Pi.single j 1)).toLinearMap
        (qPochhammer Polynomial.X (Polynomial.C (↑q⁻¹ : R)) m)
        (monomial k 1 * congruenceNahmSeries A q m k) =
      C (((((-1) ^ m * q ^ (m * (m + 1) / 2)) ^ A j j : Rˣ) : R)) * X j ^ m *
        torusScale q (m • A.col j) (monomial k 1 * congruenceNahmSeries A q m k) := by
  -- After multiplication by the unit `u`, the coefficients of `H` are coefficients of `F_A`.
  obtain ⟨u, hu⟩ := isUnit_coeff_formalNahmSeries A hq k
  have hH (n : ι →₀ ℕ) : (u : R) * coeff n (monomial k 1 * congruenceNahmSeries A q m k) =
      if k ≤ n ∧ ∀ i, k i ≡ n i [MOD m] then coeff n (formalNahmSeries A q) else 0 := by
    rw [← coeff_monomial_mul_congruenceNahmSeries, ← hu, coeff_monomial_mul, coeff_monomial_mul]
    simp
  refine aeval_torusScaleAlgHom_single_eq_iff.2 ⟨fun n hn ↦ ?_, fun n ↦ u.isUnit.mul_left_cancel ?_⟩
  · -- The factor with `s = n j` of the operator vanishes.
    rw [Polynomial.eval_qPochhammer, Polynomial.eval_X, Polynomial.eval_C,
      qPochhammer_eq_zero_of_mul_pow_eq_one hn (by rw [← mul_pow, q.mul_inv, one_pow]), zero_mul]
  · have hiff : (k ≤ Finsupp.single j m + n ∧ ∀ i, k i ≡ (Finsupp.single j m + n) i [MOD m]) ↔
        k ≤ n ∧ ∀ i, k i ≡ n i [MOD m] := by
      have hmod (i : ι) : k i ≡ (Finsupp.single j m + n) i [MOD m] ↔ k i ≡ n i [MOD m] := by
        rcases eq_or_ne j i with rfl | h
        · simp [Nat.ModEq]
        · simp [h.symm]
      simp only [hmod]
      refine and_congr_left fun h ↦ ⟨fun hle i ↦ ?_, fun hle ↦ hle.trans le_add_self⟩
      rcases eq_or_ne j i with rfl | hij
      · exact (Nat.mod_eq_of_lt hk).symm.trans_le ((h j).trans_le (Nat.mod_le _ _))
      · simpa [hij.symm] using hle i
    have hdot : (m • A.col j) ⬝ᵥ (fun i ↦ (n i : ℤ)) = m * (A.col j ⬝ᵥ fun i ↦ (n i : ℤ)) := by
      rw [smul_dotProduct, nsmul_eq_mul]
    rw [mul_left_comm, hH, mul_left_comm (u : R), coeff_torusScale_eq_zpow_dotProduct,
      mul_left_comm (u : R), hH, hdot, Polynomial.eval_qPochhammer, Polynomial.eval_X,
      Polynomial.eval_C, add_comm m, pow_add, qPochhammer_mul_pow_inv, ← pow_succ]
    simp only [hiff]
    split_ifs
    · exact qPochhammer_mul_coeff_single_add_formalNahmSeries hA hq j m n
    · simp

/-- **Characterization of the congruence series.** Let `A` be a symmetric integral matrix, `q` a
unit such that every `1 - q ^ n` with `n > 0` is a unit, and `k` an exponent with `k j < m` for all
`j`. Then `t ^ k F_{A,m,k}` is the only power series with coefficient `1` at `t ^ k` and exponents
congruent to `k` modulo `m` that satisfies the `q`-difference system of order `m`. -/
theorem eq_monomial_mul_congruenceNahmSeries_iff [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) {m : ℕ} {k : ι →₀ ℕ}
    (hk : ∀ j, k j < m) {f : MvPowerSeries ι R} :
    f = monomial k 1 * congruenceNahmSeries A q m k ↔
      coeff k f = 1 ∧ (∀ n i, ¬ k i ≡ n i [MOD m] → coeff n f = 0) ∧
        ∀ j, Polynomial.aeval (torusScaleAlgHom q (Pi.single j 1)).toLinearMap
            (qPochhammer Polynomial.X (Polynomial.C (↑q⁻¹ : R)) m) f =
          C (((((-1) ^ m * q ^ (m * (m + 1) / 2)) ^ A j j : Rˣ) : R)) * X j ^ m *
            torusScale q (m • A.col j) f := by
  have hone : coeff k (monomial k 1 * congruenceNahmSeries A q m k) = 1 := by
    simpa using coeff_add_monomial_mul k 0 (congruenceNahmSeries A q m k) (1 : R)
  have hsupp (n : ι →₀ ℕ) (i : ι) (hi : ¬ k i ≡ n i [MOD m]) :
      coeff n (monomial k 1 * congruenceNahmSeries A q m k) = 0 := by
    rw [coeff_monomial_mul]
    split_ifs with hkn
    · rw [coeff_congruenceNahmSeries_of_not_dvd (i := i), mul_zero]
      rwa [Finsupp.tsub_apply, ← Nat.modEq_iff_dvd' (hkn i)]
    · rfl
  have hsystem (j : ι) :=
    aeval_torusScaleAlgHom_monomial_mul_congruenceNahmSeries hA hq (hk j)
  refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hone, hsupp, hsystem⟩
  refine eq_of_aeval_torusScaleAlgHom_single_eq (m := fun _ ↦ m)
    (fun j ↦ (Nat.zero_le _).trans_lt (hk j) |>.ne') h3 hsystem fun n ↦ ?_
  by_cases hn : ∀ i, k i ≡ n i [MOD m]
  · rcases eq_or_ne n k with rfl | hnk
    · exact .inl (h1.trans hone.symm)
    -- Some coordinate of `n` is at least `m`, and there the operator acts by a unit.
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hnk
    have hmj : m ≤ n j := by
      by_contra! h
      exact hj ((hn j).eq_of_lt_of_lt (hk j) h).symm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hmj
    refine .inr ⟨j, IsUnit.isRegular ?_ |>.left⟩
    rw [Polynomial.eval_qPochhammer, Polynomial.eval_X, Polynomial.eval_C, hd, pow_add,
      qPochhammer_mul_pow_inv, ← pow_succ, isUnit_qPochhammer_iff]
    intro i _
    rw [← pow_add, add_right_comm]
    exact hq _
  · obtain ⟨i, hi⟩ := not_forall.1 hn
    exact .inl ((h2 n i hi).trans (hsupp n i hi).symm)

/-! ### Inversion of `q`, permutations and block sums -/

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

end TauCeti
