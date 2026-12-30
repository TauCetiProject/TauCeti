/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.MvPowerSeries.Expand

/-!
# The congruence series of a formal Nahm series

Let `A` be a symmetric integral matrix with index set `ι` and let
`F_A(t, q) = ∑ n, (-1) ^ (diag(A) ⬝ᵥ n) q ^ e(n) t ^ n / ∏ j, (q; q)_{n j}` be its formal Nahm
series, with `e(n) = (nᵀ A n + diag(A) ⬝ᵥ n) / 2`. For a modulus `m` and an exponent `k ∈ ℕ^ι` this
file studies the part of `F_A` with exponents `n ≡ k` modulo `m`, divided by its term at `k`:

`F_{A,m,k}(t, q) = ∑ n ≡ k mod m, (-1) ^ (diag(A) ⬝ᵥ (n - k)) q ^ (e(n) - e(k)) t ^ (n - k)
  ∏ j, (q; q)_{k j} / (q; q)_{n j}`, where `n ≥ k`.

It has constant coefficient `1`, and its exponents lie in `m ℕ^ι`. The sum `F_A` is recovered from
the series with `0 ≤ k j < m`, for every unit `q`. If moreover every `1 - q ^ n` with `n > 0` is a
unit, then for these `k` the series `H = t ^ k F_{A,m,k}` satisfies the system of `q`-difference
equations of order `m`

`∏ s < m, (1 - q ^ (-s) σ_j) H =
  (-1) ^ (m A j j) q ^ (A j j m (m + 1) / 2) t_j ^ m σ^{m A_{*, j}} H`,

one for each `j`, where `σ_j` is the `q`-shift of the variable `t j` and `A_{*, j}` is the `j`-th
column of `A`. Under the same hypothesis it is the only solution with exponents in `k + m ℕ^ι` and
coefficient `1` at `t ^ k`.
For `m = 1` this is the first order system of `F_A`.

The quotient `(q; q)_{k j} / (q; q)_{k j + p}` is `1 / (q ^ (k j + 1); q)_p`, and the definition
uses `Ring.inverse` of this product. So the constant coefficient is `1` for every unit `q`. When
every `1 - q ^ n` with `n > 0` is a unit, these are the exact inverses. This holds for the variable
`q` of `ℚ(q)`, and for `q = ζ + x` in the Laurent series in `x` over a field of characteristic zero
that contains the root of unity `ζ`.

The definition `TauCeti.congruenceNahmSeries A q m k`, the case `m = 1`, `k = 0`, which is `F_A`,
and the laws for coefficient homomorphisms, inversion of `q`, permutations and block sums are in
`TauCeti.NumberTheory.NahmSeries.FormalSeries.Basic`.

## Main results

* `TauCeti.coeff_monomial_mul_congruenceNahmSeries`,
  `TauCeti.sum_monomial_mul_congruenceNahmSeries`: the part of `F_A` in one residue class, and `F_A`
  as the sum of these parts.
* `TauCeti.aeval_torusScaleAlgHom_monomial_mul_congruenceNahmSeries`: the system of order `m`,
  when every `1 - q ^ n` with `n > 0` is a unit.
* `TauCeti.eq_monomial_mul_congruenceNahmSeries_iff`: the system, the support and the initial
  coefficient characterize `t ^ k F_{A,m,k}`, under the same hypothesis.
* `TauCeti.exists_expand_eq_congruenceNahmSeries`: `F_{A,m,k}` is a power series in the `t j ^ m`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, (32), for the series, and Theorem 8 with (165) for the system of order
  `m` and the uniqueness argument. In rank one (165) prints the sign `(-1) ^ (A m (m + 1) / 2)`. The
  sign proved here is `(-1) ^ (m A)`, which is different for `A = 1` and `m = 2`.
-/

public section

open Matrix MvPowerSeries

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The congruence series is a power series in the `m`-th powers of the variables. -/
theorem exists_expand_eq_congruenceNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) {m : ℕ} (hm : m ≠ 0)
    (k : ι →₀ ℕ) : ∃ f : MvPowerSeries ι R, expand m hm f = congruenceNahmSeries A q m k :=
  (exists_expand_eq_iff m hm).2 fun _ _ ↦ coeff_congruenceNahmSeries_of_not_dvd A q k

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

/-- The value of the operator `(X; q⁻¹)_m` of order `m` at `q ^ (d + m)`. -/
private theorem eval_qPochhammer_X_C_inv (q : Rˣ) (d m : ℕ) :
    (qPochhammer Polynomial.X (Polynomial.C (↑q⁻¹ : R)) m).eval ((q : R) ^ (d + m)) =
      qPochhammer ((q : R) ^ (d + 1)) q m := by
  rw [Polynomial.eval_qPochhammer, Polynomial.eval_X, Polynomial.eval_C, pow_add,
    qPochhammer_mul_pow_inv, ← pow_succ]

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
      mul_left_comm (u : R), hH, hdot, add_comm m, eval_qPochhammer_X_C_inv]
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
    rw [hd, eval_qPochhammer_X_C_inv]
    exact (isUnit_qPochhammer_pow_succ_iff _ d m).2 fun i _ ↦ hq (d + i)
  · obtain ⟨i, hi⟩ := not_forall.1 hn
    exact .inl ((h2 n i hi).trans (hsupp n i hi).symm)

end TauCeti
