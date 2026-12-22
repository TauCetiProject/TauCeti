/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Exponent
public import TauCeti.RingTheory.MvPowerSeries.QShift
public import TauCeti.RingTheory.QCalculus.Series
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# The formal Nahm series and its `q`-difference system

Let `A` be a symmetric integral matrix with index set `ι`, possibly singular or indefinite. Its
*formal Nahm series* is the power series

`F_A(t, q) = ∑ n, (-1) ^ (diag(A) ⬝ᵥ n) q ^ e(n) t ^ n / ∏ j, (q; q)_{n j}`,

where `e(n) = (nᵀ A n + diag(A) ⬝ᵥ n) / 2` and `n` runs over `ℕ^ι`,
in the variables `t j`. The exponents of `q` can be negative, so `q` is a unit of the coefficient
ring `R`; the universal case is the variable `q` of `ℚ(q)`. Nothing here refers to convergence, and
no positivity of `A` is assumed.

Write `σ^a` for the `q`-shift `t i ↦ q ^ a i * t i` (`MvPowerSeries.qShift`). The main result is
that `F_A` solves the system of `q`-difference equations

`F_A - σ_j F_A = (-q) ^ A j j * t j * σ^{A_{*, j}} F_A`, one for each `j`,

where `σ_j` shifts the variable `t j` alone and `A_{*, j}` is the whole `j`-th column of `A`, and
that it is the only solution with constant coefficient `1`.

The coefficients use `Ring.inverse` for the denominators, as in `TauCeti.qPochhammerInvSeries`. When
every `1 - q ^ n` with `n > 0` is a unit these are the exact inverses. The identities that need this
assume it; permutations, block sums, inversion of `q` and the product formulas do not.

## Main definitions

* `TauCeti.formalNahmSeries A q`: the formal Nahm series of `A`.

## Main results

* `TauCeti.formalNahmSeries_qDifference`: the `q`-difference system.
* `TauCeti.eq_formalNahmSeries_iff`: the system and the constant coefficient `1` characterize the
  formal Nahm series.
* `TauCeti.formalNahmSeries_inv`: inversion of `q` exchanges `A` and `1 - A`.
* `TauCeti.formalNahmSeries_submatrix`, `TauCeti.formalNahmSeries_fromBlocks`: a permutation of the
  coordinates renames the variables, and a block diagonal sum gives a product.
* `TauCeti.formalNahmSeries_zero`, `TauCeti.formalNahmSeries_one`: for `A = 0` and `A = 1` the
  series is a product of the Euler series `1 / (t j; q)_∞` and `(q t j; q)_∞` respectively.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, (31)–(33), and §2.4, (78).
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

@[simp]
theorem constantCoeff_formalNahmSeries (A : Matrix ι ι ℤ) (q : Rˣ) :
    constantCoeff (formalNahmSeries A q) = 1 := by
  have h : (fun i ↦ (((0 : ι →₀ ℕ) i : ℕ) : ℤ)) = 0 := by ext; simp
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalNahmSeries, h]
  simp

/-- Without variables the formal Nahm series is `1`. -/
@[simp]
theorem formalNahmSeries_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℤ) (q : Rˣ) :
    formalNahmSeries A q = 1 := by
  ext n
  obtain rfl : n = 0 := Subsingleton.elim _ _
  simp

/-- The formal Nahm series commutes with coefficient homomorphisms when every `1 - q ^ n` with
`n > 0` is a unit. -/
theorem map_formalNahmSeries (φ : R →+* S) (A : Matrix ι ι ℤ) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) :
    map φ (formalNahmSeries A q) = formalNahmSeries A (Units.map (φ : R →* S) q) := by
  ext n
  have h (k : ℕ) : φ (Ring.inverse (qPochhammer (q : R) q k)) =
      Ring.inverse (qPochhammer (φ q) (φ q) k) := by
    rw [← map_qPochhammer]
    exact ((isUnit_qPochhammer_self_iff _ k).2 fun i _ ↦ hq i).map_ringInverse φ
  have hu (u : Rˣ) : φ u = (Units.map (φ : R →* S) u : S) := (Units.coe_map _ u).symm
  rw [coeff_map, coeff_formalNahmSeries, coeff_formalNahmSeries, map_mul, map_prod, hu, map_mul,
    map_zpow, map_zpow]
  simp only [h]
  congr 4
  ext
  simp

/-! ### The `q`-difference system -/

/-- The recursion of the coefficients of the formal Nahm series in the direction of the variable
`t j`. This is the coefficientwise form of `formalNahmSeries_qDifference`. -/
private theorem one_sub_pow_mul_coeff_formalNahmSeries {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (j : ι) (m : ι →₀ ℕ) :
    (1 - (q : R) ^ (m j + 1)) * coeff (Finsupp.single j 1 + m) (formalNahmSeries A q) =
      (((-q) ^ A j j : Rˣ) : R) *
        (((q ^ (A.col j ⬝ᵥ fun i ↦ (m i : ℤ)) : Rˣ) : R) * coeff m (formalNahmSeries A q)) := by
  classical
  have hn : (fun i ↦ (((Finsupp.single j 1 + m : ι →₀ ℕ) i : ℕ) : ℤ)) =
      Pi.single j 1 + fun i ↦ (m i : ℤ) := by
    ext i
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h.symm]
  have hcol : Pi.single j 1 ⬝ᵥ A *ᵥ (fun i ↦ (m i : ℤ)) = A.col j ⬝ᵥ fun i ↦ (m i : ℤ) := by
    rw [hA.dotProduct_mulVec_comm, dotProduct_comm, mulVec_single_one]
  -- Only the factor of the denominator at `j` changes.
  have hprod : (1 - (q : R) ^ (m j + 1)) *
      ∏ i, Ring.inverse (qPochhammer (q : R) q ((Finsupp.single j 1 + m : ι →₀ ℕ) i)) =
        ∏ i, Ring.inverse (qPochhammer (q : R) q (m i)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ Ring.inverse (qPochhammer (q : R) q (m i)))
        (Finset.mem_univ j), ← mul_assoc]
    congr 1
    · rw [add_apply, Finsupp.single_eq_same, add_comm 1 (m j), qPochhammer_succ,
        ← pow_succ', Ring.inverse_mul (Or.inr (hq _)), ← mul_assoc,
        Ring.mul_inverse_cancel _ (hq _), one_mul]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.ne_of_mem_erase hi).symm]
  have hunit (d e c : ℤ) : (-1 : Rˣ) ^ (A j j + d) * q ^ (A j j + e + c) =
      (-q) ^ A j j * (q ^ c * ((-1) ^ d * q ^ e)) := by
    rw [neg_eq_neg_one_mul q, _root_.mul_zpow, _root_.zpow_add, _root_.zpow_add, _root_.zpow_add]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [coeff_formalNahmSeries, coeff_formalNahmSeries, hn, formalExponent_add hA, hcol,
    dotProduct_add, dotProduct_single_one, formalExponent_single_one, diag_apply, hunit, ← hprod]
  simp only [Units.val_mul]
  ring

/-- **The `q`-difference system of the formal Nahm series.** For a symmetric integral matrix `A`,
`F_A - σ_j F_A = (-q) ^ A j j * t j * σ^{A_{*, j}} F_A`, where `σ_j` multiplies `t j` by `q` and
`σ^{A_{*, j}}` multiplies every variable `t i` by `q ^ A i j`. -/
theorem formalNahmSeries_qDifference [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (j : ι) :
    formalNahmSeries A q - qShift q (Pi.single j 1) (formalNahmSeries A q) =
      C (((-q) ^ A j j : Rˣ) : R) * X j * qShift q (A.col j) (formalNahmSeries A q) := by
  ext n
  rw [coeff_sub_qShift_single, mul_assoc, coeff_C_mul]
  by_cases hj : n j = 0
  · have h0 : coeff n (X j * qShift q (A.col j) (formalNahmSeries A q)) = 0 :=
      X_dvd_iff.1 (dvd_mul_right _ _) n hj
    simp [hj, h0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = Finsupp.single j 1 + m :=
      le_iff_exists_add.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
    have hsum : (m.sum fun i k ↦ A.col j i * (k : ℤ)) = A.col j ⬝ᵥ fun i ↦ (m i : ℤ) :=
      Finsupp.sum_fintype _ _ (by simp)
    rw [X_def, coeff_add_monomial_mul, one_mul, coeff_qShift, hsum, add_apply,
      Finsupp.single_eq_same, add_comm 1 (m j)]
    exact one_sub_pow_mul_coeff_formalNahmSeries hA hq j m

/-- **Characterization of the formal Nahm series.** It is the only power series with constant
coefficient `1` that satisfies the `q`-difference system `formalNahmSeries_qDifference`. -/
theorem eq_formalNahmSeries_iff [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : Rˣ}
    (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) {f : MvPowerSeries ι R} :
    f = formalNahmSeries A q ↔ constantCoeff f = 1 ∧
      ∀ j, f - qShift q (Pi.single j 1) f =
        C (((-q) ^ A j j : Rˣ) : R) * X j * qShift q (A.col j) f := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact ⟨constantCoeff_formalNahmSeries A q, formalNahmSeries_qDifference hA hq⟩
  · exact eq_of_sub_qShift_single_eq (fun n ↦ (hq n).isRegular) h.2
      (formalNahmSeries_qDifference hA hq) (by simp [h.1])

/-! ### Permutations and block sums -/

/-- Permuting the coordinates of `A` renames the variables of the formal Nahm series. -/
theorem formalNahmSeries_submatrix (A : Matrix ι ι ℤ) (e : ι ≃ κ) (q : Rˣ) :
    formalNahmSeries (A.submatrix e.symm e.symm) q = rename e (formalNahmSeries A q) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m : ι →₀ ℕ, n = m.equivMapDomain e :=
    ⟨n.equivMapDomain e.symm, by ext; simp⟩
  have hn : (fun i ↦ ((m.equivMapDomain e) i : ℤ)) = (fun i ↦ (m i : ℤ)) ∘ e.symm := by
    ext; simp
  rw [coeff_equivMapDomain_rename, coeff_formalNahmSeries, coeff_formalNahmSeries, hn,
    formalExponent_submatrix, diag_submatrix, comp_equiv_dotProduct_comp_equiv]
  congr 1
  exact Fintype.prod_equiv e.symm _ _ fun i ↦ by simp

/-- The formal Nahm series of a block diagonal sum is the product of the two formal Nahm series, in
disjoint sets of variables. -/
theorem formalNahmSeries_fromBlocks {A : Matrix ι ι ℤ} (hA : A.IsSymm) (B : Matrix κ κ ℤ)
    (q : Rˣ) :
    formalNahmSeries (fromBlocks A 0 0 B) q =
      rename Function.Embedding.inl (formalNahmSeries A q) *
        rename Function.Embedding.inr (formalNahmSeries B q) := by
  ext n
  obtain ⟨⟨m, k⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective n
  have hsplit : Finsupp.sumFinsuppEquivProdFinsupp.symm (m, k) =
      m.embDomain (Function.Embedding.inl : ι ↪ ι ⊕ κ) +
        k.embDomain (Function.Embedding.inr : κ ↪ ι ⊕ κ) := by
    ext (i | i) <;> simp [Finsupp.embDomain_inl, Finsupp.embDomain_inr]
  have hn : (fun i ↦ ((Finsupp.sumFinsuppEquivProdFinsupp.symm (m, k)) i : ℤ)) =
      Sum.elim (fun i ↦ (m i : ℤ)) fun i ↦ (k i : ℤ) := by
    ext (i | i) <;> simp
  have hdiag : (fromBlocks A 0 0 B).diag = Sum.elim A.diag B.diag := by
    ext (i | i) <;> rfl
  rw [coeff_formalNahmSeries, hn, formalExponent_fromBlocks hA, hdiag,
    sumElim_dotProduct_sumElim, Fintype.prod_sum_type, hsplit,
    coeff_embDomain_add_embDomain_rename_mul_rename _ _ (by simp), ← hsplit,
    coeff_formalNahmSeries, coeff_formalNahmSeries, _root_.zpow_add, _root_.zpow_add]
  simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  push_cast
  ring

/-! ### Inversion of `q` and Euler products -/

/-- **Inversion of `q`** exchanges the matrices `A` and `1 - A`: `F_A(t, q⁻¹) = F_{1 - A}(t, q)`. -/
theorem formalNahmSeries_inv [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ) :
    formalNahmSeries A q⁻¹ = formalNahmSeries (1 - A) q := by
  ext n
  -- The coefficients of `qPochhammerInvSeries_inv` invert the base of one denominator.
  have hinv (k : ℕ) : Ring.inverse (qPochhammer ((q⁻¹ : Rˣ) : R) (q⁻¹ : Rˣ) k) =
      (((-1) ^ k * q ^ (k * (k + 1) / 2) : Rˣ) : R) * Ring.inverse (qPochhammer (q : R) q k) := by
    have hexp : k * (k + 1) / 2 = k + k * (k - 1) / 2 := by
      simpa [mul_comm, add_comm] using Nat.triangle_succ k
    have h := congrArg (PowerSeries.coeff k) (qPochhammerInvSeries_inv q)
    rw [coeff_qPochhammerInvSeries, PowerSeries.coeff_rescale, coeff_qPochhammerSeries] at h
    rw [h, hexp, pow_add]
    push_cast
    ring
  have hexp := formalExponent_sub_left 1 hA fun i ↦ (n i : ℤ)
  rw [formalExponent_one] at hexp
  have hsign : (-1 : Rˣ) ^ (((1 - A).diag) ⬝ᵥ fun i ↦ (n i : ℤ)) =
      (-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) * ∏ i, (-1) ^ n i := by
    have h1 : (1 - A).diag ⬝ᵥ (fun i ↦ (n i : ℤ)) =
        -(A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) + ((∑ i, n i : ℕ) : ℤ) := by
      rw [diag_sub, diag_one, sub_dotProduct, one_dotProduct]
      push_cast
      ring
    rw [h1, _root_.zpow_add, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg_one, zpow_natCast,
      Finset.prod_pow_eq_pow_sum]
  rw [coeff_formalNahmSeries, coeff_formalNahmSeries, hexp, hsign, _root_.zpow_sub, zpow_natCast,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [hinv, Finset.prod_mul_distrib, _root_.inv_zpow, ← Units.coe_prod]
  push_cast
  ring

/-- For `A = 0` the formal Nahm series is the product of the Euler series `1 / (t j; q)_∞`. -/
theorem formalNahmSeries_zero (q : Rˣ) :
    formalNahmSeries (0 : Matrix ι ι ℤ) q =
      ∏ j, PowerSeries.toMvPowerSeries j (qPochhammerInvSeries (q : R)) := by
  ext n
  simp [coeff_formalNahmSeries]

/-- For `A = 1` the formal Nahm series is the product of the Euler series `(q t j; q)_∞`. -/
theorem formalNahmSeries_one [DecidableEq ι] (q : Rˣ) :
    formalNahmSeries (1 : Matrix ι ι ℤ) q =
      ∏ j, PowerSeries.toMvPowerSeries j
        (PowerSeries.rescale (q : R) (qPochhammerSeries (q : R))) := by
  rw [← sub_zero (1 : Matrix ι ι ℤ), ← formalNahmSeries_inv isSymm_zero, formalNahmSeries_zero]
  simp only [qPochhammerInvSeries_inv]

end TauCeti
