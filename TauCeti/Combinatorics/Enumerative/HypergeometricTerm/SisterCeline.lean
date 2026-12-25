/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Proper
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Sister Celine's theorem

A proper hypergeometric term
`F(n, k) = P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ` is annihilated by a nonzero
linear recurrence operator `∑_{i ≤ I, j ≤ J} c_{ij}(n) Nʲ Kⁱ` whose coefficients `c_{ij}` are
polynomials in `n` alone, where `N` and `K` are the shifts in `n` and in `k`. In terms of the shift
ratios `ρ(j, i) = F(n + j, k + i) / F(n, k)`, this is the identity of rational functions
`∑_{i ≤ I, j ≤ J} c_{ij}(n) ρ(j, i) = 0`. Such an operator is the starting point of Zeilberger's
theorem: removing its `k`-dependence produces a telescoper.

The bounds on `I` and `J` come from a counting argument. With `α = ∑ |aᵢ| + ∑ |uⱼ|` (the
`n`-weight) and `β = ∑ |bᵢ| + ∑ |vⱼ|` (the `k`-weight), every factorial `ℓ = a n + b k + c` moves by
`a j + b i ∈ [-w, w]` with `w = |a| J + |b| I` over the box `i ≤ I`, `j ≤ J`. Multiplying by
`(ℓ - w)! / ℓ!` for the numerator factorials and by `(ℓ + w)! / ℓ!` for the denominator ones, and
by `P(n, k)`, turns all the `ρ(j, i)` into polynomials whose degree in `k` is at most
`M = deg_k P + 2 (α J + β I)`. When `(I + 1) (J + 1) > M + 1` these `(I + 1) (J + 1)` polynomials
are linearly dependent over the polynomials in `n`.

## Main definitions

* `TauCeti.ProperHypergeometricTerm.nWeight F`: the `n`-weight `∑ |aᵢ| + ∑ |uⱼ|`.
* `TauCeti.ProperHypergeometricTerm.kWeight F`: the `k`-weight `∑ |bᵢ| + ∑ |vⱼ|`.

## Main results

* `TauCeti.ProperHypergeometricTerm.exists_annihilator_of_lt`: in characteristic zero, there is a
  nonzero `k`-free annihilator with `I` shifts in `k` and `J` shifts in `n` as soon as
  `deg_k P + 2 (α J + β I) + 1 < (I + 1) (J + 1)`.
* `TauCeti.ProperHypergeometricTerm.exists_annihilator`: *Sister Celine's theorem*, the case
  `I = 2 α + 1`, `J = deg_k P + 2 β (2 α + 1)`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Sections 4.3–4.4,
  Theorem 4.4.1, p. 65. The theorem is stated there with backward shifts and other explicit
  bounds; the bounds here are those of the counting argument above.
-/

public section

open MvPolynomial Finset

namespace TauCeti

namespace ProperHypergeometricTerm

variable {K : Type*} [CommRing K]

/-- The `n`-weight `∑ᵢ |aᵢ| + ∑ⱼ |uⱼ|` of a proper hypergeometric term
`P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ`. -/
def nWeight (F : ProperHypergeometricTerm K) : ℕ :=
  ((F.num + F.den).map fun abc ↦ abc.1.natAbs).sum

/-- The defining formula of `nWeight`. -/
theorem nWeight_def (F : ProperHypergeometricTerm K) :
    F.nWeight = ((F.num + F.den).map fun abc ↦ abc.1.natAbs).sum := (rfl)

/-- The `k`-weight `∑ᵢ |bᵢ| + ∑ⱼ |vⱼ|` of a proper hypergeometric term
`P(n, k) ∏ᵢ (aᵢ n + bᵢ k + cᵢ)! / ∏ⱼ (uⱼ n + vⱼ k + wⱼ)! · zᵏ`. -/
def kWeight (F : ProperHypergeometricTerm K) : ℕ :=
  ((F.num + F.den).map fun abc ↦ abc.2.1.natAbs).sum

/-- The defining formula of `kWeight`. -/
theorem kWeight_def (F : ProperHypergeometricTerm K) :
    F.kWeight = ((F.num + F.den).map fun abc ↦ abc.2.1.natAbs).sum := (rfl)

/-- The rising factorial `(ℓ + x + 1) (ℓ + x + 2) ⋯ (ℓ + x + e)` for `ℓ = a n + b k + c`, a
polynomial whose image among the rational functions is the factorial ratio
`(ℓ + x + e)! / (ℓ + x)!`. -/
private noncomputable def risingPoly (abc : ℤ × ℤ × K) (x : ℤ) (e : ℕ) :
    MvPolynomial (Fin 2) K :=
  (ascPochhammer _ e).eval (linearForm abc + C ((x + 1 : ℤ) : K))

/-- The affine form `a n + b k + c` has degree at most `1` in `k`. -/
private theorem degreeOf_linearForm_le (abc : ℤ × ℤ × K) : (linearForm abc).degreeOf 1 ≤ 1 := by
  have hX (m : ℤ) (i : Fin 2) : ((m : MvPolynomial (Fin 2) K) * X i).degreeOf 1 ≤ 1 := by
    rw [← map_intCast (C : K →+* MvPolynomial (Fin 2) K)]
    exact (degreeOf_C_mul_le _ 1 _).trans
      ((degreeOf_le_totalDegree _ 1).trans (totalDegree_X_le i))
  rw [linearForm_def]
  exact (degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_add_le 1 _ _).trans
    (max_le (hX _ _) (hX _ _))) (by rw [degreeOf_C]; omega))

/-- The product of `e` affine forms has degree at most `e` in `k`. -/
private theorem degreeOf_risingPoly_le (abc : ℤ × ℤ × K) (x : ℤ) (e : ℕ) :
    (risingPoly abc x e).degreeOf 1 ≤ e := by
  rw [risingPoly, ascPochhammer_eval_eq_prod_range]
  refine (degreeOf_prod_le 1 _ _).trans ?_
  calc ∑ j ∈ range e,
        (linearForm abc + (C ((x + 1 : ℤ) : K) : MvPolynomial (Fin 2) K) + j).degreeOf 1
      ≤ ∑ _j ∈ range e, (1 : ℕ) := sum_le_sum fun j _ ↦ by
        rw [← map_natCast (C : K →+* MvPolynomial (Fin 2) K), add_assoc, ← map_add]
        exact (degreeOf_add_le 1 _ _).trans
          (max_le (degreeOf_linearForm_le abc) (by rw [degreeOf_C]; exact zero_le_one))
    _ = e := by simp

omit [CommRing K] in
/-- The half-width `|a| J + |b| I` of the steps `a j + b i`, for `i ≤ I` and `j ≤ J`, of the
factorial `(a n + b k + c)!`. -/
private def boxWidth (I J : ℕ) (abc : ℤ × ℤ × K) : ℕ :=
  abc.1.natAbs * J + abc.2.1.natAbs * I

omit [CommRing K] in
/-- Over the box `i ≤ I`, `j ≤ J`, the step `a j + b i` of a factorial `(a n + b k + c)!` is at
most its half-width in absolute value. -/
private theorem abs_le_boxWidth (abc : ℤ × ℤ × K) {I J i j : ℕ} (hi : i ≤ I) (hj : j ≤ J) :
    |abc.1 * j + abc.2.1 * i| ≤ boxWidth I J abc := by
  rw [boxWidth]
  push_cast
  calc |abc.1 * j + abc.2.1 * i| ≤ |abc.1 * j| + |abc.2.1 * i| := abs_add_le _ _
    _ = |abc.1| * j + |abc.2.1| * i := by simp [abs_mul]
    _ ≤ |abc.1| * J + |abc.2.1| * I := by gcongr

/-- The polynomial `P(n + j, k + i) zⁱ ∏ᵢ (ℓᵢ + dᵢ)! / (ℓᵢ - wᵢ)! ∏ⱼ (mⱼ + wⱼ)! / (mⱼ + dⱼ)!`, where
`d = a j + b i` is the step of a factorial `ℓ = a n + b k + c` and `w` its half-width over the box
`i ≤ I`, `j ≤ J`: the shift ratio `ρ(j, i)` with a denominator common to the box cleared. -/
private noncomputable def boxNum (F : ProperHypergeometricTerm K) (I J i j : ℕ) :
    MvPolynomial (Fin 2) K :=
  RatFunc₂.polyShift j i F.poly * C (F.base ^ i) *
    (F.num.map fun abc ↦ risingPoly abc (-boxWidth I J abc)
      (abc.1 * j + abc.2.1 * i + boxWidth I J abc).toNat).prod *
    (F.den.map fun abc ↦ risingPoly abc (abc.1 * j + abc.2.1 * i)
      (boxWidth I J abc - (abc.1 * j + abc.2.1 * i)).toNat).prod

/-- Over the box `i ≤ I`, `j ≤ J`, the cleared shift ratios have degree at most
`deg_k P + 2 (α J + β I)` in `k`: each factorial contributes at most twice its half-width. -/
private theorem degreeOf_boxNum_le (F : ProperHypergeometricTerm K) {I J i j : ℕ} (hi : i ≤ I)
    (hj : j ≤ J) :
    (F.boxNum I J i j).degreeOf 1 ≤ F.poly.degreeOf 1 + 2 * (F.nWeight * J + F.kWeight * I) := by
  have hsum : ((F.num + F.den).map fun abc ↦ 2 * boxWidth I J abc).sum =
      2 * (F.nWeight * J + F.kWeight * I) := by
    simp only [boxWidth, nWeight_def, kWeight_def, Multiset.sum_map_mul_left,
      Multiset.sum_map_add, Multiset.sum_map_mul_right]
  have hnum : ((F.num.map fun abc ↦ risingPoly abc (-boxWidth I J abc)
      (abc.1 * j + abc.2.1 * i + boxWidth I J abc).toNat).prod).degreeOf 1 ≤
        (F.num.map fun abc ↦ 2 * boxWidth I J abc).sum := by
    refine (degreeOf_multiset_prod_le 1 _).trans ?_
    rw [Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun abc _ ↦ (degreeOf_risingPoly_le _ _ _).trans ?_
    have := abs_le_boxWidth abc hi hj
    rw [Int.toNat_le]
    push_cast
    linarith [le_abs_self (abc.1 * j + abc.2.1 * i)]
  have hden : ((F.den.map fun abc ↦ risingPoly abc (abc.1 * j + abc.2.1 * i)
      (boxWidth I J abc - (abc.1 * j + abc.2.1 * i)).toNat).prod).degreeOf 1 ≤
        (F.den.map fun abc ↦ 2 * boxWidth I J abc).sum := by
    refine (degreeOf_multiset_prod_le 1 _).trans ?_
    rw [Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun abc _ ↦ (degreeOf_risingPoly_le _ _ _).trans ?_
    have := abs_le_boxWidth abc hi hj
    rw [Int.toNat_le]
    push_cast
    linarith [neg_abs_le (abc.1 * j + abc.2.1 * i)]
  have hP : (RatFunc₂.polyShift j i F.poly * C (F.base ^ i)).degreeOf 1 ≤ F.poly.degreeOf 1 := by
    refine (degreeOf_mul_le 1 _ _).trans ?_
    rw [degreeOf_C, add_zero, RatFunc₂.polyShift_eq_taylor, degreeOf_taylor]
  rw [← hsum, Multiset.map_add, Multiset.sum_add, ← add_assoc]
  exact (degreeOf_mul_le 1 _ _).trans (add_le_add ((degreeOf_mul_le 1 _ _).trans
    (add_le_add hP hnum)) hden)

section IsDomain

variable [IsDomain K]

/-- The image of `risingPoly abc x e` is the factorial ratio `(ℓ + x + e)! / (ℓ + x)!`. -/
private theorem algebraMap_risingPoly (abc : ℤ × ℤ × K) (x : ℤ) (e : ℕ) :
    algebraMap _ (RatFunc₂ K) (risingPoly abc x e) =
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc) + (x : RatFunc₂ K)) e := by
  have h : algebraMap _ (RatFunc₂ K) (linearForm abc) + (x : RatFunc₂ K) + 1 =
      algebraMap _ _ (linearForm abc + C ((x + 1 : ℤ) : K)) := by
    rw [map_add, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, map_intCast]
    push_cast
    ring
  rw [factorialRatio_natCast, h, risingPoly,
    ← ascPochhammer_map (algebraMap (MvPolynomial (Fin 2) K) (RatFunc₂ K)),
    Polynomial.eval_map_apply]

/-- The factor `∏ᵢ (ℓᵢ - wᵢ)! / ℓᵢ! / ∏ⱼ (mⱼ + wⱼ)! / mⱼ! / P(n, k)` common to the shift ratios
over the box `i ≤ I`, `j ≤ J`, where `w` is the half-width of a factorial `ℓ = a n + b k + c`. -/
private noncomputable def boxScale (F : ProperHypergeometricTerm K) (I J : ℕ) : RatFunc₂ K :=
  (F.num.map fun abc ↦
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) (-boxWidth I J abc)).prod /
    (F.den.map fun abc ↦
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) (boxWidth I J abc)).prod /
    algebraMap _ _ F.poly

variable [CharZero K]

/-- A factorial ratio `(ℓ + d)! / ℓ!` with `ℓ = a n + b k + c` does not vanish, provided `d = 0`
when `a = b = 0`. -/
private theorem factorialRatio_linearForm_ne_zero (abc : ℤ × ℤ × K) {d : ℤ}
    (hd : abc.1 = 0 ∧ abc.2.1 = 0 → d = 0) :
    factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) d ≠ 0 := by
  by_cases hab : abc.1 = 0 ∧ abc.2.1 = 0
  · simp [hd hab]
  · exact factorialRatio_ne_zero _ (algebraMap_linearForm_add_intCast_ne_zero
      ((not_and_or.1 hab).imp Int.cast_ne_zero.2 Int.cast_ne_zero.2)) d

/-- A numerator factorial over a box of half-width `w`: `(ℓ + d)! / ℓ!` is `(ℓ - w)! / ℓ!` times
the polynomial `(ℓ + d)! / (ℓ - w)!`. -/
private theorem factorialRatio_eq_mul_risingPoly (abc : ℤ × ℤ × K) {w : ℕ} {d : ℤ}
    (hdw : |d| ≤ w) (hw : abc.1 = 0 ∧ abc.2.1 = 0 → w = 0) :
    factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) d =
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) (-w) *
        algebraMap _ (RatFunc₂ K) (risingPoly abc (-w) (d + w).toNat) := by
  rw [algebraMap_risingPoly, Int.toNat_of_nonneg (by linarith [neg_abs_le d]),
    ← factorialRatio_add_of_ne_zero (factorialRatio_linearForm_ne_zero abc fun h ↦ by
      simp [hw h])]
  congr 1
  ring

/-- A denominator factorial over a box of half-width `w`: `(ℓ + d)! / ℓ!` is `(ℓ + w)! / ℓ!`
divided by the polynomial `(ℓ + w)! / (ℓ + d)!`. -/
private theorem factorialRatio_eq_div_risingPoly (abc : ℤ × ℤ × K) {w : ℕ} {d : ℤ}
    (hdw : |d| ≤ w) (hw : abc.1 = 0 ∧ abc.2.1 = 0 → w = 0) :
    factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) d =
      factorialRatio (algebraMap _ (RatFunc₂ K) (linearForm abc)) w /
        algebraMap _ (RatFunc₂ K) (risingPoly abc d (w - d).toNat) := by
  have hd (h : abc.1 = 0 ∧ abc.2.1 = 0) : d = 0 := abs_nonpos_iff.1 (by simpa [hw h] using hdw)
  have h := factorialRatio_add_of_ne_zero (factorialRatio_linearForm_ne_zero abc hd) (w - d)
  rw [add_sub_cancel] at h
  have hw' := factorialRatio_linearForm_ne_zero abc (d := w) fun h ↦ by simp [hw h]
  rw [h] at hw' ⊢
  rw [algebraMap_risingPoly, Int.toNat_of_nonneg (by linarith [le_abs_self d]),
    mul_div_cancel_right₀ _ (right_ne_zero_of_mul hw')]

/-- **Common denominator** of the shift ratios over a box: for `i ≤ I` and `j ≤ J`, the shift
ratio `ρ(j, i)` is the common factor `boxScale` times the polynomial `boxNum`. -/
private theorem shiftRatio_eq_boxScale_mul (F : ProperHypergeometricTerm K) {I J i j : ℕ}
    (hi : i ≤ I) (hj : j ≤ J) :
    F.shiftRatio j i = F.boxScale I J * algebraMap _ _ (F.boxNum I J i j) := by
  have hw (abc : ℤ × ℤ × K) (h : abc.1 = 0 ∧ abc.2.1 = 0) : boxWidth I J abc = 0 := by
    simp [boxWidth, h.1, h.2]
  have hN := Multiset.map_congr (s := F.num) rfl fun abc _ ↦ (factorialShiftRatio_def abc j i).trans
    (factorialRatio_eq_mul_risingPoly abc (abs_le_boxWidth abc hi hj) (hw abc))
  have hD := Multiset.map_congr (s := F.den) rfl fun abc _ ↦ (factorialShiftRatio_def abc j i).trans
    (factorialRatio_eq_div_risingPoly abc (abs_le_boxWidth abc hi hj) (hw abc))
  have hz : algebraMap K (RatFunc₂ K) F.base =
      algebraMap _ (RatFunc₂ K) (C F.base : MvPolynomial (Fin 2) K) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [shiftRatio_def, hN, hD, Multiset.prod_map_mul, Multiset.prod_map_div, hz, boxScale, boxNum]
  simp only [map_mul, map_pow, map_multiset_prod, Multiset.map_map, Function.comp_def,
    div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- In characteristic zero, a proper hypergeometric term `F` has a nonzero annihilating operator
`∑_{i ≤ I, j ≤ J} c_{ij}(n) Nʲ Kⁱ` with coefficients `c_{ij}` that are polynomials in `n` alone, as
soon as `deg_k P + 2 (α J + β I) + 1 < (I + 1) (J + 1)`, where `α` and `β` are the `n`- and
`k`-weights of `F`. In terms of the shift ratios this is
`∑_{i ≤ I, j ≤ J} c_{ij}(n) ρ(j, i) = 0`. -/
theorem exists_annihilator_of_lt (F : ProperHypergeometricTerm K) {I J : ℕ}
    (h : F.poly.degreeOf 1 + 2 * (F.nWeight * J + F.kWeight * I) + 1 < (I + 1) * (J + 1)) :
    ∃ c : ℕ → ℕ → Polynomial K, (∃ i ≤ I, ∃ j ≤ J, c i j ≠ 0) ∧
      ∑ i ∈ range (I + 1), ∑ j ∈ range (J + 1), RatFunc₂.polyN (c i j) * F.shiftRatio j i = 0 := by
  classical
  obtain ⟨c, ⟨⟨i₀, j₀⟩, hc₀⟩, hc⟩ := MvPolynomial.exists_sum_toMvPolynomial_mul_eq_zero
    (fun x : Fin (I + 1) × Fin (J + 1) ↦ F.boxNum I J x.1 x.2)
    (fun x ↦ F.degreeOf_boxNum_le (Nat.lt_succ_iff.1 x.1.isLt) (Nat.lt_succ_iff.1 x.2.isLt))
    (by simpa using h)
  refine ⟨fun i j ↦ if h : i < I + 1 ∧ j < J + 1 then c (⟨i, h.1⟩, ⟨j, h.2⟩) else 0,
    ⟨i₀, Nat.lt_succ_iff.1 i₀.isLt, j₀, Nat.lt_succ_iff.1 j₀.isLt, by
      simpa only [Fin.is_lt, and_self, ↓reduceDIte, Fin.eta] using hc₀⟩, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j ↦ RatFunc₂.polyN _ * F.shiftRatio j _)]
  calc ∑ i : Fin (I + 1), ∑ j : Fin (J + 1),
        RatFunc₂.polyN (if h : (i : ℕ) < I + 1 ∧ (j : ℕ) < J + 1 then c (⟨i, h.1⟩, ⟨j, h.2⟩)
          else 0) * F.shiftRatio j i
      = F.boxScale I J * algebraMap _ _ (∑ x : Fin (I + 1) × Fin (J + 1),
          (c x).toMvPolynomial 0 * F.boxNum I J x.1 x.2) := by
        rw [Fintype.sum_prod_type, map_sum, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.is_lt, and_self, ↓reduceDIte, Fin.eta]
        rw [F.shiftRatio_eq_boxScale_mul (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 j.isLt),
          RatFunc₂.polyN_apply, map_mul]
        ring
    _ = 0 := by rw [hc, map_zero, mul_zero]

/-- **Sister Celine's theorem** (Petkovšek–Wilf–Zeilberger, Theorem 4.4.1, with the bounds of the
counting argument). In characteristic zero, a proper hypergeometric term `F` with `n`-weight `α`
and `k`-weight `β` is annihilated by a nonzero operator `∑_{i ≤ I, j ≤ J} c_{ij}(n) Nʲ Kⁱ` whose
coefficients are polynomials in `n` alone, with `I = 2 α + 1` and `J = deg_k P + 2 β (2 α + 1)`:
`∑_{i ≤ I, j ≤ J} c_{ij}(n) ρ(j, i) = 0` for the shift ratios `ρ(j, i) = F(n + j, k + i) / F(n, k)`,
with some `c_{ij} ≠ 0`. -/
theorem exists_annihilator (F : ProperHypergeometricTerm K) :
    ∃ c : ℕ → ℕ → Polynomial K,
      (∃ i ≤ 2 * F.nWeight + 1, ∃ j ≤ F.poly.degreeOf 1 + 2 * F.kWeight * (2 * F.nWeight + 1),
        c i j ≠ 0) ∧
      ∑ i ∈ range (2 * F.nWeight + 2),
        ∑ j ∈ range (F.poly.degreeOf 1 + 2 * F.kWeight * (2 * F.nWeight + 1) + 1),
          RatFunc₂.polyN (c i j) * F.shiftRatio j i = 0 := by
  refine F.exists_annihilator_of_lt ?_
  set α := F.nWeight
  set β := F.kWeight
  set p := F.poly.degreeOf 1
  nlinarith [Nat.zero_le (p * α), Nat.zero_le (β * α), Nat.zero_le (β * α * α)]

end IsDomain

end ProperHypergeometricTerm

end TauCeti
