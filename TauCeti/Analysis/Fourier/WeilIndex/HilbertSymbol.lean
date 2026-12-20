/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.WeilIndex.Signature
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean

/-!
# The real Weil index and the Hilbert symbol

For the character `η(t) = exp (2πi c t)`, with `c ≠ 0`, the normalized one-dimensional
Weil index is `γ(a, η) = γ(c a x²) / γ(c x²)`. It is `1` for positive `a`, and
`-i sign(c)` for negative `a`. Its failure to be multiplicative is exactly the real
norm-equation Hilbert symbol, independently of `c`. Changing `η` to `η(b ·)` gives
the same Hilbert-symbol factor. In particular the normalized index is a fourth root
of unity and its square is `(-1, a)`.

The parameter `c` denotes the coefficient of the character actually used in the index.
Thus the convention `η = ψ / 2`, for `ψ(t) = exp (2πi r t)`, is obtained with `c = r / 2`.
All indices below are the analytically defined `Real.weilIndex`, rather than values
defined by these identities.

For a diagonal quadratic form, these laws give the determinant–Hasse formula: its index
is the normalized index of the product of its coefficients, times the dimension-th power
of the one-dimensional index and the product of the pairwise Hilbert symbols. These are
the scalar factors used to normalize Weil operators on the symplectic Levi subgroup.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, Lemmas 4.1–4.2,
  pp. 17–18, for the normalized index and Hilbert-symbol identities.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964),
  143–211, I.§14, Théorème 2, for the real Weil index.
-/

public noncomputable section

open Complex

namespace Real

/-- The normalized real Weil index for `η(t) = exp (2πi c t)`:
`γ(a, η) = γ(c a x²) / γ(c x²)`. Both parameters are nonzero. -/
def normalizedWeilIndex (c a : ℝˣ) : ℂ :=
  weilIndex (((c * a : ℝˣ) : ℝ) • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) /
    weilIndex ((c : ℝ) • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0)

/-- The normalized index is the quotient of the two unnormalized indices. -/
theorem normalizedWeilIndex_def (c a : ℝˣ) :
    normalizedWeilIndex c a =
      weilIndex (((c * a : ℝˣ) : ℝ) • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) /
        weilIndex ((c : ℝ) • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) := (rfl)

/-- The normalized index expressed using the signs of its two nonzero real parameters. -/
theorem normalizedWeilIndex_eq_exp (c a : ℝˣ) :
    normalizedWeilIndex c a =
      cexp (π * ((Real.sign ((c * a : ℝˣ) : ℝ) : ℂ) - Real.sign (c : ℝ)) / 4 * I) := by
  rw [normalizedWeilIndex_def, weilIndex_smul_proj_zero_zero (c * a).ne_zero,
    weilIndex_smul_proj_zero_zero c.ne_zero, ← Complex.exp_sub]
  congr 1
  ring

/-- The normalized index is `1` on positive numbers and `-i sign(c)` on negative numbers. -/
theorem normalizedWeilIndex_eq_ite (c a : ℝˣ) :
    normalizedWeilIndex c a = if 0 < (a : ℝ) then 1 else -(Real.sign (c : ℝ) : ℂ) * I := by
  rw [normalizedWeilIndex_eq_exp, Units.val_mul]
  rcases c.ne_zero.lt_or_gt with hc | hc <;> rcases a.ne_zero.lt_or_gt with ha | ha
  · norm_num [Real.sign, mul_pos_iff, mul_neg_iff, hc, ha, hc.not_gt, ha.not_gt]
    convert Complex.exp_pi_div_two_mul_I using 2; ring
  · norm_num [Real.sign, mul_pos_iff, mul_neg_iff, hc, ha, hc.not_gt, ha.not_gt]
  · norm_num [Real.sign, mul_pos_iff, mul_neg_iff, hc, ha, hc.not_gt, ha.not_gt]
    convert Complex.exp_neg_pi_div_two_mul_I using 2; ring
  · norm_num [Real.sign, mul_pos_iff, mul_neg_iff, hc, ha, hc.not_gt, ha.not_gt]

/-- Positive arguments have normalized Weil index `1`. -/
@[simp]
theorem normalizedWeilIndex_of_pos (c : ℝˣ) {a : ℝˣ} (ha : 0 < (a : ℝ)) :
    normalizedWeilIndex c a = 1 := by
  simp [normalizedWeilIndex_eq_ite, ha]

/-- The normalized real Weil index has modulus one. -/
@[simp]
theorem norm_normalizedWeilIndex (c a : ℝˣ) : ‖normalizedWeilIndex c a‖ = 1 := by
  rw [normalizedWeilIndex_eq_exp]
  exact_mod_cast Complex.norm_exp_ofReal_mul_I
    (π * (Real.sign ((c * a : ℝˣ) : ℝ) - Real.sign (c : ℝ)) / 4)

/-- **Hilbert-symbol multiplication law** for the normalized real Weil index. -/
theorem normalizedWeilIndex_mul (c a b : ℝˣ) :
    normalizedWeilIndex c (a * b) =
      (TauCeti.hilbertSymbol a b : ℤ) * normalizedWeilIndex c a * normalizedWeilIndex c b := by
  rcases a.ne_zero.lt_or_gt with ha | ha <;> rcases b.ne_zero.lt_or_gt with hb | hb <;>
    rcases c.ne_zero.lt_or_gt with hc | hc <;>
    norm_num [normalizedWeilIndex_eq_ite, TauCeti.hilbertSymbol_real, Real.sign,
      mul_pos_iff, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt]

/-- **Change of character**: replacing `η(t)` by `η(b t)` multiplies the index by `(a,b)`. -/
theorem normalizedWeilIndex_mul_left (c a b : ℝˣ) :
    normalizedWeilIndex (c * b) a =
      (TauCeti.hilbertSymbol a b : ℤ) * normalizedWeilIndex c a := by
  rcases a.ne_zero.lt_or_gt with ha | ha <;> rcases b.ne_zero.lt_or_gt with hb | hb <;>
    rcases c.ne_zero.lt_or_gt with hc | hc <;>
    norm_num [normalizedWeilIndex_eq_ite, TauCeti.hilbertSymbol_real, Real.sign,
      mul_pos_iff, mul_neg_iff, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt]

/-- The square of the normalized index is the real Hilbert symbol `(-1,a)`. -/
theorem normalizedWeilIndex_sq (c a : ℝˣ) :
    normalizedWeilIndex c a ^ 2 = (TauCeti.hilbertSymbol (-1) a : ℤ) := by
  rcases a.ne_zero.lt_or_gt with ha | ha <;> rcases c.ne_zero.lt_or_gt with hc | hc <;>
    norm_num [normalizedWeilIndex_eq_ite, TauCeti.hilbertSymbol_real, Real.sign,
      ha, hc, ha.not_gt, hc.not_gt]

/-- The normalized real Weil index is a fourth root of unity. -/
@[simp]
theorem normalizedWeilIndex_pow_four (c a : ℝˣ) : normalizedWeilIndex c a ^ 4 = 1 := by
  calc
    normalizedWeilIndex c a ^ 4 = (normalizedWeilIndex c a ^ 2) ^ 2 := by ring
    _ = 1 := by
      rw [normalizedWeilIndex_sq, TauCeti.hilbertSymbol_real]
      split_ifs <;> norm_num

/-- The normalized index depends only on the square class of its argument. -/
@[simp]
theorem normalizedWeilIndex_mul_sq (c a b : ℝˣ) :
    normalizedWeilIndex c (a * b ^ 2) = normalizedWeilIndex c a := by
  rw [normalizedWeilIndex_eq_ite, normalizedWeilIndex_eq_ite]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val,
    mul_pos_iff_of_pos_right (sq_pos_of_ne_zero b.ne_zero)]

/-- **Product formula for normalized real indices.** The correction to multiplicativity
over a finite family is the product of the Hilbert symbols over its increasing pairs. -/
theorem prod_normalizedWeilIndex {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (c : ℝˣ) (a : ι → ℝˣ) :
    ∏ i ∈ s, normalizedWeilIndex c (a i) =
      normalizedWeilIndex c (∏ i ∈ s, a i) *
        ∏ i ∈ s, ∏ j ∈ s with i < j, ((TauCeti.hilbertSymbol (a i) (a j) : ℤ) : ℂ) := by
  classical
  -- Adding the largest index introduces just the Hilbert symbols pairing it with the old ones.
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert k s hmax ih =>
    have hk : k ∉ s := fun h ↦ (lt_irrefl k) (hmax k h)
    have htop : ∏ j ∈ s with k < j,
        ((TauCeti.hilbertSymbol (a k) (a j) : ℤ) : ℂ) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      exact False.elim ((hmax j (Finset.mem_filter.mp hj).1).not_gt
        (Finset.mem_filter.mp hj).2)
    have hpairs :
        (∏ i ∈ insert k s, ∏ j ∈ insert k s with i < j,
          ((TauCeti.hilbertSymbol (a i) (a j) : ℤ) : ℂ)) =
        (∏ i ∈ s, ((TauCeti.hilbertSymbol (a i) (a k) : ℤ) : ℂ)) *
          ∏ i ∈ s, ∏ j ∈ s with i < j,
            ((TauCeti.hilbertSymbol (a i) (a j) : ℤ) : ℂ) := by
      rw [Finset.prod_insert hk]
      simp only [Finset.filter_insert, lt_irrefl, ↓reduceIte, htop, one_mul]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hmax i hi, hk]
    have hsymbol :
        ((TauCeti.hilbertSymbol (∏ i ∈ s, a i) (a k) : ℤ) : ℂ) =
          ∏ i ∈ s, ((TauCeti.hilbertSymbol (a i) (a k) : ℤ) : ℂ) := by
      let f : ℝˣ →* ℤˣ :=
        { toFun := fun x ↦ TauCeti.hilbertSymbol x (a k)
          map_one' := by simp
          map_mul' := fun x y ↦ by simp }
      exact_mod_cast map_prod f a s
    rw [Finset.prod_insert hk, Finset.prod_insert hk, hpairs,
      mul_comm (a k), normalizedWeilIndex_mul, hsymbol, ih]
    have hs : (∏ i ∈ s, ((TauCeti.hilbertSymbol (a i) (a k) : ℤ) : ℂ)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_eq_one
      intro i _
      simp only [TauCeti.hilbertSymbol_real]
      split_ifs <;> norm_num
    linear_combination -normalizedWeilIndex c (a k) *
      normalizedWeilIndex c (∏ i ∈ s, a i) *
      (∏ i ∈ s, ∏ j ∈ s with i < j,
        ((TauCeti.hilbertSymbol (a i) (a j) : ℤ) : ℂ)) * hs

/-- Multiplying the normalized index by its denominator recovers the unnormalized index. -/
theorem normalizedWeilIndex_mul_weilIndex (c a : ℝˣ) :
    normalizedWeilIndex c a *
        weilIndex ((c : ℝ) • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) =
      weilIndex (((c * a : ℝˣ) : ℝ) •
        QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) := by
  rw [normalizedWeilIndex_def, div_mul_cancel₀]
  rw [weilIndex_smul_proj_zero_zero c.ne_zero]
  exact Complex.exp_ne_zero _

/-- The real Weil index of a diagonal form is the product of its one-dimensional indices. -/
theorem weilIndex_weightedSumSquares_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝˣ) :
    weilIndex (QuadraticMap.weightedSumSquares ℝ fun i ↦ (a i : ℝ)) =
      ∏ i, weilIndex ((a i : ℝ) •
        QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) := by
  rw [weilIndex_weightedSumSquares (fun i ↦ (a i).ne_zero)]
  simp_rw [weilIndex_smul_proj_zero_zero (a _).ne_zero]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]

/-- **The real determinant–Hasse formula.** For the character `exp (2πi c t)`, the index
of `∑ aᵢ xᵢ²` is the normalized index of `∏ aᵢ`, times the `dimension`-th power of the
one-dimensional index, times the Hasse product `∏ᵢ<ⱼ (aᵢ,aⱼ)`. The determinant here is
the product of the quadratic coefficients, rather than that of the full polar form. -/
theorem weilIndex_weightedSumSquares_eq_normalizedWeilIndex {ι : Type*}
    [Fintype ι] [LinearOrder ι] (c : ℝˣ) (a : ι → ℝˣ) :
    weilIndex (QuadraticMap.weightedSumSquares ℝ fun i ↦ ((c * a i : ℝˣ) : ℝ)) =
      normalizedWeilIndex c (∏ i, a i) *
        weilIndex ((c : ℝ) • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) ^
          Fintype.card ι *
        ∏ i, ∏ j ∈ Finset.univ with i < j,
          ((TauCeti.hilbertSymbol (a i) (a j) : ℤ) : ℂ) := by
  rw [weilIndex_weightedSumSquares_eq_prod]
  simp_rw [← normalizedWeilIndex_mul_weilIndex c]
  rw [Finset.prod_mul_distrib, prod_normalizedWeilIndex]
  simp only [Finset.prod_const, Finset.card_univ]
  ring

end Real
