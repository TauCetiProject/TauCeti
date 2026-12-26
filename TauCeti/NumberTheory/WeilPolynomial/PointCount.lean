/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
public import TauCeti.NumberTheory.WeilPolynomial.Power
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.Analysis.Normed.Ring.CyclicResultant
import TauCeti.NumberTheory.WeilPolynomial.RealWeil.Basic

/-!
# Point counts determined by a Weil polynomial

Let `P` be a monic integer polynomial with complex roots `α₁, …, αₙ`, counted with multiplicity,
and let `q` and `r` be natural numbers. The *virtual curve count* is
`TauCeti.virtualCurveCount q hP r = q ^ r + 1 - weilPowerSum hP r`, that is
`N_r = q ^ r + 1 - ∑ αᵢ ^ r`, and the *virtual abelian-variety count* is
`TauCeti.virtualAbvarCount hP r = (weilPower hP r).eval 1`, that is `A_r = ∏ (1 - αᵢ ^ r)`.
The names come from the case where `P` is the Weil polynomial of a curve over a field with `q`
elements: then, for `0 < r`, `N_r` is the number of points of the curve over the extension of
degree `r`, and `A_r` is the number of points of its Jacobian over that extension (Stichtenoth,
§5.1). This file
does not prove these facts; it treats the counts as functions of `P`. For an arbitrary `P` they are
only integers: `(T ^ 2 - 2) ^ 2` is a Weil `2`-polynomial whose second curve count is `-3`.

All complex roots of a Weil `q`-polynomial have modulus `√q`. The triangle inequality then gives
the Weil bounds `(N_r - q ^ r - 1) ^ 2 ≤ n ^ 2 * q ^ r` and
`(√q ^ r - 1) ^ n ≤ |A_r| ≤ (√q ^ r + 1) ^ n`, where `n` is the degree of `P`. For the Weil
polynomial of a curve of genus `g`, `n = 2 * g`.

## Main results

* `TauCeti.virtualCurveCount_eq`, `TauCeti.virtualAbvarCount_eq`, `TauCeti.abs_virtualAbvarCount`:
  the two counts in terms of the complex roots of `P`.
* `TauCeti.virtualCurveCount_weilPower`, `TauCeti.virtualAbvarCount_weilPower`: the counts of the
  `r`-th Weil power at `s` are the counts of `P` at `r * s`.
* `TauCeti.IsWeilPolynomial.virtualCurveCount_sub_sq_le`: the Weil bound for the curve counts.
* `TauCeti.IsWeilPolynomial.abs_virtualAbvarCount_le`,
  `TauCeti.IsWeilPolynomial.le_abs_virtualAbvarCount`: the bounds for the abelian counts.
* `TauCeti.IsWeilPolynomial.virtualAbvarCount_nonneg`,
  `TauCeti.IsWeilPolynomial.virtualAbvarCount_mem_Icc`: for a symmetric Weil polynomial of genus
  `g`, `(√q ^ r - 1) ^ (2 g) ≤ A_r ≤ (√q ^ r + 1) ^ (2 g)`.
* `Polynomial.Monic.eq_of_one_lt_norm_of_virtualAbvarCount_eq`: monic integer polynomials whose
  complex roots have modulus greater than `1` are equal if their abelian counts agree for all
  `0 < r ≤ 2 ^ P.natDegree + 2 ^ Q.natDegree`.
* `TauCeti.IsWeilPolynomial.eq_of_virtualAbvarCount_eq`: the case of two Weil `q`-polynomials
  with `1 < q`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer (2009), §5.1 and §5.2.
* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
-/

public section

namespace TauCeti

open Polynomial

variable {P Q : ℤ[X]}

/-- The *virtual curve count* `q ^ r + 1 - ∑ αᵢ ^ r` of a monic integer polynomial `P`, where the
`αᵢ` are the complex roots of `P` with multiplicity (`TauCeti.virtualCurveCount_eq`). The name
comes from the Weil polynomial of a curve over a field with `q` elements, where, for `0 < r`, this
is the number of points of the curve over the extension of degree `r`; that is not proved
here. -/
noncomputable def virtualCurveCount (q : ℕ) (hP : P.Monic) (r : ℕ) : ℤ :=
  q ^ r + 1 - weilPowerSum hP r

/-- The *virtual abelian-variety count* `∏ (1 - αᵢ ^ r)` of a monic integer polynomial `P`: the
value at `1` of its `r`-th Weil power. Here the `αᵢ` are the complex roots of `P` with multiplicity
(`TauCeti.virtualAbvarCount_eq`). The name comes from the Weil polynomial of an abelian variety
over a field with `q` elements, where, for `0 < r`, this is the number of points of the abelian
variety over the extension of degree `r`; that is not proved here. -/
noncomputable def virtualAbvarCount (hP : P.Monic) (r : ℕ) : ℤ :=
  (weilPower hP r).eval 1

/-- The defining formula of `virtualCurveCount`. -/
theorem virtualCurveCount_def (q : ℕ) (hP : P.Monic) (r : ℕ) :
    virtualCurveCount q hP r = q ^ r + 1 - weilPowerSum hP r := by
  rw [virtualCurveCount]

/-- The defining formula of `virtualAbvarCount`. -/
theorem virtualAbvarCount_def (hP : P.Monic) (r : ℕ) :
    virtualAbvarCount hP r = (weilPower hP r).eval 1 := by
  rw [virtualAbvarCount]

/-- The zeroth curve count is `2 - natDegree P`. -/
@[simp]
theorem virtualCurveCount_zero (q : ℕ) (hP : P.Monic) :
    virtualCurveCount q hP 0 = 2 - P.natDegree := by
  rw [virtualCurveCount_def, weilPowerSum_zero]
  ring

/-- The curve count `N_r` is `q ^ r + 1` plus the next-to-leading coefficient of the `r`-th Weil
power of `P`. -/
theorem virtualCurveCount_eq_add_nextCoeff (q : ℕ) (hP : P.Monic) (r : ℕ) :
    virtualCurveCount q hP r = q ^ r + 1 + (weilPower hP r).nextCoeff := by
  rw [virtualCurveCount_def, weilPowerSum_eq_neg_nextCoeff, sub_neg_eq_add]

/-- The first curve count is `q + 1 + nextCoeff P`. For `P = X ^ 2 - a X + q` it is
`q + 1 - a`. -/
@[simp]
theorem virtualCurveCount_one (q : ℕ) (hP : P.Monic) :
    virtualCurveCount q hP 1 = q + 1 + P.nextCoeff := by
  rw [virtualCurveCount_def, weilPowerSum_one, pow_one, sub_neg_eq_add]

/-- The zeroth abelian count is `0 ^ natDegree P`: it is `1` for `P = 1` and `0` otherwise. -/
@[simp]
theorem virtualAbvarCount_zero (hP : P.Monic) : virtualAbvarCount hP 0 = 0 ^ P.natDegree := by
  simp [virtualAbvarCount_def, weilPower_zero]

/-- The first abelian count is `P(1)`. -/
@[simp]
theorem virtualAbvarCount_one (hP : P.Monic) : virtualAbvarCount hP 1 = P.eval 1 := by
  rw [virtualAbvarCount_def, weilPower_one]

/-- The curve counts of the `r`-th Weil power of `P`, with base `q ^ r`, are the curve counts of
`P` at the multiples of `r`. -/
@[simp]
theorem virtualCurveCount_weilPower (q : ℕ) (hP : P.Monic) (r s : ℕ) :
    virtualCurveCount (q ^ r) (monic_weilPower hP r) s = virtualCurveCount q hP (r * s) := by
  rw [virtualCurveCount_def, virtualCurveCount_def, weilPowerSum_weilPower, Nat.cast_pow,
    ← pow_mul]

/-- The abelian counts of the `r`-th Weil power of `P` are the abelian counts of `P` at the
multiples of `r`. -/
@[simp]
theorem virtualAbvarCount_weilPower (hP : P.Monic) (r s : ℕ) :
    virtualAbvarCount (monic_weilPower hP r) s = virtualAbvarCount hP (r * s) := by
  rw [virtualAbvarCount_def, virtualAbvarCount_def, weilPower_weilPower]

/-- **The curve count in terms of the roots.** `N_r = q ^ r + 1 - ∑ α ^ r`, the sum running over
the complex roots `α` of `P` with multiplicity. -/
theorem virtualCurveCount_eq (q : ℕ) (hP : P.Monic) (r : ℕ) :
    (virtualCurveCount q hP r : ℂ) = q ^ r + 1 - ((P.aroots ℂ).map (· ^ r)).sum := by
  rw [← weilPowerSum_eq (K := ℂ) hP r, algebraMap_int_eq, eq_intCast, virtualCurveCount_def]
  push_cast
  rfl

/-- **The abelian count in terms of the roots.** `A_r = ∏ (1 - α ^ r)`, the product running over
the complex roots `α` of `P` with multiplicity. -/
theorem virtualAbvarCount_eq (hP : P.Monic) (r : ℕ) :
    (virtualAbvarCount hP r : ℂ) = ((P.aroots ℂ).map fun α ↦ 1 - α ^ r).prod := by
  have h := congrArg (eval 1) (map_weilPower_of_splits (K := ℂ) hP (IsAlgClosed.splits _) r)
  rw [eval_one_map, algebraMap_int_eq, eq_intCast, eval_multiset_prod, Multiset.map_map] at h
  rw [virtualAbvarCount_def, h]
  simp

/-- For the constant polynomial `1`, which has no roots, the curve count is `q ^ r + 1`. -/
@[simp]
theorem virtualCurveCount_monic_one (q r : ℕ) : virtualCurveCount q monic_one r = q ^ r + 1 := by
  have h := virtualCurveCount_eq q (monic_one (R := ℤ)) r
  rw [aroots_one, Multiset.map_zero, Multiset.sum_zero, sub_zero] at h
  exact_mod_cast h

/-- For the constant polynomial `1`, which has no roots, the abelian count is `1`. -/
@[simp]
theorem virtualAbvarCount_monic_one (r : ℕ) : virtualAbvarCount monic_one r = 1 := by
  have h := virtualAbvarCount_eq (monic_one (R := ℤ)) r
  rw [aroots_one, Multiset.map_zero, Multiset.prod_zero] at h
  exact_mod_cast h

/-- The absolute value of the abelian count is the product of the numbers `‖1 - α ^ r‖`, over the
complex roots `α` of `P` with multiplicity. -/
theorem abs_virtualAbvarCount (hP : P.Monic) (r : ℕ) :
    |(virtualAbvarCount hP r : ℝ)| = ((P.aroots ℂ).map fun α ↦ ‖1 - α ^ r‖).prod := by
  rw [← Complex.norm_intCast, virtualAbvarCount_eq, Multiset.norm_prod_map]

/-- **The Weil bound for the curve counts.** If `P` is a Weil `q`-polynomial of degree `n`, then
`|N_r - q ^ r - 1| ≤ n * √q ^ r`, here in the squared form
`(N_r - q ^ r - 1) ^ 2 ≤ n ^ 2 * q ^ r`. For a curve of genus `g`, `n = 2 * g`. -/
theorem IsWeilPolynomial.virtualCurveCount_sub_sq_le {q : ℕ} (hP : IsWeilPolynomial q P)
    (r : ℕ) :
    (virtualCurveCount q hP.monic r - q ^ r - 1) ^ 2 ≤ (P.natDegree : ℤ) ^ 2 * (q : ℤ) ^ r := by
  have hs : virtualCurveCount q hP.monic r - q ^ r - 1 = -weilPowerSum hP.monic r := by
    rw [virtualCurveCount_def]
    ring
  have hsq : (Real.sqrt q ^ r) ^ 2 = (q : ℝ) ^ r := by
    rw [pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg q)]
  have h : ((weilPowerSum hP.monic r : ℤ) : ℝ) ^ 2 ≤
      ((P.natDegree : ℤ) : ℝ) ^ 2 * ((q : ℤ) : ℝ) ^ r := by
    rw [← sq_abs]
    calc |((weilPowerSum hP.monic r : ℤ) : ℝ)| ^ 2 ≤ (P.natDegree * Real.sqrt q ^ r) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hP.abs_weilPowerSum_le r) 2
      _ = ((P.natDegree : ℤ) : ℝ) ^ 2 * ((q : ℤ) : ℝ) ^ r := by
          rw [mul_pow, hsq]
          push_cast
          ring
  rw [hs, neg_sq]
  exact_mod_cast h

/-- **Upper bound for the abelian counts.** If `P` is a Weil `q`-polynomial of degree `n`, then
`|A_r| ≤ (√q ^ r + 1) ^ n`. -/
theorem IsWeilPolynomial.abs_virtualAbvarCount_le {q : ℕ} (hP : IsWeilPolynomial q P) (r : ℕ) :
    |(virtualAbvarCount hP.monic r : ℝ)| ≤ (Real.sqrt q ^ r + 1) ^ P.natDegree := by
  rw [← Complex.norm_intCast, virtualAbvarCount_eq,
    ← IsAlgClosed.card_aroots_eq_natDegree (B := ℂ) (p := P)]
  refine Multiset.norm_prod_map_le_pow_card _ _ fun α hα ↦ ?_
  calc ‖1 - α ^ r‖ ≤ ‖(1 : ℂ)‖ + ‖α ^ r‖ := norm_sub_le _ _
    _ = Real.sqrt q ^ r + 1 := by
        rw [norm_one, norm_pow, hP.norm_eq_of_mem_aroots hα, add_comm]

/-- **Lower bound for the abelian counts.** If `P` is a Weil `q`-polynomial of degree `n`, then
`(√q ^ r - 1) ^ n ≤ |A_r|`. -/
theorem IsWeilPolynomial.le_abs_virtualAbvarCount {q : ℕ} (hP : IsWeilPolynomial q P) (r : ℕ) :
    (Real.sqrt q ^ r - 1) ^ P.natDegree ≤ |(virtualAbvarCount hP.monic r : ℝ)| := by
  refine (le_abs_self _).trans ?_
  rw [abs_pow, abs_virtualAbvarCount, ← IsAlgClosed.card_aroots_eq_natDegree (B := ℂ) (p := P),
    ← Multiset.prod_replicate, ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ abs_nonneg _) fun α hα ↦ ?_
  calc |Real.sqrt q ^ r - 1| = |‖α ^ r‖ - ‖(1 : ℂ)‖| := by
        rw [norm_one, norm_pow, hP.norm_eq_of_mem_aroots hα]
    _ ≤ ‖α ^ r - 1‖ := abs_norm_sub_norm_le _ _
    _ = ‖1 - α ^ r‖ := norm_sub_rev _ _

/-- **The abelian counts are nonnegative.** If `P` is a Weil `q`-polynomial which is
`q`-symmetric of genus `g`, then `0 ≤ A_r` for every `r`. -/
theorem IsWeilPolynomial.virtualAbvarCount_nonneg {q g : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) (r : ℕ) :
    0 ≤ virtualAbvarCount hP.monic r := by
  rw [virtualAbvarCount_def]
  exact (hP.weilPower r).eval_one_nonneg (hs.weilPower hP.monic r)

/-- **The bounds for the abelian counts.** If `P` is a Weil `q`-polynomial which is
`q`-symmetric of genus `g`, then `(√q ^ r - 1) ^ (2 g) ≤ A_r ≤ (√q ^ r + 1) ^ (2 g)` for
every `r`. -/
theorem IsWeilPolynomial.virtualAbvarCount_mem_Icc {q g : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) (r : ℕ) :
    (virtualAbvarCount hP.monic r : ℝ) ∈
      Set.Icc ((Real.sqrt q ^ r - 1) ^ (2 * g)) ((Real.sqrt q ^ r + 1) ^ (2 * g)) := by
  have h0 : (0 : ℝ) ≤ virtualAbvarCount hP.monic r :=
    Int.cast_nonneg (hP.virtualAbvarCount_nonneg hs r)
  rw [← hs.natDegree_eq, Set.mem_Icc]
  have hlo := hP.le_abs_virtualAbvarCount r
  have hhi := hP.abs_virtualAbvarCount_le r
  rw [abs_of_nonneg h0] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Two monic integer polynomials whose complex roots all have modulus greater than `1` are equal
if their virtual abelian-variety counts agree for all `0 < r ≤ 2 ^ P.natDegree + 2 ^ Q.natDegree`.
In particular they are equal if the counts agree for all `0 < r`. -/
theorem _root_.Polynomial.Monic.eq_of_one_lt_norm_of_virtualAbvarCount_eq (hP : P.Monic)
    (hQ : Q.Monic) (hP1 : ∀ z ∈ P.aroots ℂ, 1 < ‖z‖) (hQ1 : ∀ z ∈ Q.aroots ℂ, 1 < ‖z‖)
    (h : ∀ r, 0 < r → r ≤ 2 ^ P.natDegree + 2 ^ Q.natDegree →
      virtualAbvarCount hP r = virtualAbvarCount hQ r) : P = Q := by
  have hroots : P.aroots ℂ = Q.aroots ℂ :=
    Multiset.eq_of_prod_map_one_sub_pow_eq hP1 hQ1 fun r hr hr' ↦ by
      simp only [IsAlgClosed.card_aroots_eq_natDegree] at hr'
      rw [← virtualAbvarCount_eq hP, ← virtualAbvarCount_eq hQ, h r hr hr']
  apply map_injective (algebraMap ℤ ℂ) (algebraMap ℤ ℂ).injective_int
  exact (IsAlgClosed.splits _).eq_of_roots_eq_of_leadingCoeff_eq (IsAlgClosed.splits _)
    (by simpa only [aroots_def] using hroots) (by rw [(hP.map _).leadingCoeff,
      (hQ.map _).leadingCoeff])

/-- **The abelian counts determine a Weil polynomial.** Two Weil `q`-polynomials with `1 < q`
are equal if their virtual abelian-variety counts agree for all
`0 < r ≤ 2 ^ P.natDegree + 2 ^ Q.natDegree`, hence in particular if they agree for all `0 < r`. -/
theorem IsWeilPolynomial.eq_of_virtualAbvarCount_eq {q : ℕ} (hq : 1 < q)
    (hP : IsWeilPolynomial q P) (hQ : IsWeilPolynomial q Q)
    (h : ∀ r, 0 < r → r ≤ 2 ^ P.natDegree + 2 ^ Q.natDegree →
      virtualAbvarCount hP.monic r = virtualAbvarCount hQ.monic r) : P = Q := by
  have hsqrt : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    exact_mod_cast hq
  exact hP.monic.eq_of_one_lt_norm_of_virtualAbvarCount_eq hQ.monic
    (fun z hz ↦ hsqrt.trans_eq (hP.norm_eq_of_mem_aroots hz).symm)
    (fun z hz ↦ hsqrt.trans_eq (hQ.norm_eq_of_mem_aroots hz).symm) h

end TauCeti
