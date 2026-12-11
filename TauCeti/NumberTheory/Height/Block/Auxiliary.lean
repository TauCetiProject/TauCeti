/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Arakelov.SiegelsLemma
public import TauCeti.NumberTheory.Height.Matrix
public import TauCeti.RingTheory.MvPolynomial.Block.Subst
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.NumberTheory.Height.Basic
import TauCeti.RingTheory.MvPolynomial.Abv.LinearSubst
import TauCeti.RingTheory.MvPolynomial.Block.Support.Count
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.BlockSubst

/-!
# Height bounds for auxiliary polynomials with weighted support constraints

Requiring a coefficient to vanish after a block-linear substitution gives a linear equation in
the original coefficients. The row height of this equation is bounded in terms of the entry
height of the substitution matrix. When the weighted support count leaves at least half the
monomials free, Siegel's lemma gives a nonzero multihomogeneous polynomial with controlled
Euclidean coefficient height. The block Hasse chain rule then propagates the vanishing to all
jets of bounded normalized order.

## References

* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace theorem*,
  Ann. of Math. 177 (2013), §13, Lemmas 13.4–13.5 and Proposition 13.6.
-/

public section

open Finset Height Height.AdmissibleAbsValues Module NumberField Real
open scoped NNReal
open MvPolynomial

namespace Matrix

variable {K κ ι : Type*} [Field K] [NumberField K] [Fintype κ] [Fintype ι]

/-- The Euclidean height of the coefficient equation at `t` after a block substitution.
The archimedean bound uses the number of variables in one block, and the nonarchimedean bound
has no dimension factor. -/
theorem height2_coeff_blockSubst_monomial_le [DecidableEq κ] [DecidableEq ι]
    (A : Matrix ι ι K) (r : κ → ℕ) (t : κ × ι →₀ ℕ) :
    TauCeti.height2 (fun u : multiMons ι r ↦ (blockSubst A (monomial u.val (1 : K))).coeff t) ≤
      √(#(multiMons ι r) : ℝ) * (Fintype.card ι * A.absMulHeight) ^ ∑ h, r h := by
  let row (u : multiMons ι r) := (blockSubst A (monomial u.val (1 : K))).coeff t
  let entries (ij : ι × ι) := A ij.1 ij.2
  have hdeg (u : multiMons ι r) : u.val.degree = ∑ h, r h := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun h _ ↦ mem_multiMons.mp u.property h
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (multiMons ι r) :=
      ⟨fun x y ↦ Subtype.ext (Finsupp.ext fun p ↦ isEmptyElim p.2)⟩
    by_cases hd : ∑ h, r h = 0
    · refine (TauCeti.height2_le_sqrt_natCard_mul_absoluteProjectiveTupleHeight row).trans ?_
      simp only [TauCeti.absoluteProjectiveTupleHeight_eq_one_of_subsingleton, hd, pow_zero,
        Nat.card_eq_fintype_card, Fintype.card_coe, mul_one, le_refl]
    · have hzero : row = 0 := funext fun u ↦ (hd (by
        have : IsEmpty (κ × ι) := isEmpty_prod.mpr (Or.inr hι)
        simp [← hdeg u, Finsupp.degree_eq_sum])).elim
      calc
        _ = TauCeti.height2 row := rfl
        _ = 0 := by rw [hzero, TauCeti.height2_zero]
        _ ≤ _ := mul_nonneg (sqrt_nonneg _) (pow_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_absMulHeight)) _)
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlocal (v : AbsoluteValue K ℝ) (i j : ι) :
      v (A i j) ≤ ⨆ ij, v (entries ij) := Finite.le_ciSup_of_le (i, j) le_rfl
  have hnonneg (v : AbsoluteValue K ℝ) : 0 ≤ ⨆ ij, v (entries ij) :=
    Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hrow := Height.mulHeight_le_of_forall_iSup_le entries row
    (C := (Fintype.card ι : ℝ) ^ ∑ h, r h) (one_le_pow₀ hcard) (p := ∑ h, r h)
    (fun v _ ↦ ?_) (fun v hv ↦ ?_)
  · refine (TauCeti.height2_le_sqrt_natCard_mul_absoluteProjectiveTupleHeight row).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, TauCeti.absoluteProjectiveTupleHeight_eq]
    refine mul_le_mul_of_nonneg_left ((rpow_le_rpow (Height.mulHeight_pos row).le hrow
      (by positivity)).trans_eq ?_) (sqrt_nonneg _)
    have hentries := (Height.mulHeight_pos entries).le
    rw [Matrix.absMulHeight_eq_rpow, Matrix.mulHeight_def, NumberField.totalWeight_eq_finrank,
      mul_pow, mul_rpow (by positivity) (pow_nonneg hentries _),
      pow_rpow_inv_natCast (by positivity) finrank_pos.ne',
      ← rpow_natCast_mul hentries, mul_comm (↑(∑ h, r h) : ℝ), rpow_mul_natCast hentries]
  · refine Real.iSup_le (fun u ↦ ?_)
      (mul_nonneg (by positivity) (pow_nonneg (hnonneg v) _))
    simpa only [row, hdeg, map_one, mul_one, mul_pow] using
      abv_coeff_blockSubst_monomial_le (hlocal v) u.val (1 : K) t
  · refine Real.iSup_le (fun u ↦ ?_) (pow_nonneg (hnonneg v) _)
    simpa only [row, hdeg, map_one, mul_one] using
      abv_coeff_blockSubst_monomial_le_of_isNonarchimedean (isNonarchimedean v hv)
        (hlocal v) u.val (1 : K) t

end Matrix

namespace TauCeti

variable {K κ ι ν : Type*} [Field K] [NumberField K] [Fintype κ] [Fintype ι] [Fintype ν]
  [DecidableEq κ] [DecidableEq ι] [Nonempty ι]

/-- A system of coefficient vanishing conditions after block substitutions has a nonzero
solution of multidegree `r` if at most half its coefficient positions are constrained, counted
with multiplicity over the substitutions. Its Euclidean coefficient height is bounded by the
discriminant factor times `(card ι ^ 2 * H) ^ (∑ h, r h)`, where `H` bounds the absolute entry
heights of the substitutions. -/
theorem exists_isMultiHomogeneous_height2_le_forall_coeff_blockSubst_eq_zero
    (A : ν → Matrix ι ι K) {H : ℝ} (hH : 1 ≤ H) (hA : ∀ v, (A v).absMulHeight ≤ H)
    {r : κ → ℕ} (B : ν → Finset (κ × ι →₀ ℕ))
    (hcount : 2 * ∑ v, #(B v) ≤ #(multiMons ι r)) :
    ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      height2 (fun u : multiMons ι r ↦ P.coeff u.val) ≤
        |(discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ *
          ((Fintype.card ι : ℝ) ^ 2 * H) ^ (∑ h, r h) ∧
      ∀ v n, n ∈ B v → (blockSubst (A v) P).coeff n = 0 := by
  classical
  let S := multiMons ι r
  let L (q : Σ v, B v) (u : S) := (blockSubst (A q.1) (monomial u.val (1 : K))).coeff q.2
  have hS : 0 < #S := by
    rw [card_multiMons]
    exact prod_pos fun h _ ↦ Nat.choose_pos (by have := Fintype.card_pos (α := ι); omega)
  have : Nonempty S := (Finset.card_pos.mp hS).coe_sort
  let C := (Fintype.card ι * H) ^ ∑ h, r h
  have hC : 1 ≤ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Fintype.card_pos (α := ι)) hH)
  have hrow (q : Σ v, B v) : height2 (L q) ≤ √(#S : ℝ) * C :=
    ((A q.1).height2_coeff_blockSubst_monomial_le r q.2).trans (by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (A q.1).one_le_absMulHeight)) ?_ _) (sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left (hA q.1) (Nat.cast_nonneg _))
  obtain ⟨x, hx, hker, hheight⟩ := exists_ne_zero_height2_le_of_two_mul_card_le
    (L := L) (one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr (by exact_mod_cast hS)) hC)
    hrow (by simpa only [Fintype.card_sigma, Fintype.card_coe] using hcount)
  let P : MvPolynomial (κ × ι) K := ∑ u : S, monomial u.val (x u)
  have hcoeff (u : S) : P.coeff u.val = x u :=
    coeff_sum_monomial_of_injOn Subtype.val_injective.injOn (mem_univ u)
  refine ⟨P, fun h ↦ hx (funext fun u ↦ by simp [← hcoeff, h]),
    IsMultiHomogeneous.sum univ _ (fun u _ ↦ isMultiHomogeneous_monomial
      (mem_multiMons.mp u.property) _), ?_, ?_⟩
  · simp only [hcoeff, Fintype.card_coe] at hheight ⊢
    refine hheight.trans ?_
    calc
      _ = |(discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ * (#S * C) := by
        calc
          _ = |(discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ *
              (√(#S : ℝ) * √(#S : ℝ) * C) := by ring
          _ = _ := by rw [mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ _ := by
        have hcard : (#S : ℝ) ≤ (Fintype.card ι : ℝ) ^ ∑ h, r h := by
          exact_mod_cast card_multiMons_le_pow (ι := ι) r
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard
          (zero_le_one.trans hC) |>.trans_eq ?_) (rpow_nonneg (abs_nonneg _) _)
        simp only [C, ← mul_pow, sq, mul_assoc]
  · intro v n hn
    let q : Σ v, B v := ⟨v, ⟨n, hn⟩⟩
    have hq := hker q
    have hterm (u : S) : monomial u.val (x u) = x u • monomial u.val (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    simp only [P, hterm, map_sum, coeff_sum, map_smul, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul]
    simpa only [L, q, mul_comm] using hq

/-- A nonzero multihomogeneous auxiliary polynomial of bounded Euclidean coefficient height
whose low-order Hasse derivatives have no high-weight coefficients in any of the specified
coordinate systems. For a derivative of normalized order at most `2 * card κ * ε`, the cutoff
in system `v` is the sum of the block means plus `3 * card κ * γ v * ε`. -/
theorem exists_isMultiHomogeneous_height2_le_forall_coeff_blockSubst_inv_hasseDeriv_eq_zero
    (A : ν → (Matrix ι ι K)ˣ)
    {H : ℝ} (hH : 1 ≤ H) (hHeight : ∀ v, (↑(A v)⁻¹ : Matrix ι ι K).absMulHeight ≤ H)
    {r : κ → ℕ} (hr : ∀ h, 0 < r h) {w : ν → κ → ι → ℝ} {γ : ν → ℝ≥0} {ε : ℝ≥0}
    (hw : ∀ v h i, |w v h i| ≤ γ v)
    (hbudget : 2 * (Fintype.card ν : ℝ) ≤ exp (Fintype.card κ * ε ^ 2 / 2)) :
    ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      height2 (fun u : multiMons ι r ↦ P.coeff u.val) ≤
        |(discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ *
          ((Fintype.card ι : ℝ) ^ 2 * H) ^ (∑ h, r h) ∧
      ∀ (v : ν) (I J : κ × ι →₀ ℕ),
        (∑ h, ((∑ i, I (h, i) : ℕ) : ℝ) / r h) ≤ 2 * Fintype.card κ * ε →
        (∑ h, (∑ i, w v h i) / Fintype.card ι) + 3 * Fintype.card κ * γ v * ε <
          J.weight (fun p ↦ w v p.1 p.2 / r p.1) →
        (blockSubst (↑(A v)⁻¹ : Matrix ι ι K) (hasseDeriv I P)).coeff J = 0 := by
  classical
  let θ (v : ν) := (∑ h, (∑ i, w v h i) / Fintype.card ι) + Fintype.card κ * γ v * ε
  let B (v : ν) := (multiMons ι r).filter fun n ↦
    θ v < n.weight (fun p ↦ w v p.1 p.2 / r p.1)
  have hcount : 2 * ∑ v, #(B v) ≤ #(multiMons ι r) :=
    two_mul_sum_card_filter_multiMons_weight_gt_le hr (fun v ↦ (γ v).coe_nonneg)
      hw ε.coe_nonneg (fun _ ↦ le_rfl) hbudget
  obtain ⟨P, hP, hhom, hPheight, hvanish⟩ :=
    exists_isMultiHomogeneous_height2_le_forall_coeff_blockSubst_eq_zero
      (fun v ↦ (↑(A v)⁻¹ : Matrix ι ι K)) hH hHeight B hcount
  refine ⟨P, hP, hhom, hPheight, fun v I J hI hJ ↦ ?_⟩
  rw [Matrix.coe_units_inv]
  refine coeff_blockSubst_inv_hasseDeriv_eq_zero_of_weight_gt
    (Matrix.isUnits_det_units (A v)) (r := r)
    (fun h i ↦ (abs_le.mp (hw v h i)).1) (θ := θ v) (fun n hn ↦ ?_) ?_
  · by_cases hm : n ∈ multiMons ι r
    · simpa only [Matrix.coe_units_inv] using hvanish v n (mem_filter.2 ⟨hm, hn⟩)
    · exact notMem_support_iff.1 fun hs ↦ hm
        (isMultiHomogeneous_iff_support_subset.1 (hhom.blockSubst (↑(A v) : Matrix ι ι K)⁻¹) hs)
  · have hloss := mul_le_mul_of_nonneg_left hI (γ v).coe_nonneg
    dsimp only [θ]
    linarith

end TauCeti
