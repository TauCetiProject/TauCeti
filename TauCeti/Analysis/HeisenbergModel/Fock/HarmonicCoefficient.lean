/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.ComplexLinearPart
public import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matrix coefficients of the Fock model between harmonic polynomial vectors

Let `ω_ε` be the Weil representation of `U(ε)` on the Fock space `𝓕(ε)`, `v_P` the polynomial
vector of a complex polynomial `P`, and `⟨v_Q, ω_ε(u) v_P⟩` a matrix coefficient between
polynomial vectors. Let `d` be a labelling of the coordinates and `u ∈ U(ε)` block diagonal for
it: `u_{ij} = 0` whenever `d_i ≠ d_j`. Call a polynomial *harmonic* if it is killed by the mixed
second derivatives `∂_i ∂_j` with `d_i = d_j` and `ε_i ≠ ε_j`. The coefficients between harmonic
polynomial vectors are inner products after a linear substitution: with
`C(u) = P₊ u P₊ + P₋ conj(u) P₋` (`TauCeti.Fock.complexLinearPart`),
`⟨v_Q, ω_ε(u) v_P⟩ = det(u₋₋)⁻¹ ⟨v_{Q'}, v_P⟩`, where `Q'` is `Q` after the substitution
`X_b ↦ ∑ t, (C(u)⁻¹)_{tb} X_t`. This file proves the identities between coefficients from which
induction on the degree of `Q` reduces that formula to vacuum-left coefficients `⟨e, ω_ε(u) v_P⟩`,
which are then evaluated by a separate degree induction on `P`.

* *Derivatives on the right.* If `∂_k Q = 0` for the `k` with the label of `i` and the other sign,
  then `⟨v_Q, ω_ε(u) v_{∂_i P}⟩ = ∑ k, conj (C(u)_{ki}) ⟨v_{X_k Q}, ω_ε(u) v_P⟩`.
* *Factors `X_j` on the left.* Inverting these relations, if `∂_i Q = 0` for the `i` with the
  label of `j` and the other sign, then
  `⟨v_{X_j Q}, ω_ε(u) v_P⟩ = ∑ i, conj ((C(u)⁻¹)_{ij}) ⟨v_Q, ω_ε(u) v_{∂_i P}⟩`.
* *The vacuum.* For such `Q`, `v_{X_j Q}` is orthogonal to `ω_ε(u) e` and `ω_ε(u) v_{X_j Q}` is
  orthogonal to `e`; the second fact is the inductive step for the coefficients
  `⟨e, ω_ε(u) v_P⟩`, which are computed at `P = 1` by `TauCeti.Fock.weilRep_vacuum_apply_zero`.

The first identity combines the commutation rules `TauCeti.Fock.innerSL_weilRep_raiseOp` and
`TauCeti.Fock.innerSL_weilRep_lowerOp`: of the terms they produce, those of the sign of `i` are the
terms of the sum, and those of the other sign vanish, by block diagonality of `u` when the labels
differ and by the hypothesis on `Q` when they agree. For the second, `C(u)` is invertible
(`TauCeti.Fock.isUnit_complexLinearPart`) and block diagonal for the pair of a label and a sign,
so its inverse preserves the block of `(d j, ε j)` too
(`Matrix.blockTriangular_inv_of_blockTriangular`), and only the rows of the first identity with the
label and sign of `j` enter. The vacuum statement is the case `P = 1` of the second identity
applied to `u⁻¹` through the adjointness of `ω_ε(u⁻¹)` and `ω_ε(u)`.

## Main results

* `TauCeti.Fock.innerSL_weilRep_pderiv`: a derivative `∂_i` on the right.
* `TauCeti.Fock.innerSL_X_mul_weilRep`: a factor `X_j` on the left.
* `TauCeti.Fock.innerSL_vacuum_weilRep_X_mul_eq_zero`: vanishing against the vacuum.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit 72fead1, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Weil/Fock/OscillatorPair.lean`
(`New.Fock.fockMatrixCoeff_pderiv`, `New.Fock.fockMatrixCoeff_X_mul`, and the inductive step of
`New.Fock.fockMatrixCoeff_one_left`).

## References

* M. Kashiwara, M. Vergne, *On the Segal–Shale–Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–47.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped ComplexConjugate

namespace TauCeti.Fock

open ReproducingModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {κ : Type*} {d : ι → κ}
  (u : unitaryGroup ε)

/-- Let `u ∈ U(ε)` and `Q` satisfy `∂_k Q = 0` for every `k` with `ε k ≠ ε i` and `u_{ki} ≠ 0`.
Then a derivative `∂_i` on the right of a matrix coefficient of `ω_ε(u)` becomes a combination of
factors `X_k` on the left:
`⟨v_Q, ω_ε(u) v_{∂_i P}⟩ = ∑ k, conj (C(u)_{ki}) ⟨v_{X_k Q}, ω_ε(u) v_P⟩`, where
`C(u) = P₊ u P₊ + P₋ conj(u) P₋` is the complex-linear part. -/
theorem innerSL_weilRep_pderiv
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ} {i : ι}
    (hQ : ∀ k, ε k ≠ ε i → ((u : GL ι ℂ) : Matrix ι ι ℂ) k i ≠ 0 → pderiv k Q = 0) :
    innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) =
      ∑ k, conj (complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ) k i) *
        innerSL (polyVector ε (X k * Q)) (weilRep ε u (polyVector ε P)) := by
  have h_other (k : ι) (hk : ε k ≠ ε i) :
      ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0 ∨
        innerSL (polyVector ε (pderiv k Q)) (weilRep ε u (polyVector ε P)) = 0 := by
    by_cases hu : ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0
    · exact .inl hu
    · simp [hQ k hk hu]
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · -- For `ε i = 1`, `∂_i` is the lowering operator `B_i`, and `C(u)_{ki} = u_{ki}` for `ε k = 1`.
    rw [← lowerOp_apply_of_eq_one hi, innerSL_weilRep_lowerOp, hi]
    simp only [Units.val_one, Int.cast_one, one_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Int.units_eq_one_or (ε k) with hk | hk
    · rw [raiseOp_apply_of_eq_one hk, complexLinearPart_apply_of_pos ε _ hk hi]
    · rw [complexLinearPart_apply_of_ne ε _ (by simp [hi, hk]), raiseOp_apply_of_eq_neg_one hk]
      rcases h_other k (by simp [hi, hk]) with h | h <;> simp [h]
  · -- For `ε i = -1`, `∂_i` is minus the raising operator `A_i`, and `C(u)_{ki} = conj (u_{ki})`
    -- for `ε k = -1`.
    have hraise : pderiv i P = -raiseOp ε i P := by
      simpa only [neg_neg] using (congrArg Neg.neg (raiseOp_apply_of_eq_neg_one hi P)).symm
    rw [hraise, map_neg, map_neg, map_neg, innerSL_weilRep_raiseOp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Int.units_eq_one_or (ε k) with hk | hk
    · rw [complexLinearPart_apply_of_ne ε _ (by simp [hi, hk]), lowerOp_apply_of_eq_one hk]
      rcases h_other k (by simp [hi, hk]) with h | h <;> simp [h]
    · simp only [lowerOp_apply_of_eq_neg_one hk, complexLinearPart_apply_of_neg ε _ hk hi,
        Complex.conj_conj, hk, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        mul_neg_one, neg_mul, neg_neg]

/-- Let `u ∈ U(ε)` preserve the label class of `j` (so `u_{ki} = 0` whenever `d k ≠ d j` and
`d i = d j`), and let `∂_i Q = 0` for every `i` with the label of `j` and the sign opposite to that
of `j`. Then a factor `X_j` on the left of a matrix coefficient of `ω_ε(u)` becomes a combination of
derivatives on the right:
`⟨v_{X_j Q}, ω_ε(u) v_P⟩ = ∑ i, conj ((C(u)⁻¹)_{ij}) ⟨v_Q, ω_ε(u) v_{∂_i P}⟩`, where
`C(u) = P₊ u P₊ + P₋ conj(u) P₋` is the complex-linear part. -/
theorem innerSL_X_mul_weilRep
    {j : ι} (hd : ∀ k i, d k ≠ d j → d i = d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0)
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ}
    (hQ : ∀ i, d i = d j → ε i ≠ ε j → pderiv i Q = 0) :
    innerSL (polyVector ε (X j * Q)) (weilRep ε u (polyVector ε P)) =
      ∑ i, conj ((complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ i j) *
        innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) := by
  classical
  set C := complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ)
  let w (k : ι) : ℂ := innerSL (polyVector ε (X k * Q)) (weilRep ε u (polyVector ε P))
  -- `C` is block triangular for `k ↦ decide ((d k, ε k) ≠ (d j, ε j))`, hence so is `C⁻¹`.
  let b (k : ι) : Bool := decide ((d k, ε k) ≠ (d j, ε j))
  have hb : C.BlockTriangular b := fun k l hlk ↦ by
    simp only [b, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_not,
      Prod.ext_iff] at hlk
    by_cases h_label : d k = d j
    · exact complexLinearPart_apply_of_ne ε _ fun h_sign ↦
        hlk.2 (Prod.ext h_label (h_sign.trans hlk.1.2))
    · simp [C, complexLinearPart_apply, hd k l h_label hlk.1.1]
  have h_row (i : ι) (hi : (d i, ε i) = (d j, ε j)) :
      (Cᴴ *ᵥ w) i = innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) := by
    obtain ⟨h_label, h_sign⟩ := Prod.ext_iff.1 hi
    rw [innerSL_weilRep_pderiv u P fun k hk_sign hu ↦
      hQ k (by_contra fun hk_label ↦ hu (hd k i hk_label h_label)) (hk_sign.trans_eq h_sign)]
    simp only [mulVec_apply_eq_sum, conjTranspose_apply, RCLike.star_def, w, C]
  let : Invertible C := (isUnit_complexLinearPart ε u).invertible
  -- The entries of `Cᴴ⁻¹ = (C⁻¹)ᴴ` in row `j` are the `conj ((C⁻¹)_{ij})`.
  have h_inv (v : ι → ℂ) : (Cᴴ⁻¹ *ᵥ v) j = ∑ i, conj (C⁻¹ i j) * v i := by
    simp only [mulVec_apply_eq_sum, ← conjTranspose_nonsing_inv, conjTranspose_apply,
      RCLike.star_def]
  calc w j = (Cᴴ⁻¹ *ᵥ Cᴴ *ᵥ w) j := congrFun (Matrix.inv_mulVec_eq_vec (A := Cᴴ) rfl).symm j
    _ = ∑ i, conj (C⁻¹ i j) * (Cᴴ *ᵥ w) i := h_inv _
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : (d i, ε i) = (d j, ε j)
      · rw [h_row i hi]
      · have hzero : C⁻¹ i j = 0 :=
          blockTriangular_inv_of_blockTriangular hb <| by
            simp only [b, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_not]
            exact ⟨trivial, hi⟩
        rw [hzero, map_zero, zero_mul, zero_mul]

/-- Let `u ∈ U(ε)` preserve the label class of `j` (so `u_{ki} = 0` whenever `d k ≠ d j` and
`d i = d j`), and let `∂_i Q = 0` for every `i` with the label of `j` and the sign opposite to that
of `j`. Then `ω_ε(u) v_{X_j Q}` is orthogonal to the vacuum: `⟨e, ω_ε(u) v_{X_j Q}⟩ = 0`. -/
theorem innerSL_vacuum_weilRep_X_mul_eq_zero
    {j : ι} (hd : ∀ k i, d k ≠ d j → d i = d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0)
    {Q : MvPolynomial ι ℂ} (hQ : ∀ i, d i = d j → ε i ≠ ε j → pderiv i Q = 0) :
    innerSL vacuum (weilRep ε u (polyVector ε (X j * Q))) = 0 := by
  classical
  -- `u` is block triangular for `k ↦ decide (d k ≠ d j)`, hence so is `u⁻¹`.
  let b (k : ι) : Bool := decide (d k ≠ d j)
  have hb : ((u : GL ι ℂ) : Matrix ι ι ℂ).BlockTriangular b := fun k i hki ↦ by
    simp only [b, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_not] at hki
    exact hd k i hki.2 hki.1
  let : Invertible ((u : GL ι ℂ) : Matrix ι ι ℂ) := (u : GL ι ℂ).invertible
  have hd_inv (k i : ι) (hk : d k ≠ d j) (hi : d i = d j) :
      ((u⁻¹ : unitaryGroup ε) : GL ι ℂ) k i = 0 := by
    rw [Subgroup.coe_inv, coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hb (by simp [b, Bool.lt_iff, hk, hi])
  have hvac : innerSL (polyVector ε (X j * Q)) (weilRep ε u⁻¹ vacuum) = 0 := by
    simpa [polyVector_one] using innerSL_X_mul_weilRep u⁻¹ hd_inv 1 hQ
  rw [← innerSL_weilRep_inv, ← conj_innerSL, hvac, map_zero]

end TauCeti.Fock
