/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.ComplexLinearPart
public import TauCeti.Analysis.HeisenbergModel.Fock.Fischer
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.MvPolynomial.EulerInduction

/-!
# Matrix coefficients of the Fock model between harmonic polynomial vectors

Let `ω_ε` be the Weil representation of `U(ε)` on the Fock space `𝓕(ε)`, `v_P` the polynomial
vector of a complex polynomial `P`, and `⟨v_Q, ω_ε(u) v_P⟩` a matrix coefficient between
polynomial vectors. In the harmonic matrix-coefficient formula, one takes a labelling `d` of the
coordinates, a matrix `u ∈ U(ε)` block diagonal for `d` (`u_{ij} = 0` whenever `d_i ≠ d_j`), and
*harmonic* polynomials killed by the mixed second derivatives `∂_i ∂_j` with `d_i = d_j` and
`ε_i ≠ ε_j`. With `C(u) = P₊ u P₊ + P₋ conj(u) P₋` (`TauCeti.Fock.complexLinearPart`),
`⟨v_Q, ω_ε(u) v_P⟩ = det(u₋₋)⁻¹ ⟨v_{Q'}, v_P⟩`, where `u₋₋` is the block of `u` on the
coordinates of sign `-1` and `Q'` is `Q` after the substitution `X_b ↦ ∑ t, (C(u)⁻¹)_{tb} X_t`
(`TauCeti.polynomialAction`). This file proves that formula and its consequence that
`⟨v_P, ω_ε(u) v_P⟩ > 0` for positive definite `u` and harmonic `P ≠ 0`.

The proof is an induction on the degree of `Q`
(`MvPolynomial.mem_of_pderiv_pderiv_eq_zero`) driven by three recurrence identities, each stated
under the weaker local hypotheses it actually uses:

* *Derivatives on the right* (`TauCeti.Fock.innerSL_weilRep_pderiv`): no labelling is needed; it
  suffices that `∂_k Q = 0` whenever `ε_k ≠ ε_i` and `u_{ki} ≠ 0`, yielding
  `⟨v_Q, ω_ε(u) v_{∂_i P}⟩ = ∑ k, conj (C(u)_{ki}) ⟨v_{X_k Q}, ω_ε(u) v_P⟩`.
* *Factors `X_j` on the left* (`TauCeti.Fock.innerSL_X_mul_weilRep`): it suffices that
  `u_{ki} = 0` whenever `d_k ≠ d_j`, `d_i = d_j`, and `ε_i = ε_j`, and that `∂_i Q = 0` whenever
  `d_i = d_j` and `ε_i ≠ ε_j`, yielding
  `⟨v_{X_j Q}, ω_ε(u) v_P⟩ = ∑ i, conj ((C(u)⁻¹)_{ij}) ⟨v_Q, ω_ε(u) v_{∂_i P}⟩`.
* *Vanishing against the vacuum* (`TauCeti.Fock.innerSL_vacuum_weilRep_X_mul_eq_zero`): it suffices
  that `u_{ik} = 0` whenever `d_k ≠ d_j`, `d_i = d_j`, and `ε_i = ε_j`, and that `∂_i Q = 0`
  whenever `d_i = d_j` and `ε_i ≠ ε_j`, yielding `⟨e, ω_ε(u) v_{X_j Q}⟩ = 0`.

The base case `Q = 1` is `⟨e, ω_ε(u) v_P⟩ = det(u₋₋)⁻¹ ⟨e, v_P⟩`, by a second induction on `P`
starting from `TauCeti.Fock.weilRep_vacuum_apply_zero`. For positivity, `C(u)` is positive definite
when `u` is, so `C(u)⁻¹ = Bᴴ B`, and the coefficient becomes `det(u₋₋)⁻¹ ⟨v_{B P}, v_{B P}⟩` by the
adjointness of substitutions in the Fischer pairing
(`TauCeti.Fock.innerSL_polyVector_polynomialAction`).

## Main results

* `TauCeti.Fock.innerSL_weilRep_pderiv`: a derivative `∂_i` on the right.
* `TauCeti.Fock.innerSL_X_mul_weilRep`: a factor `X_j` on the left.
* `TauCeti.Fock.innerSL_vacuum_weilRep_X_mul_eq_zero`: vanishing against the vacuum.
* `TauCeti.Fock.innerSL_vacuum_weilRep_polyVector`: the coefficient against the vacuum.
* `TauCeti.Fock.innerSL_polyVector_weilRep_polyVector`: the harmonic matrix-coefficient formula.
* `TauCeti.Fock.innerSL_polyVector_weilRep_polyVector_pos`: positivity at positive definite `u`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit 72fead1, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Weil/Fock/OscillatorPair.lean`
(`New.Fock.fockMatrixCoeff_pderiv`, `New.Fock.fockMatrixCoeff_X_mul`, and the inductive step of
`New.Fock.fockMatrixCoeff_one_left`), and from its descendant
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis
at commit bc0e48a9c6, Apache 2.0), same file (`New.Fock.fockMatrixCoeff_one_left`,
`New.Fock.fockMatrixCoeff_eq_fockInner`, and the coefficient part of
`New.Fock.fockInner_detTwist_pos`). The source's `linSubst A` is
`TauCeti.polynomialAction A` here.

## References

* M. Kashiwara, M. Vergne, *On the Segal–Shale–Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–47.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped ComplexConjugate ComplexOrder MatrixOrder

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

/-- Let `u ∈ U(ε)` satisfy `u_{ki} = 0` whenever `d k ≠ d j`, `d i = d j`, and `ε i = ε j`, and
let `∂_i Q = 0` for every `i` with the label of `j` and the sign opposite to that of `j`. Then a
factor `X_j` on the left of a matrix coefficient of `ω_ε(u)` becomes a combination of derivatives
on the right:
`⟨v_{X_j Q}, ω_ε(u) v_P⟩ = ∑ i, conj ((C(u)⁻¹)_{ij}) ⟨v_Q, ω_ε(u) v_{∂_i P}⟩`, where
`C(u) = P₊ u P₊ + P₋ conj(u) P₋` is the complex-linear part. -/
theorem innerSL_X_mul_weilRep
    {j : ι}
    (hd : ∀ k i, d k ≠ d j → d i = d j → ε i = ε j → ((u : GL ι ℂ) : Matrix ι ι ℂ) k i = 0)
    (P : MvPolynomial ι ℂ) {Q : MvPolynomial ι ℂ}
    (hQ : ∀ i, d i = d j → ε i ≠ ε j → pderiv i Q = 0) :
    innerSL (polyVector ε (X j * Q)) (weilRep ε u (polyVector ε P)) =
      ∑ i, conj ((complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ i j) *
        innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) := by
  set C := complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ)
  let w (k : ι) : ℂ := innerSL (polyVector ε (X k * Q)) (weilRep ε u (polyVector ε P))
  let s : Set ι := {k | d k = d j ∧ ε k = ε j}
  have hC : ∀ k l, k ∉ s → l ∈ s → C k l = 0 := fun k l hk hl ↦ by
    by_cases h_sign : ε k = ε l
    · have h_label : d k ≠ d j := fun h ↦ hk ⟨h, h_sign.trans hl.2⟩
      simp [C, complexLinearPart_apply, hd k l h_label hl.1 hl.2]
    · exact complexLinearPart_apply_of_ne ε _ h_sign
  have h_row (i : ι) (hi : i ∈ s) :
      (Cᴴ *ᵥ w) i = innerSL (polyVector ε Q) (weilRep ε u (polyVector ε (pderiv i P))) := by
    rw [innerSL_weilRep_pderiv u P fun k hk_sign hu ↦
      hQ k (by_contra fun hk_label ↦ hu (hd k i hk_label hi.1 hi.2)) (hk_sign.trans_eq hi.2)]
    simp only [mulVec_apply_eq_sum, conjTranspose_apply, RCLike.star_def, w, C]
  let : Invertible C := (isUnit_complexLinearPart ε u).invertible
  -- The entries of `Cᴴ⁻¹ = (C⁻¹)ᴴ` in row `j` are the `conj ((C⁻¹)_{ij})`.
  have h_inv (v : ι → ℂ) : (Cᴴ⁻¹ *ᵥ v) j = ∑ i, conj (C⁻¹ i j) * v i := by
    simp only [mulVec_apply_eq_sum, ← conjTranspose_nonsing_inv, conjTranspose_apply,
      RCLike.star_def]
  calc w j = (Cᴴ⁻¹ *ᵥ Cᴴ *ᵥ w) j := congrFun (Matrix.inv_mulVec_eq_vec (A := Cᴴ) rfl).symm j
    _ = ∑ i, conj (C⁻¹ i j) * (Cᴴ *ᵥ w) i := h_inv _
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i ∈ s
      · rw [h_row i hi]
      · rw [C.inv_apply_eq_zero_of_notMem_of_mem hC hi ⟨rfl, rfl⟩, map_zero, zero_mul, zero_mul]

/-- Let `u ∈ U(ε)` satisfy `u_{ik} = 0` whenever `d k ≠ d j`, `d i = d j`, and `ε i = ε j`, and
let `∂_i Q = 0` for every `i` with the label of `j` and the sign opposite to that of `j`. Then
`ω_ε(u) v_{X_j Q}` is orthogonal to the vacuum: `⟨e, ω_ε(u) v_{X_j Q}⟩ = 0`. -/
theorem innerSL_vacuum_weilRep_X_mul_eq_zero
    {j : ι}
    (hd : ∀ k i, d k ≠ d j → d i = d j → ε i = ε j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i k = 0)
    {Q : MvPolynomial ι ℂ} (hQ : ∀ i, d i = d j → ε i ≠ ε j → pderiv i Q = 0) :
    innerSL vacuum (weilRep ε u (polyVector ε (X j * Q))) = 0 := by
  have hd_inv (k i : ι) (hk : d k ≠ d j) (hi : d i = d j) (hε : ε i = ε j) :
      ((u⁻¹ : unitaryGroup ε) : GL ι ℂ) k i = 0 := by
    rw [val_inv_unitaryGroup, signMatrix_eq_diagonal]
    simp [diagonal_mul, mul_diagonal, hd k i hk hi hε]
  have hvac : innerSL (polyVector ε (X j * Q)) (weilRep ε u⁻¹ vacuum) = 0 := by
    simpa [polyVector_one] using innerSL_X_mul_weilRep u⁻¹ hd_inv 1 hQ
  simp only [weilRep, weilRep_apply_eq] at hvac ⊢
  rw [← innerSL_weilOp_inv, ← conj_innerSL, hvac, map_zero]

/-- Let `u ∈ U(ε)` satisfy `u_{ij} = 0` whenever `d i ≠ d j`, and let `P` satisfy `∂_i ∂_j P = 0`
whenever `d i = d j` and `ε i ≠ ε j`. Then the coefficient of `ω_ε(u) v_P` against the vacuum is
`⟨e, ω_ε(u) v_P⟩ = det(u₋₋)⁻¹ ⟨e, v_P⟩`, where `u₋₋` is the block of `u` on the coordinates of
sign `-1`. -/
theorem innerSL_vacuum_weilRep_polyVector
    (hd : ∀ i j, d i ≠ d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    innerSL vacuum (weilRep ε u (polyVector ε P)) =
      (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ * innerSL vacuum (polyVector ε P) := by
  set c := (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹
  let S : Submodule ℂ (MvPolynomial ι ℂ) :=
    { carrier := {P | innerSL vacuum (weilRep ε u (polyVector ε P)) =
        c * innerSL vacuum (polyVector ε P)}
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        rw [ha, hb, mul_add]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]
      smul_mem' := fun a P hP ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at hP ⊢
        rw [hP, mul_left_comm] }
  refine mem_of_pderiv_pderiv_eq_zero (r := fun i j ↦ d i = d j ∧ ε i ≠ ε j) S ?_
    (fun j R _ hR ↦ ?_) fun i j h ↦ hP i j h.1 h.2
  · -- For `P = 1` this is the overlap of the vacuum with its image.
    simp [S, c, polyVector_one, innerSL_vacuum, gaussian_apply]
  · -- Both sides vanish on `X_j R`.
    have h_left := innerSL_vacuum_weilRep_X_mul_eq_zero u
      (fun k i hk hi _ ↦ hd i k fun h ↦ hk (h.symm.trans hi))
      fun i h_label h_sign ↦ hR i ⟨h_label, h_sign⟩
    have h_right : innerSL vacuum (polyVector ε (X j * R)) = 0 := by
      rw [← conj_innerSL, ← polyVector_one, innerSL_polyVector_X_mul]
      simp
    change innerSL vacuum (weilRep ε u (polyVector ε (X j * R))) =
      c * innerSL vacuum (polyVector ε (X j * R))
    rw [h_left, h_right, mul_zero]

/-- **Harmonic matrix coefficients.** Let `u ∈ U(ε)` satisfy `u_{ij} = 0` whenever `d i ≠ d j`,
and let `P` and `Q` satisfy `∂_i ∂_j P = ∂_i ∂_j Q = 0` whenever `d i = d j` and `ε i ≠ ε j`. Then
`⟨v_Q, ω_ε(u) v_P⟩ = det(u₋₋)⁻¹ ⟨v_{Q'}, v_P⟩`, where `u₋₋` is the block of `u` on the
coordinates of sign `-1` and `Q'` is `Q` after the substitution `X_b ↦ ∑ t, (C(u)⁻¹)_{tb} X_t`
(`TauCeti.polynomialAction`), with `C(u) = P₊ u P₊ + P₋ conj(u) P₋` the complex-linear part. -/
theorem innerSL_polyVector_weilRep_polyVector
    (hd : ∀ i j, d i ≠ d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    (Q : MvPolynomial ι ℂ) (hQ : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j Q) = 0)
    (P : MvPolynomial ι ℂ) (hP : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    innerSL (polyVector ε Q) (weilRep ε u (polyVector ε P)) =
      (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ *
        innerSL (polyVector ε
          (polynomialAction (complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ))⁻¹ Q))
          (polyVector ε P) := by
  -- Induction on `Q`, for all such `P` at once: both sides obey `innerSL_X_mul_weilRep`, and the
  -- first derivatives of `P` satisfy the hypothesis on `P` again.
  set c := (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹
  set A := (complexLinearPart ε ((u : GL ι ℂ) : Matrix ι ι ℂ))⁻¹
  let S : Submodule ℂ (MvPolynomial ι ℂ) :=
    { carrier := {Q | ∀ P : MvPolynomial ι ℂ,
        (∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) →
        innerSL (polyVector ε Q) (weilRep ε u (polyVector ε P)) =
          c * innerSL (polyVector ε (polynomialAction A Q)) (polyVector ε P)}
      add_mem' := by simp +contextual [mul_add]
      zero_mem' := by simp
      smul_mem' := by simp +contextual [mul_left_comm] }
  refine mem_of_pderiv_pderiv_eq_zero (r := fun i j ↦ d i = d j ∧ ε i ≠ ε j) S
    (fun P hP ↦ ?_) (fun j R h_ind hR P hP ↦ ?_) (fun i j h ↦ hQ i j h.1 h.2) P hP
  · rw [show polynomialAction A (1 : MvPolynomial ι ℂ) = 1 from map_one _, polyVector_one,
      innerSL_vacuum_weilRep_polyVector u hd P hP]
  have h_deriv (i k l : ι) (h_label : d k = d l) (h_sign : ε k ≠ ε l) :
      pderiv k (pderiv l (pderiv i P)) = 0 := by
    rw [pderiv_comm l i, pderiv_comm k i, hP k l h_label h_sign, map_zero]
  have h_subst : polynomialAction A (X j * R) = ∑ i, A i j • (X i * polynomialAction A R) := by
    simp [Finset.sum_mul, smul_eq_C_mul, mul_assoc]
  calc innerSL (polyVector ε (X j * R)) (weilRep ε u (polyVector ε P))
      = ∑ i, conj (A i j) * innerSL (polyVector ε R) (weilRep ε u (polyVector ε (pderiv i P))) :=
        innerSL_X_mul_weilRep u (fun k i hk hi _ ↦ hd k i fun h ↦ hk (h.trans hi)) P
          fun i h_label h_sign ↦ hR i ⟨h_label, h_sign⟩
    _ = ∑ i, conj (A i j) *
          (c * innerSL (polyVector ε (polynomialAction A R)) (polyVector ε (pderiv i P))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [h_ind (pderiv i P) (h_deriv i)]
    _ = c * innerSL (polyVector ε (polynomialAction A (X j * R))) (polyVector ε P) := by
      simp [h_subst, innerSL_polyVector_X_mul, Finset.mul_sum, mul_left_comm]

/-- **Positivity of harmonic matrix coefficients.** Let `u ∈ U(ε)` be positive definite with
`u_{ij} = 0` whenever `d i ≠ d j`, and let `P ≠ 0` satisfy `∂_i ∂_j P = 0` whenever `d i = d j`
and `ε i ≠ ε j`. Then `⟨v_P, ω_ε(u) v_P⟩` is a positive real number. -/
theorem innerSL_polyVector_weilRep_polyVector_pos
    (hu : ((u : GL ι ℂ) : Matrix ι ι ℂ).PosDef)
    (hd : ∀ i j, d i ≠ d j → ((u : GL ι ℂ) : Matrix ι ι ℂ) i j = 0)
    {P : MvPolynomial ι ℂ} (hP_ne : P ≠ 0)
    (hP : ∀ i j, d i = d j → ε i ≠ ε j → pderiv i (pderiv j P) = 0) :
    0 < innerSL (polyVector ε P) (weilRep ε u (polyVector ε P)) := by
  set U := ((u : GL ι ℂ) : Matrix ι ι ℂ)
  -- `C(u) = P₊ u P₊ + P₋ conj(u) P₋` is positive definite, since `conj(u) = uᵀ` for the
  -- hermitian `u`.
  have hC : (complexLinearPart ε U).PosDef := by
    have h_proj (p : ι → Prop) [DecidablePred p] :
        (diagonal fun i ↦ if p i then (1 : ℂ) else 0)ᴴ =
          diagonal fun i ↦ if p i then (1 : ℂ) else 0 := by
      simp [diagonal_conjTranspose, Pi.star_def, apply_ite]
    have h_conj : U.map conj = Uᵀ := by
      ext i j
      rw [map_apply, transpose_apply, ← hu.isHermitian.apply i j, RCLike.star_def,
        Complex.conj_conj]
    have hC : (complexLinearPart ε U).PosSemidef := by
      rw [complexLinearPart_eq, h_conj]
      refine .add ?_ ?_
      · simpa [h_proj] using hu.posSemidef.conjTranspose_mul_mul_same
          (diagonal fun i ↦ if ε i = 1 then (1 : ℂ) else 0)
      · simpa [h_proj] using hu.transpose.posSemidef.conjTranspose_mul_mul_same
          (diagonal fun i ↦ if ε i = -1 then (1 : ℂ) else 0)
    exact hC.posDef_iff_isUnit.2 (isUnit_complexLinearPart ε u)
  -- Write `C(u)⁻¹ = Bᴴ B`; then the coefficient is `det(u₋₋)⁻¹ ⟨v_{B · P}, v_{B · P}⟩`.
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι ι ℂ, (complexLinearPart ε U)⁻¹ = Bᴴ * B := by
    open scoped Matrix.Norms.L2Operator in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hC.inv.posSemidef.nonneg
  have hB_det : B.det ≠ 0 := by
    have h := hC.inv.det_pos.ne'
    rw [hB, det_mul] at h
    exact right_ne_zero_of_mul h
  have hBP : polyVector ε (polynomialAction B P) ≠ 0 := by
    rw [Ne, ← map_zero (polyVector ε), polyVector_injective.eq_iff,
      polynomialAction_eq_linearSubst_transpose,
      ← map_zero (linearSubst Bᵀ), (linearSubst_injective (by rwa [det_transpose])).eq_iff]
    exact hP_ne
  rw [innerSL_polyVector_weilRep_polyVector u hd P hP P hP, hB, polynomialAction_mul_apply,
    ← innerSL_polyVector_polynomialAction, innerSL_self]
  -- `u₋₋` is a principal submatrix of `u`, so it is positive definite.
  have h_neg : (negBlock ε U).PosDef := by
    rw [show negBlock ε U = U.submatrix Subtype.val Subtype.val from
      Matrix.ext fun i j ↦ negBlock_apply U i j]
    exact hu.submatrix Subtype.val_injective
  refine mul_pos (inv_pos.2 h_neg.det_pos) ?_
  have h_ne := mt eq_zero_of_innerSL_self hBP
  rw [innerSL_self] at h_ne
  exact Complex.zero_lt_real.2 ((MeasureTheory.integral_nonneg fun _ ↦ by positivity).lt_of_ne
    (by exact_mod_cast Ne.symm h_ne))

end TauCeti.Fock
