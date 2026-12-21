/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Jacobi.Moments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Data.Fin.Sum
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Dumitriu–Edelman spectral Jacobian and Lebesgue change of variables

This file computes the Jacobian of `TauCeti.jacobiSpectralMomentMap` via the confluent Vandermonde
determinant (`Matrix.det_confluentVandermonde`) and combines it with
`TauCeti.det_fderiv_jacobiMomentMap` and
`TauCeti.prod_pow_eq_prod_sqrt_jacobiSpectralWeight_mul_vandermonde` to obtain the exact Lebesgue
change-of-variables law for `TauCeti.jacobiSpectralChart`: pushing forward Lebesgue measure on
`TauCeti.jacobiDomain n` weighted by `2 ^ n * (∏ k, q k) / (∏ j, b j)` produces Lebesgue measure
restricted to `TauCeti.jacobiSpectralDomain n`.

## Main results

* `TauCeti.differentiable_jacobiSpectralMomentMap`: global differentiability of the spectral
  moment map.
* `TauCeti.toMatrix'_fderiv_jacobiSpectralMomentMap_apply_lam`,
  `TauCeti.toMatrix'_fderiv_jacobiSpectralMomentMap_apply_weight`: entries of its derivative matrix.
* `TauCeti.abs_det_fderiv_jacobiSpectralMomentMap`:
  `|(fderiv ℝ (jacobiSpectralMomentMap n) y).det| = |∏ k, q k| * ∏ i < j, (lam i - lam j) ^ 4`.
* `TauCeti.setLIntegral_jacobiDomain_eq_setLIntegral_jacobiSpectralDomain`: Lebesgue integral
  change-of-variables identity
  between Jacobi and spectral chart coordinates.
* `TauCeti.map_withDensity_jacobiSpectralChart`: pushforward presentation of restricted Lebesgue
  measure on `TauCeti.jacobiSpectralDomain n`.

This module extracts and adapts the formalization from
[TauCetiProject/TauCeti#43456](https://github.com/TauCetiProject/TauCeti/pull/43456).

## References

* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.5.1.
-/

public section

noncomputable section

open Matrix MeasureTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti

/-! ### Differentiability and Jacobian of the spectral moment map -/

/-- The spectral moment map is globally differentiable. -/
theorem differentiable_jacobiSpectralMomentMap (n : ℕ) :
    Differentiable ℝ (jacobiSpectralMomentMap n) := by
  rw [differentiable_pi]
  intro r
  simp_rw [jacobiSpectralMomentMap_apply]
  refine Differentiable.fun_sum fun k _ => ?_
  have hlam : Differentiable ℝ fun y : Fin (2 * n + 1) → ℝ =>
      ((jacobiSpectralCoordEquiv n).symm y).1 k := by
    simpa using differentiable_apply (⟨k.val, by omega⟩ : Fin (2 * n + 1))
  have hq : Differentiable ℝ fun y : Fin (2 * n + 1) → ℝ =>
      dirichletChart (Fin.last n) ((jacobiSpectralCoordEquiv n).symm y).2 k := by
    by_cases hk : k = Fin.last n
    · subst hk
      simp_rw [dirichletChart_apply_self]
      refine (differentiable_const (1 : ℝ)).sub (Differentiable.fun_sum fun j _ => ?_)
      simpa using differentiable_apply (jacobiSpectralCoordWeightIndex n j)
    · simp_rw [dirichletChart_apply_of_ne (Fin.last n) _ hk]
      simpa using differentiable_apply (jacobiSpectralCoordWeightIndex n ⟨k, hk⟩)
  exact hq.mul (hlam.pow (r.val + 1))

/-- Pulling a coordinate update through `jacobiSpectralCoordEquiv` updates exactly one component. -/
private theorem jacobiSpectralCoordEquiv_symm_update (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ)
    (i : Fin (n + 1) ⊕ {i : Fin (n + 1) // i ≠ Fin.last n}) (t : ℝ) :
    (jacobiSpectralCoordEquiv n).symm
        (Function.update (jacobiSpectralCoordEquiv n (lam, q'))
          (jacobiSpectralCoordIndexEquiv n i) t) =
      match i with
      | .inl k => (Function.update lam k t, q')
      | .inr j => (lam, Function.update q' j t) := by
  let y := jacobiSpectralCoordEquiv n (lam, q')
  let fLam : Fin (n + 1) → Fin (2 * n + 1) :=
    fun k => jacobiSpectralCoordIndexEquiv n (.inl k)
  let fWeight : {i : Fin (n + 1) // i ≠ Fin.last n} → Fin (2 * n + 1) :=
    fun j => jacobiSpectralCoordIndexEquiv n (.inr j)
  have hfLam : Function.Injective fLam := by
    intro k₁ k₂ h
    exact Sum.inl.inj ((jacobiSpectralCoordIndexEquiv n).injective h)
  have hfWeight : Function.Injective fWeight := by
    intro j₁ j₂ h
    exact Sum.inr.inj ((jacobiSpectralCoordIndexEquiv n).injective h)
  -- Reassemble the two coordinate functions after restricting the updated vector.
  have hcomponents (z : Fin (2 * n + 1) → ℝ) (u : Fin (n + 1) → ℝ)
      (v : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ)
      (hu : z ∘ fLam = u) (hv : z ∘ fWeight = v) :
      (jacobiSpectralCoordEquiv n).symm z = (u, v) := by
    apply Prod.ext
    · ext k
      rw [jacobiSpectralCoordEquiv_symm_fst, ← jacobiSpectralCoordIndexEquiv_inl]
      exact congrFun hu k
    · ext j
      rw [jacobiSpectralCoordEquiv_symm_snd, ← jacobiSpectralCoordIndexEquiv_inr]
      exact congrFun hv j
  -- The updated coordinate lies in exactly one of the two disjoint index ranges.
  cases i with
  | inl k =>
      have hLam : Function.update y (fLam k) t ∘ fLam =
          Function.update (y ∘ fLam) k t :=
        Function.update_comp_eq_of_injective y hfLam k t
      have hWeight : Function.update y (fLam k) t ∘ fWeight = y ∘ fWeight :=
        Function.update_comp_eq_of_forall_ne y t (by
          intro j h
          have hsum : Sum.inr j = Sum.inl k := (jacobiSpectralCoordIndexEquiv n).injective h
          cases hsum)
      have hLam' : Function.update y (fLam k) t ∘ fLam = Function.update lam k t := by
        simpa [y, fLam, Function.comp_def, jacobiSpectralCoordEquiv_apply_left] using hLam
      have hWeight' : Function.update y (fLam k) t ∘ fWeight = q' := by
        simpa [y, fWeight, Function.comp_def, jacobiSpectralCoordEquiv_apply_right] using hWeight
      exact hcomponents _ _ _ hLam' hWeight'
  | inr j =>
      have hLam : Function.update y (fWeight j) t ∘ fLam = y ∘ fLam :=
        Function.update_comp_eq_of_forall_ne y t (by
          intro k h
          have hsum : Sum.inl k = Sum.inr j := (jacobiSpectralCoordIndexEquiv n).injective h
          cases hsum)
      have hWeight : Function.update y (fWeight j) t ∘ fWeight =
          Function.update (y ∘ fWeight) j t :=
        Function.update_comp_eq_of_injective y hfWeight j t
      have hLam' : Function.update y (fWeight j) t ∘ fLam = lam := by
        simpa [y, fLam, Function.comp_def, jacobiSpectralCoordEquiv_apply_left] using hLam
      have hWeight' : Function.update y (fWeight j) t ∘ fWeight =
          Function.update q' j t := by
        simpa [y, fWeight, Function.comp_def, jacobiSpectralCoordEquiv_apply_right] using hWeight
      exact hcomponents _ _ _ hLam' hWeight'

/-- Partial derivative of `jacobiSpectralMomentMap n` with respect to an eigenvalue coordinate. -/
private theorem deriv_jacobiSpectralMomentMap_lam (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1)) (hc : c.val < n + 1) :
    deriv (fun t =>
      jacobiSpectralMomentMap n (Function.update (jacobiSpectralCoordEquiv n (lam, q')) c t) r)
        (jacobiSpectralCoordEquiv n (lam, q') c) =
      dirichletChart (Fin.last n) q' ⟨c.val, hc⟩ * ((r.val + 1 : ℕ) : ℝ) *
        lam ⟨c.val, hc⟩ ^ r.val := by
  let y := jacobiSpectralCoordEquiv n (lam, q')
  let k₀ : Fin (n + 1) := ⟨c.val, hc⟩
  have hc_eq : c = ⟨k₀.val, by omega⟩ := Fin.ext rfl
  have hfn : (fun t => jacobiSpectralMomentMap n (Function.update y c t) r) =
      fun t => ∑ k : Fin (n + 1),
        dirichletChart (Fin.last n) q' k * (if k = k₀ then t else lam k) ^ (r.val + 1) := by
    funext t
    rw [jacobiSpectralMomentMap_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hindex : jacobiSpectralCoordIndexEquiv n (.inl k₀) = c := by
      apply Fin.ext
      simp [k₀]
    have hcoords :
        (jacobiSpectralCoordEquiv n).symm (Function.update y c t) =
          (Function.update lam k₀ t, q') := by
      rw [← hindex]
      simpa using jacobiSpectralCoordEquiv_symm_update n lam q' (.inl k₀) t
    have hq_eq : ((jacobiSpectralCoordEquiv n).symm (Function.update y c t)).2 = q' :=
      congrArg Prod.snd hcoords
    have hlam_eq : ((jacobiSpectralCoordEquiv n).symm (Function.update y c t)).1 k =
        if k = k₀ then t else lam k := by
      simpa [Function.update] using congrFun (congrArg Prod.fst hcoords) k
    rw [hq_eq, hlam_eq]
  rw [hfn]
  have hsum : HasDerivAt (fun t => ∑ k : Fin (n + 1),
      dirichletChart (Fin.last n) q' k * (if k = k₀ then t else lam k) ^ (r.val + 1))
      (∑ k : Fin (n + 1), if k = k₀ then
        dirichletChart (Fin.last n) q' k₀ * ((r.val + 1 : ℕ) : ℝ) * lam k₀ ^ r.val else 0)
      (y c) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hkk : k = k₀
    · subst hkk
      have hyc : y c = lam k₀ := by
        rw [hc_eq]; exact jacobiSpectralCoordEquiv_apply_left n lam q' k₀
      have hd := (hasDerivAt_pow (r.val + 1) (y c)).const_mul (dirichletChart (Fin.last n) q' k₀)
      simp only [↓reduceIte]
      convert hd using 1
      rw [hyc]
      simp [mul_assoc]
    · simp only [ite_eq_right hkk]
      exact hasDerivAt_const (y c) _
  simpa using hsum.deriv

/-- Partial derivative of `jacobiSpectralMomentMap n` with respect to a weight coordinate. -/
private theorem deriv_jacobiSpectralMomentMap_weight (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1))
    (hc : ¬c.val < n + 1) :
    deriv (fun t =>
      jacobiSpectralMomentMap n (Function.update (jacobiSpectralCoordEquiv n (lam, q')) c t) r)
        (jacobiSpectralCoordEquiv n (lam, q') c) =
      lam ⟨c.val - (n + 1), by omega⟩ ^ (r.val + 1) - lam (Fin.last n) ^ (r.val + 1) := by
  let y := jacobiSpectralCoordEquiv n (lam, q')
  let j₀ : {i : Fin (n + 1) // i ≠ Fin.last n} :=
    ⟨⟨c.val - (n + 1), by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
  have hfn : (fun t => jacobiSpectralMomentMap n (Function.update y c t) r) =
      fun t => ∑ k : Fin (n + 1),
        dirichletChart (Fin.last n) (Function.update q' j₀ t) k * lam k ^ (r.val + 1) := by
    funext t
    rw [jacobiSpectralMomentMap_apply]
    have hindex : jacobiSpectralCoordIndexEquiv n (.inr j₀) = c := by
      apply Fin.ext
      simp [jacobiSpectralCoordIndexEquiv_inr, jacobiSpectralCoordWeightIndex_val, j₀]
      omega
    have hcoords :
        (jacobiSpectralCoordEquiv n).symm (Function.update y c t) =
          (lam, Function.update q' j₀ t) := by
      rw [← hindex]
      simpa using jacobiSpectralCoordEquiv_symm_update n lam q' (.inr j₀) t
    have hlam_eq : ((jacobiSpectralCoordEquiv n).symm (Function.update y c t)).1 = lam :=
      congrArg Prod.fst hcoords
    have hq_eq : ((jacobiSpectralCoordEquiv n).symm (Function.update y c t)).2 =
        Function.update q' j₀ t := congrArg Prod.snd hcoords
    rw [hlam_eq, hq_eq]
  rw [hfn]
  have hlin : (fun t => ∑ k : Fin (n + 1),
      dirichletChart (Fin.last n) (Function.update q' j₀ t) k * lam k ^ (r.val + 1)) =
      fun t => ((1 - ∑ j ∈ Finset.univ.erase j₀, q' j) * lam (Fin.last n) ^ (r.val + 1) +
        ∑ j ∈ Finset.univ.erase j₀, q' j * lam j.val ^ (r.val + 1)) +
        (lam j₀.val ^ (r.val + 1) - lam (Fin.last n) ^ (r.val + 1)) * t := by
    funext t
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (Fin.last n), dirichletChart_apply_self]
    simp_rw [dirichletChart_apply_coe]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
    have h1 : ∑ j ∈ Finset.univ.erase j₀, Function.update q' j₀ t j =
        ∑ j ∈ Finset.univ.erase j₀, q' j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) t q'
    have h2 : ∑ j ∈ Finset.univ.erase j₀, Function.update q' j₀ t j * lam j.val ^ (r.val + 1) =
        ∑ j ∈ Finset.univ.erase j₀, q' j * lam j.val ^ (r.val + 1) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj) t q']
    rw [h1, h2]
    ring
  rw [hlin]
  have hd := ((hasDerivAt_id' (y c)).const_mul
    (lam j₀.val ^ (r.val + 1) - lam (Fin.last n) ^ (r.val + 1))).const_add
    ((1 - ∑ j ∈ Finset.univ.erase j₀, q' j) * lam (Fin.last n) ^ (r.val + 1) +
      ∑ j ∈ Finset.univ.erase j₀, q' j * lam j.val ^ (r.val + 1))
  rw [hd.deriv, mul_one]

/-- The derivative-matrix entry of `jacobiSpectralMomentMap` in an eigenvalue column. -/
theorem toMatrix'_fderiv_jacobiSpectralMomentMap_apply_lam (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1))
    (hc : c.val < n + 1) :
    LinearMap.toMatrix' (fderiv ℝ (jacobiSpectralMomentMap n)
      (jacobiSpectralCoordEquiv n (lam, q'))) r c =
      dirichletChart (Fin.last n) q' ⟨c.val, hc⟩ * ((r.val + 1 : ℕ) : ℝ) *
        lam ⟨c.val, hc⟩ ^ r.val := by
  rw [toMatrix'_fderiv_apply
    (differentiable_jacobiSpectralMomentMap n (jacobiSpectralCoordEquiv n (lam, q'))) r c]
  exact deriv_jacobiSpectralMomentMap_lam n lam q' r c hc

/-- The derivative-matrix entry of `jacobiSpectralMomentMap` in a weight column. -/
theorem toMatrix'_fderiv_jacobiSpectralMomentMap_apply_weight (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1))
    (hc : ¬c.val < n + 1) :
    LinearMap.toMatrix' (fderiv ℝ (jacobiSpectralMomentMap n)
      (jacobiSpectralCoordEquiv n (lam, q'))) r c =
      lam ⟨c.val - (n + 1), by omega⟩ ^ (r.val + 1) - lam (Fin.last n) ^ (r.val + 1) := by
  rw [toMatrix'_fderiv_apply
    (differentiable_jacobiSpectralMomentMap n (jacobiSpectralCoordEquiv n (lam, q'))) r c]
  exact deriv_jacobiSpectralMomentMap_weight n lam q' r c hc

/-- Splitting `Fin (2 * n + 2)` into jet pairs `(k, 1)` for `c < n + 1` and `(k, 0)` for
`c ≥ n + 1`. -/
private def splitHalfEquiv (n : ℕ) : Fin (2 * n + 2) ≃ (_ : Fin (n + 1)) × Fin 2 :=
  (finCongr (show 2 * n + 2 = 2 * (n + 1) by omega)).trans
    ((finSumFinEquivTwoMul (n + 1)).symm.trans
      ((Equiv.sumComm _ _).trans
        ((sumEquivProdFinTwo _).trans (Equiv.sigmaEquivProd _ _).symm)))

private theorem splitHalfEquiv_apply (n : ℕ) (c : Fin (2 * n + 2)) :
    splitHalfEquiv n c =
      if h : c.val < n + 1 then ⟨⟨c.val, h⟩, (1 : Fin 2)⟩
      else ⟨⟨c.val - (n + 1), by omega⟩, (0 : Fin 2)⟩ := by
  have hcCast : (finCongr (show 2 * n + 2 = 2 * (n + 1) by omega) c) =
      (⟨c.val, by omega⟩ : Fin (2 * (n + 1))) := Fin.ext rfl
  by_cases h : c.val < n + 1
  · rw [dite_eq_left h]
    simp only [splitHalfEquiv, Equiv.trans_apply, hcCast]
    rw [finSumFinEquivTwoMul_symm_apply_of_lt _ (by simpa using h)]
    simp
  · rw [dite_eq_right h]
    simp only [splitHalfEquiv, Equiv.trans_apply, hcCast]
    rw [finSumFinEquivTwoMul_symm_apply_of_le _ (Nat.le_of_not_gt h)]
    simp

/-- Column permutation sending derivative columns `0, …, n` to jets `⟨k, 1⟩` and value columns
`n + 1, …, 2 * n + 1` to jets `⟨k, 0⟩` of `Matrix.confluentVandermonde lam (fun _ => 2)`. -/
private def confluentColEquiv (n : ℕ) :
    Fin (2 * n + 2) ≃ Fin (∑ _ : Fin (n + 1), (2 : ℕ)) :=
  (splitHalfEquiv n).trans finSigmaFinEquiv

/-- Matrix of the spectral-moment derivative after adjoining its constant-moment row. -/
private def spectralJacobianMatrix (n : ℕ) (lam q : Fin (n + 1) → ℝ) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ :=
  Matrix.of fun m c =>
    if h1 : c.val < n + 1 then
      q ⟨c.val, h1⟩ * ((m.val.choose 1 : ℕ) : ℝ) * lam ⟨c.val, h1⟩ ^ (m.val - 1)
    else if h2 : c.val < 2 * n + 1 then
      lam ⟨c.val - (n + 1), by omega⟩ ^ m.val - lam (Fin.last n) ^ m.val
    else
      lam (Fin.last n) ^ m.val

/-- The spectral Jacobian with its constant row and last column removed is the derivative matrix. -/
private theorem spectralJacobianMatrix_submatrix_eq_fderiv (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) :
    (spectralJacobianMatrix n lam (fun k => dirichletChart (Fin.last n) q' k)).submatrix
        Fin.succ (Fin.last (2 * n + 1)).succAbove =
      LinearMap.toMatrix' (fderiv ℝ (jacobiSpectralMomentMap n)
        (jacobiSpectralCoordEquiv n (lam, q')) :
          (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ)) := by
  ext r c
  rw [Matrix.submatrix_apply, Fin.succAbove_last]
  simp only [spectralJacobianMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ,
    Nat.choose_one_right, add_tsub_cancel_right]
  by_cases hc : c.val < n + 1
  · rw [dite_eq_left hc,
      toMatrix'_fderiv_jacobiSpectralMomentMap_apply_lam n lam q' r c hc]
  · rw [dite_eq_right hc, dite_eq_left c.isLt,
      toMatrix'_fderiv_jacobiSpectralMomentMap_apply_weight n lam q' r c hc]

/-- The spectral Jacobian determinant is the determinant of its derivative minor. -/
private theorem abs_det_spectralJacobianMatrix_eq_fderiv (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) :
    |(spectralJacobianMatrix n lam (fun k => dirichletChart (Fin.last n) q' k)).det| =
      |(LinearMap.toMatrix' (fderiv ℝ (jacobiSpectralMomentMap n)
        (jacobiSpectralCoordEquiv n (lam, q')) :
          (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ))).det| := by
  let q : Fin (n + 1) → ℝ := fun k => dirichletChart (Fin.last n) q' k
  let A := spectralJacobianMatrix n lam q
  let M := LinearMap.toMatrix' (fderiv ℝ (jacobiSpectralMomentMap n)
    (jacobiSpectralCoordEquiv n (lam, q')) :
      (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ))
  have hMsub : A.submatrix Fin.succ (Fin.last (2 * n + 1)).succAbove = M := by
    simpa only [A, M, q] using spectralJacobianMatrix_submatrix_eq_fderiv n lam q'
  have hAlast : A 0 (Fin.last (2 * n + 1)) = 1 := by
    dsimp only [A, spectralJacobianMatrix, Matrix.of_apply]
    have h1 : ¬((Fin.last (2 * n + 1)).val < n + 1) := by simp; omega
    have h2 : ¬((Fin.last (2 * n + 1)).val < 2 * n + 1) := by simp
    rw [dite_eq_right h1, dite_eq_right h2]
    simp
  have hAzero : ∀ c : Fin (2 * n + 2), c ≠ Fin.last (2 * n + 1) → A 0 c = 0 := by
    intro c hc
    dsimp only [A, spectralJacobianMatrix, Matrix.of_apply]
    by_cases h1 : c.val < n + 1
    · rw [dite_eq_left h1]
      simp
    · have h2 : c.val < 2 * n + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp c.isLt) fun h => hc (Fin.ext h)
      rw [dite_eq_right h1, dite_eq_left h2]
      simp
  rw [Matrix.det_eq_neg_one_pow_mul_elem_mul_det_submatrix_succAbove A 0
    (Fin.last _) hAzero]
  simp only [Fin.val_zero, zero_add, Fin.val_last, Fin.succAbove_zero, hMsub, hAlast,
    mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rfl

/-- Add the last column to the difference columns of `spectralJacobianMatrix`. -/
private def augmentedSpectralJacobianMatrix (n : ℕ) (lam q : Fin (n + 1) → ℝ) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ :=
  Matrix.of fun m c =>
    if n + 1 ≤ c.val ∧ c.val < n + 1 + n then
      spectralJacobianMatrix n lam q m c +
        spectralJacobianMatrix n lam q m (Fin.last (2 * n + 1))
    else
      spectralJacobianMatrix n lam q m c

/-- Adding the last column to each difference column preserves the determinant. -/
private theorem augmentedSpectralJacobianMatrix_det_eq_spectralJacobianMatrix (n : ℕ)
    (lam q : Fin (n + 1) → ℝ) :
    (augmentedSpectralJacobianMatrix n lam q).det = (spectralJacobianMatrix n lam q).det := by
  let colRange : Finset (Fin (2 * n + 2)) :=
    Finset.univ.filter fun c => n + 1 ≤ c.val ∧ c.val < n + 1 + n
  have hlast : Fin.last (2 * n + 1) ∉ colRange := by
    simp only [colRange, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
    omega
  rw [← det_transpose (augmentedSpectralJacobianMatrix n lam q),
    ← det_transpose (spectralJacobianMatrix n lam q)]
  exact det_eq_of_forall_row_eq_smul_add_const (fun j => if j ∈ colRange then 1 else 0)
    (Fin.last _) (by simp [hlast])
    (by
      intro i j
      simp [colRange, augmentedSpectralJacobianMatrix, spectralJacobianMatrix]
      split_ifs <;> ring)

/-- Column weights in the confluent-Vandermonde factorization of the augmented Jacobian. -/
private def spectralJacobianColumnWeight (n : ℕ) (q : Fin (n + 1) → ℝ) :
    Fin (2 * n + 2) → ℝ :=
  fun c => if h : c.val < n + 1 then q ⟨c.val, h⟩ else 1

/-- Product of augmented Jacobian column weights is the product of the spectral weights. -/
private theorem prod_spectralJacobianColumnWeight (n : ℕ) (q : Fin (n + 1) → ℝ) :
    ∏ c : Fin (2 * n + 2), spectralJacobianColumnWeight n q c = ∏ k : Fin (n + 1), q k := by
  let h : (n + 1) + (n + 1) = 2 * n + 2 := by omega
  rw [← Fin.prod_congr' (spectralJacobianColumnWeight n q) h, Fin.prod_univ_add]
  have hleft (k : Fin (n + 1)) :
      spectralJacobianColumnWeight n q ((Fin.castAdd (n + 1) k).cast h) = q k := by
    simp [spectralJacobianColumnWeight, k.isLt]
  have hright (k : Fin (n + 1)) :
      spectralJacobianColumnWeight n q ((Fin.natAdd (n + 1) k).cast h) = 1 := by
    have hk : ¬(((Fin.natAdd (n + 1) k).cast h).val < n + 1) := by
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    simp only [spectralJacobianColumnWeight, dite_eq_right hk]
  simp only [hleft, hright, Finset.prod_const_one, mul_one]

/-- Factor the augmented spectral Jacobian into a confluent Vandermonde and column weights. -/
private theorem augmentedSpectralJacobianMatrix_eq_confluentVandermonde (n : ℕ)
    (lam q : Fin (n + 1) → ℝ) :
    augmentedSpectralJacobianMatrix n lam q =
      ((Matrix.confluentVandermonde lam (fun _ => 2))ᵀ).submatrix
          (finCongr (by simp; omega)).symm (confluentColEquiv n) *
        Matrix.diagonal (spectralJacobianColumnWeight n q) := by
  let e : Fin (∑ _ : Fin (n + 1), (2 : ℕ)) ≃ Fin (2 * n + 2) :=
    finCongr (by simp; omega)
  ext m c
  rw [Matrix.mul_diagonal, Matrix.submatrix_apply, transpose_apply]
  have hem : (e.symm m).val = m.val := by simp [e]
  by_cases h1 : c.val < n + 1
  · have hnot : ¬(n + 1 ≤ c.val ∧ c.val < n + 1 + n) := by omega
    dsimp only [augmentedSpectralJacobianMatrix, spectralJacobianMatrix,
      spectralJacobianColumnWeight, confluentColEquiv, Equiv.trans_apply, Matrix.of_apply]
    rw [splitHalfEquiv_apply]
    simp only [ite_eq_right hnot, dite_eq_left h1,
      Matrix.confluentVandermonde_finSigmaFinEquiv, Fin.val_one]
    rw [hem]
    ring
  · by_cases h2 : c.val < 2 * n + 1
    · have hmem : n + 1 ≤ c.val ∧ c.val < n + 1 + n := by omega
      have hlast1 : ¬((Fin.last (2 * n + 1)).val < n + 1) := by simp; omega
      have hlast2 : ¬((Fin.last (2 * n + 1)).val < 2 * n + 1) := by simp
      dsimp only [augmentedSpectralJacobianMatrix, spectralJacobianMatrix,
        spectralJacobianColumnWeight, confluentColEquiv, Equiv.trans_apply, Matrix.of_apply]
      rw [splitHalfEquiv_apply]
      simp only [ite_eq_left hmem, dite_eq_right h1, dite_eq_left h2,
        dite_eq_right hlast1, dite_eq_right hlast2,
        Matrix.confluentVandermonde_finSigmaFinEquiv, Fin.val_zero, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_zero, one_mul, mul_one, sub_add_cancel]
      rw [hem]
    · have hnot : ¬(n + 1 ≤ c.val ∧ c.val < n + 1 + n) := by omega
      have hclast : (⟨c.val - (n + 1), by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp; omega
      dsimp only [augmentedSpectralJacobianMatrix, spectralJacobianMatrix,
        spectralJacobianColumnWeight, confluentColEquiv, Equiv.trans_apply, Matrix.of_apply]
      rw [splitHalfEquiv_apply]
      simp only [ite_eq_right hnot, dite_eq_right h1, dite_eq_right h2,
        Matrix.confluentVandermonde_finSigmaFinEquiv, Fin.val_zero, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_zero, one_mul, mul_one, hclast]
      rw [hem]

/-- The confluent Vandermonde determinant at multiplicity two is nonnegative. -/
private theorem abs_det_confluentVandermonde_two (lam : Fin (n + 1) → ℝ) :
    |(Matrix.confluentVandermonde lam (fun _ => 2)).det| =
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (lam i - lam j) ^ 4 := by
  rw [Matrix.det_confluentVandermonde_two, abs_of_nonneg]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by positivity

/-- **Absolute Jacobian determinant of the spectral moment map**: at `(lam, q')`,
`|(fderiv ℝ (jacobiSpectralMomentMap n) y).det| = |∏ k, q k| * ∏ i < j, (lam i - lam j) ^ 4`. -/
theorem abs_det_fderiv_jacobiSpectralMomentMap (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) :
    |(fderiv ℝ (jacobiSpectralMomentMap n) (jacobiSpectralCoordEquiv n (lam, q'))).det| =
      |∏ k : Fin (n + 1), dirichletChart (Fin.last n) q' k| *
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (lam i - lam j) ^ 4 := by
  let q : Fin (n + 1) → ℝ := fun k => dirichletChart (Fin.last n) q' k
  let M := LinearMap.toMatrix' (fderiv ℝ (jacobiSpectralMomentMap n)
    (jacobiSpectralCoordEquiv n (lam, q')) :
    (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ))
  let A := spectralJacobianMatrix n lam q
  have hAdet : |A.det| = |M.det| := by
    simpa [A, M, q] using abs_det_spectralJacobianMatrix_eq_fderiv n lam q'
  -- Add the last column to the difference columns without changing the determinant.
  let B := augmentedSpectralJacobianMatrix n lam q
  have hBdet : B.det = A.det := by
    simpa [A, B] using augmentedSpectralJacobianMatrix_det_eq_spectralJacobianMatrix n lam q
  -- The resulting matrix is a permuted confluent Vandermonde times a diagonal weight matrix.
  have hBfac := augmentedSpectralJacobianMatrix_eq_confluentVandermonde n lam q
  have hprodw := prod_spectralJacobianColumnWeight n q
  have hcv := abs_det_confluentVandermonde_two lam
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  -- The determinant statement is now expressed for the matrix of the derivative.
  change |M.det| = _
  rw [← hAdet, ← hBdet]
  -- Unfold `B` to use its confluent-Vandermonde factorization.
  change |(augmentedSpectralJacobianMatrix n lam q).det| = _
  rw [hBfac, Matrix.det_mul, abs_mul,
    Matrix.abs_det_submatrix_equiv_equiv, Matrix.det_transpose,
    Matrix.det_diagonal, hprodw, hcv, mul_comm]

/-! ### Change-of-variables measure theorem -/

/-- Exact ratio of the Jacobi and spectral moment Jacobians on `jacobiDomain n`. -/
private theorem jacobi_div_spectral_jacobian {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hb : ∀ j, 0 < b j) :
    (2 ^ n * ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1)) /
      ((∏ k : Fin (n + 1), jacobiSpectralWeight a b k) *
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
          (jacobiEigenvalues a b i - jacobiEigenvalues a b j) ^ 4) =
      2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight a b k) / ∏ j : Fin n, b j := by
  have hbne : ∀ j, b j ≠ 0 := fun j => (hb j).ne'
  have hvw := congrArg (· ^ 4)
    (prod_pow_eq_prod_sqrt_jacobiSpectralWeight_mul_vandermonde (a := a) hb)
  simp only [mul_pow, ← Finset.prod_pow, ← pow_mul] at hvw
  have hq4 : ∏ k : Fin (n + 1), Real.sqrt (jacobiSpectralWeight a b k) ^ 4 =
      (∏ k : Fin (n + 1), jacobiSpectralWeight a b k) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hqpos := (jacobiSpectralWeight_pos (a := a) hbne k).le
    calc Real.sqrt (jacobiSpectralWeight a b k) ^ 4
        = (Real.sqrt (jacobiSpectralWeight a b k) ^ 2) ^ 2 := by ring
      _ = jacobiSpectralWeight a b k ^ 2 := by rw [Real.sq_sqrt hqpos]
  rw [hq4] at hvw
  have hb4 : (∏ j : Fin n, b j ^ (4 * (n - j.val) - 1)) * (∏ j : Fin n, b j) =
      ∏ j : Fin n, b j ^ ((n - j.val) * 4) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_succ]
    congr 1; omega
  have hprod_b : (∏ j : Fin n, b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hbne j
  have hprod_q : (∏ k : Fin (n + 1), jacobiSpectralWeight a b k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (jacobiSpectralWeight_pos hbne k).ne'
  have hprod_v : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
      (jacobiEigenvalues a b i - jacobiEigenvalues a b j) ^ 4) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero 4 (sub_ne_zero.mpr (strictAnti_jacobiEigenvalues hbne (Finset.mem_Ioi.mp hj)).ne')
  rw [div_eq_div_iff (mul_ne_zero hprod_q hprod_v) hprod_b]
  calc (2 ^ n * ∏ j : Fin n, b j ^ (4 * (n - j.val) - 1)) * (∏ j : Fin n, b j)
      = 2 ^ n * ((∏ j : Fin n, b j ^ (4 * (n - j.val) - 1)) * ∏ j : Fin n, b j) := by ring
    _ = 2 ^ n * ((∏ k : Fin (n + 1), jacobiSpectralWeight a b k) ^ 2 *
          ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
            (jacobiEigenvalues a b i - jacobiEigenvalues a b j) ^ 4) := by rw [hb4, hvw]
    _ = 2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight a b k) *
          ((∏ k : Fin (n + 1), jacobiSpectralWeight a b k) *
            ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
              (jacobiEigenvalues a b i - jacobiEigenvalues a b j) ^ 4) := by ring

/-- Equal images give equal Jacobian-weighted integrals for injective differentiable maps. -/
private theorem lintegral_eq_of_same_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (f₁ f₂ : E → E) (U₁ U₂ : Set E)
    (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
    (hf₁ : ∀ x, DifferentiableAt ℝ f₁ x) (hf₂ : ∀ x, DifferentiableAt ℝ f₂ x)
    (hinj₁ : InjOn f₁ U₁) (hinj₂ : InjOn f₂ U₂)
    (himage : f₁ '' U₁ = f₂ '' U₂) (g : E → ℝ≥0∞) :
    ∫⁻ x in U₁, ENNReal.ofReal |(fderiv ℝ f₁ x).det| * g (f₁ x) =
      ∫⁻ x in U₂, ENNReal.ofReal |(fderiv ℝ f₂ x).det| * g (f₂ x) := by
  calc
    _ = ∫⁻ z in f₁ '' U₁, g z := by
      symm
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU₁
        (fun x _ => (hf₁ x).hasFDerivAt.hasFDerivWithinAt) hinj₁ g
    _ = ∫⁻ z in f₂ '' U₂, g z := by rw [himage]
    _ = _ := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU₂
      (fun x _ => (hf₂ x).hasFDerivAt.hasFDerivWithinAt) hinj₂ g

/-- Density on the common image of the spectral moment map, obtained from its chart inverse. -/
private noncomputable def jacobiSpectralMomentMapDensity (n : ℕ)
    (h : (Fin (n + 1) → ℝ) ×
      ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) → ℝ≥0∞) :
    (Fin (2 * n + 1) → ℝ) → ℝ≥0∞ := by
  classical
  exact fun z =>
    if hz : z ∈ jacobiSpectralMomentMap n ''
        (jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n) then
      h ((jacobiSpectralCoordEquiv n).symm hz.choose) /
        ENNReal.ofReal |(fderiv ℝ (jacobiSpectralMomentMap n) hz.choose).det|
    else 0

private theorem jacobiSpectralMomentMapDensity_apply (n : ℕ)
    (h : (Fin (n + 1) → ℝ) ×
      ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) → ℝ≥0∞)
    (y : Fin (2 * n + 1) → ℝ)
    (hy : y ∈ jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n) :
    jacobiSpectralMomentMapDensity n h (jacobiSpectralMomentMap n y) =
      h ((jacobiSpectralCoordEquiv n).symm y) /
        ENNReal.ofReal |(fderiv ℝ (jacobiSpectralMomentMap n) y).det| := by
  classical
  have hz : jacobiSpectralMomentMap n y ∈ jacobiSpectralMomentMap n ''
      (jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n) := ⟨y, hy, rfl⟩
  have hy' : hz.choose = y :=
    injOn_jacobiSpectralMomentMap n hz.choose_spec.1 hy hz.choose_spec.2
  simp only [jacobiSpectralMomentMapDensity, dite_eq_left hz, hy']

private theorem jacobiSpectralMomentMap_abs_det_pos (n : ℕ)
    (y : Fin (2 * n + 1) → ℝ)
    (hy : y ∈ jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n) :
    0 < |(fderiv ℝ (jacobiSpectralMomentMap n) y).det| := by
  rcases hy with ⟨s, hs, rfl⟩
  rcases s with ⟨lam, q'⟩
  obtain ⟨hlam, hq'⟩ := mem_jacobiSpectralDomain_iff.mp hs
  rw [abs_det_fderiv_jacobiSpectralMomentMap]
  refine mul_pos (abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun k _ =>
    (dirichletChart_pos hq' k).ne')) (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    pow_pos (sub_pos.mpr (hlam (Finset.mem_Ioi.mp hj))) 4)

/-- The pointwise ratio of the two moment Jacobians is the Jacobi spectral-chart density. -/
private theorem jacobiSpectralChart_jacobian_ratio (n : ℕ)
    (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)) (hp : p ∈ jacobiDomain n) :
    |(fderiv ℝ (jacobiMomentMap n) (jacobiCoordEquiv n p)).det| /
        |(fderiv ℝ (jacobiSpectralMomentMap n)
          (jacobiSpectralCoordEquiv n (jacobiSpectralChart n p))).det| =
      2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
        ∏ j : Fin n, p.2 j := by
  have hpb : ∀ j, 0 < p.2 j := mem_jacobiDomain_iff.mp hp
  have hdetΦ : |(fderiv ℝ (jacobiMomentMap n) (jacobiCoordEquiv n p)).det| =
      2 ^ n * ∏ j : Fin n, p.2 j ^ (4 * (n - j.val) - 1) := by
    rw [det_fderiv_jacobiMomentMap]
    exact abs_of_pos (mul_pos (pow_pos two_pos n)
      (Finset.prod_pos fun j _ => pow_pos (hpb j) _))
  have hdetG : |(fderiv ℝ (jacobiSpectralMomentMap n)
      (jacobiSpectralCoordEquiv n (jacobiSpectralChart n p))).det| =
      (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) *
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
          (jacobiEigenvalues p.1 p.2 i - jacobiEigenvalues p.1 p.2 j) ^ 4 := by
    rw [abs_det_fderiv_jacobiSpectralMomentMap]
    simp_rw [dirichletChart_jacobiSpectralChart_snd hp, jacobiSpectralChart_fst]
    rw [abs_of_pos (Finset.prod_pos fun k _ =>
      jacobiSpectralWeight_pos (fun j => (hpb j).ne') k)]
  rw [hdetΦ, hdetG]
  exact jacobi_div_spectral_jacobian hpb

/-- The ratio density and chart value agree pointwise after both maps are evaluated. -/
private theorem jacobiSpectralChart_lintegrand_eq (n : ℕ)
    (h : (Fin (n + 1) → ℝ) ×
      ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) → ℝ≥0∞)
    (g : (Fin (2 * n + 1) → ℝ) → ℝ≥0∞)
    (hgG : ∀ y ∈ jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n,
      g (jacobiSpectralMomentMap n y) =
        h ((jacobiSpectralCoordEquiv n).symm y) /
          ENNReal.ofReal |(fderiv ℝ (jacobiSpectralMomentMap n) y).det|)
    (hGpos : ∀ y ∈ jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n,
      0 < |(fderiv ℝ (jacobiSpectralMomentMap n) y).det|)
    (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)) (hp : p ∈ jacobiDomain n) :
    ENNReal.ofReal |(fderiv ℝ (jacobiMomentMap n) (jacobiCoordEquiv n p)).det| *
        g (jacobiMomentMap n (jacobiCoordEquiv n p)) =
      ENNReal.ofReal (2 ^ n *
        (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) / ∏ j : Fin n, p.2 j) *
        h (jacobiSpectralChart n p) := by
  let s := jacobiSpectralChart n p
  have hs : s ∈ jacobiSpectralDomain n := by
    rw [← image_jacobiSpectralChart_jacobiDomain n]
    exact ⟨p, hp, rfl⟩
  have hys : jacobiSpectralCoordEquiv n s ∈
      jacobiSpectralCoordEquiv n '' jacobiSpectralDomain n := ⟨s, hs, rfl⟩
  have hΦG : jacobiMomentMap n (jacobiCoordEquiv n p) =
      jacobiSpectralMomentMap n (jacobiSpectralCoordEquiv n s) :=
    (jacobiSpectralMomentMap_jacobiSpectralChart hp).symm
  rw [hΦG, hgG _ hys, MeasurableEquiv.symm_apply_apply]
  rw [div_eq_mul_inv, mul_left_comm, mul_comm (h s), ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (hGpos _ hys),
    jacobiSpectralChart_jacobian_ratio n p hp]

/-- **Lebesgue integral change of variables between Jacobi and spectral chart coordinates**:
for any `ℝ≥0∞`-valued function `h` on spectral chart coordinates, its integral over
`jacobiSpectralDomain n` equals the weighted integral of `h ∘ jacobiSpectralChart n` over
`jacobiDomain n` with Jacobian weight `2 ^ n * (∏ k, q k) / (∏ j, b j)`. -/
theorem setLIntegral_jacobiDomain_eq_setLIntegral_jacobiSpectralDomain (n : ℕ)
    (h : (Fin (n + 1) → ℝ) × ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) → ℝ≥0∞) :
    ∫⁻ p in jacobiDomain n,
        ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j) * h (jacobiSpectralChart n p) ∂(volume.prod volume) =
      ∫⁻ s in jacobiSpectralDomain n, h s ∂(volume.prod volume) := by
  classical
  let eJ := jacobiCoordEquiv n
  let eS := jacobiSpectralCoordEquiv n
  let UJ := eJ '' jacobiDomain n
  let US := eS '' jacobiSpectralDomain n
  have hUJ : MeasurableSet UJ := eJ.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_jacobiDomain n)
  have hUS : MeasurableSet US := eS.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_jacobiSpectralDomain n)
  let g := jacobiSpectralMomentMapDensity n h
  have hgG : ∀ y ∈ US, g (jacobiSpectralMomentMap n y) =
      h (eS.symm y) / ENNReal.ofReal |(fderiv ℝ (jacobiSpectralMomentMap n) y).det| :=
    jacobiSpectralMomentMapDensity_apply n h
  have hGpos : ∀ y ∈ US, 0 < |(fderiv ℝ (jacobiSpectralMomentMap n) y).det| :=
    jacobiSpectralMomentMap_abs_det_pos n
  have hRHS : ∫⁻ y in US,
      ENNReal.ofReal |(fderiv ℝ (jacobiSpectralMomentMap n) y).det| *
        g (jacobiSpectralMomentMap n y) =
      ∫⁻ s in jacobiSpectralDomain n, h s ∂(volume.prod volume) := by
    calc
      _ = ∫⁻ y in US, h (eS.symm y) := by
        refine setLIntegral_congr_fun hUS fun y hy => ?_
        rw [hgG y hy]
        exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hGpos y hy)).ne'
          ENNReal.ofReal_ne_top
      _ = _ := by
        rw [← (measurePreserving_jacobiSpectralCoordEquiv n).setLIntegral_comp_emb
          eS.measurableEmbedding (fun y => h (eS.symm y)) (jacobiSpectralDomain n)]
        simp [eS]
  have hLHS : ∫⁻ y in UJ,
      ENNReal.ofReal |(fderiv ℝ (jacobiMomentMap n) y).det| *
        g (jacobiMomentMap n y) =
      ∫⁻ p in jacobiDomain n,
        ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j) * h (jacobiSpectralChart n p) ∂(volume.prod volume) := by
    calc
      _ = ∫⁻ y in UJ,
          ENNReal.ofReal (2 ^ n *
            (∏ k : Fin (n + 1), jacobiSpectralWeight (eJ.symm y).1 (eJ.symm y).2 k) /
              ∏ j : Fin n, (eJ.symm y).2 j) *
            h (jacobiSpectralChart n (eJ.symm y)) := by
        refine setLIntegral_congr_fun hUJ fun y hy => ?_
        rcases hy with ⟨p, hp, rfl⟩
        simpa [eJ] using jacobiSpectralChart_lintegrand_eq n h g hgG hGpos p hp
      _ = _ := by
        rw [← (measurePreserving_jacobiCoordEquiv n).setLIntegral_comp_emb
          eJ.measurableEmbedding (fun y =>
            ENNReal.ofReal (2 ^ n *
              (∏ k : Fin (n + 1), jacobiSpectralWeight (eJ.symm y).1 (eJ.symm y).2 k) /
                ∏ j : Fin n, (eJ.symm y).2 j) *
              h (jacobiSpectralChart n (eJ.symm y))) (jacobiDomain n)]
        simp [eJ]
  have himage : jacobiMomentMap n '' UJ = jacobiSpectralMomentMap n '' US := by
    simpa [UJ, US, eJ, eS] using image_jacobiMomentMap_eq_image_jacobiSpectralMomentMap n
  have hBetween := lintegral_eq_of_same_image
    (f₁ := jacobiMomentMap n) (f₂ := jacobiSpectralMomentMap n)
    (U₁ := UJ) (U₂ := US) hUJ hUS
    (fun x => differentiable_jacobiMomentMap n x)
    (fun x => differentiable_jacobiSpectralMomentMap n x)
    (injOn_jacobiMomentMap n) (injOn_jacobiSpectralMomentMap n) himage g
  rw [← hLHS, hBetween, hRHS]

/-- **Change of variables for the Jacobi spectral chart**: pushing forward Lebesgue measure on
`jacobiDomain n` weighted by `2 ^ n * (∏ k, q k) / (∏ j, b j)` along `jacobiSpectralChart n`
yields Lebesgue measure restricted to `jacobiSpectralDomain n`. -/
theorem map_withDensity_jacobiSpectralChart (n : ℕ) :
    (((volume.prod volume).restrict (jacobiDomain n)).withDensity
        fun p => ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j)).map (jacobiSpectralChart n) =
      (volume.prod volume).restrict (jacobiSpectralDomain n) := by
  ext s hs
  rw [Measure.map_apply (measurable_jacobiSpectralChart n) hs,
    withDensity_apply _ (measurable_jacobiSpectralChart n hs),
    ← lintegral_indicator (measurable_jacobiSpectralChart n hs),
    Measure.restrict_apply hs]
  let one : (Fin (n + 1) → ℝ) × ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) → ℝ≥0∞ := 1
  have hind : ∫⁻ p in jacobiDomain n,
      (jacobiSpectralChart n ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j)) p ∂(volume.prod volume) =
      ∫⁻ p in jacobiDomain n,
        ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j) * s.indicator one
          (jacobiSpectralChart n p) ∂(volume.prod volume) := by
    refine setLIntegral_congr_fun (measurableSet_jacobiDomain n) fun p _ => ?_
    by_cases hps : jacobiSpectralChart n p ∈ s <;> simp [one, hps]
  rw [hind, setLIntegral_jacobiDomain_eq_setLIntegral_jacobiSpectralDomain n (s.indicator one),
    lintegral_indicator_one hs, Measure.restrict_apply hs]

end TauCeti
