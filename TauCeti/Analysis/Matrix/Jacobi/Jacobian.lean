/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Jacobi.Moments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Data.Fin.Sum
import TauCeti.LinearAlgebra.Matrix.ConfluentVandermonde

/-!
# The Dumitriu–Edelman spectral Jacobian and Lebesgue change of variables

This file computes the Jacobian of `TauCeti.spectralMomentMap` via the confluent Vandermonde
determinant (`Matrix.det_confluentVandermonde`) and combines it with
`TauCeti.det_fderiv_jacobiMomentMap` and
`TauCeti.prod_pow_eq_prod_sqrt_jacobiSpectralWeight_mul_vandermonde` to obtain the exact Lebesgue
change-of-variables law for `TauCeti.jacobiSpectralChart`: pushing forward Lebesgue measure on
`TauCeti.jacobiDomain n` weighted by `2 ^ n * (∏ k, q k) / (∏ j, b j)` produces Lebesgue measure
restricted to `TauCeti.spectralDomain n`.

## Main results

* `TauCeti.differentiable_spectralMomentMap`: global differentiability of the spectral moment map.
* `TauCeti.toMatrix'_fderiv_spectralMomentMap_apply_lam`,
  `TauCeti.toMatrix'_fderiv_spectralMomentMap_apply_weight`: entries of its derivative matrix.
* `TauCeti.abs_det_fderiv_spectralMomentMap`:
  `|(fderiv ℝ (spectralMomentMap n) y).det| = |∏ k, q k| * ∏ i < j, (lam i - lam j) ^ 4`.
* `TauCeti.setLIntegral_jacobiDomain_eq_setLIntegral_spectralDomain`: Lebesgue integral
  change-of-variables identity
  between Jacobi and spectral chart coordinates.
* `TauCeti.map_withDensity_jacobiSpectralChart`: pushforward presentation of restricted Lebesgue
  measure on `TauCeti.spectralDomain n`.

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
theorem differentiable_spectralMomentMap (n : ℕ) : Differentiable ℝ (spectralMomentMap n) := by
  rw [differentiable_pi]
  intro r
  simp_rw [spectralMomentMap_apply]
  refine Differentiable.fun_sum fun k _ => ?_
  have hlam : Differentiable ℝ fun y : Fin (2 * n + 1) → ℝ =>
      ((spectralCoordEquiv n).symm y).1 k := by
    simpa using differentiable_apply (⟨k.val, by omega⟩ : Fin (2 * n + 1))
  have hq : Differentiable ℝ fun y : Fin (2 * n + 1) → ℝ =>
      dirichletChart (Fin.last n) ((spectralCoordEquiv n).symm y).2 k := by
    by_cases hk : k = Fin.last n
    · subst hk
      simp_rw [dirichletChart_apply_self]
      refine (differentiable_const (1 : ℝ)).sub (Differentiable.fun_sum fun j _ => ?_)
      simpa using differentiable_apply (spectralCoordWeightIndex n j)
    · simp_rw [dirichletChart_apply_of_ne (Fin.last n) _ hk]
      simpa using differentiable_apply (spectralCoordWeightIndex n ⟨k, hk⟩)
  exact hq.mul (hlam.pow (r.val + 1))

/-- Pulling a coordinate update through `spectralCoordEquiv` updates exactly one component. -/
private theorem spectralCoordEquiv_symm_update (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ)
    (i : Fin (n + 1) ⊕ {i : Fin (n + 1) // i ≠ Fin.last n}) (t : ℝ) :
    (spectralCoordEquiv n).symm
        (Function.update (spectralCoordEquiv n (lam, q')) (spectralCoordIndexEquiv n i) t) =
      match i with
      | .inl k => (Function.update lam k t, q')
      | .inr j => (lam, Function.update q' j t) := by
  let y := spectralCoordEquiv n (lam, q')
  let fLam : Fin (n + 1) → Fin (2 * n + 1) :=
    fun k => spectralCoordIndexEquiv n (.inl k)
  let fWeight : {i : Fin (n + 1) // i ≠ Fin.last n} → Fin (2 * n + 1) :=
    fun j => spectralCoordIndexEquiv n (.inr j)
  have hfLam : Function.Injective fLam := by
    intro k₁ k₂ h
    exact Sum.inl.inj ((spectralCoordIndexEquiv n).injective h)
  have hfWeight : Function.Injective fWeight := by
    intro j₁ j₂ h
    exact Sum.inr.inj ((spectralCoordIndexEquiv n).injective h)
  cases i with
  | inl k =>
      have hLam : Function.update y (fLam k) t ∘ fLam =
          Function.update (y ∘ fLam) k t :=
        Function.update_comp_eq_of_injective y hfLam k t
      have hWeight : Function.update y (fLam k) t ∘ fWeight = y ∘ fWeight :=
        Function.update_comp_eq_of_forall_ne y t (by
          intro j h
          have hsum : Sum.inr j = Sum.inl k := (spectralCoordIndexEquiv n).injective h
          cases hsum)
      have hLam' : Function.update y (fLam k) t ∘ fLam = Function.update lam k t := by
        simpa [y, fLam, Function.comp_def, spectralCoordEquiv_apply_left] using hLam
      have hWeight' : Function.update y (fLam k) t ∘ fWeight = q' := by
        simpa [y, fWeight, Function.comp_def, spectralCoordEquiv_apply_right] using hWeight
      apply Prod.ext
      · ext k'
        rw [spectralCoordEquiv_symm_fst, ← spectralCoordIndexEquiv_inl]
        exact congrFun hLam' k'
      · ext j
        rw [spectralCoordEquiv_symm_snd, ← spectralCoordIndexEquiv_inr]
        exact congrFun hWeight' j
  | inr j =>
      have hLam : Function.update y (fWeight j) t ∘ fLam = y ∘ fLam :=
        Function.update_comp_eq_of_forall_ne y t (by
          intro k h
          have hsum : Sum.inl k = Sum.inr j := (spectralCoordIndexEquiv n).injective h
          cases hsum)
      have hWeight : Function.update y (fWeight j) t ∘ fWeight =
          Function.update (y ∘ fWeight) j t :=
        Function.update_comp_eq_of_injective y hfWeight j t
      have hLam' : Function.update y (fWeight j) t ∘ fLam = lam := by
        simpa [y, fLam, Function.comp_def, spectralCoordEquiv_apply_left] using hLam
      have hWeight' : Function.update y (fWeight j) t ∘ fWeight =
          Function.update q' j t := by
        simpa [y, fWeight, Function.comp_def, spectralCoordEquiv_apply_right] using hWeight
      apply Prod.ext
      · ext k
        rw [spectralCoordEquiv_symm_fst, ← spectralCoordIndexEquiv_inl]
        exact congrFun hLam' k
      · ext j'
        rw [spectralCoordEquiv_symm_snd, ← spectralCoordIndexEquiv_inr]
        exact congrFun hWeight' j'

/-- Partial derivative of `spectralMomentMap n` with respect to an eigenvalue coordinate. -/
private theorem deriv_spectralMomentMap_lam (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1)) (hc : c.val < n + 1) :
    deriv (fun t => spectralMomentMap n (Function.update (spectralCoordEquiv n (lam, q')) c t) r)
        (spectralCoordEquiv n (lam, q') c) =
      dirichletChart (Fin.last n) q' ⟨c.val, hc⟩ * ((r.val + 1 : ℕ) : ℝ) *
        lam ⟨c.val, hc⟩ ^ r.val := by
  let y := spectralCoordEquiv n (lam, q')
  let k₀ : Fin (n + 1) := ⟨c.val, hc⟩
  have hc_eq : c = ⟨k₀.val, by omega⟩ := Fin.ext rfl
  have hfn : (fun t => spectralMomentMap n (Function.update y c t) r) =
      fun t => ∑ k : Fin (n + 1),
        dirichletChart (Fin.last n) q' k * (if k = k₀ then t else lam k) ^ (r.val + 1) := by
    funext t
    rw [spectralMomentMap_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hindex : spectralCoordIndexEquiv n (.inl k₀) = c := by
      apply Fin.ext
      simp [k₀]
    have hcoords :
        (spectralCoordEquiv n).symm (Function.update y c t) =
          (Function.update lam k₀ t, q') := by
      rw [← hindex]
      simpa using spectralCoordEquiv_symm_update n lam q' (.inl k₀) t
    have hq_eq : ((spectralCoordEquiv n).symm (Function.update y c t)).2 = q' :=
      congrArg Prod.snd hcoords
    have hlam_eq : ((spectralCoordEquiv n).symm (Function.update y c t)).1 k =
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
        rw [hc_eq]; exact spectralCoordEquiv_apply_left n lam q' k₀
      have hd := (hasDerivAt_pow (r.val + 1) (y c)).const_mul (dirichletChart (Fin.last n) q' k₀)
      simp only [↓reduceIte]
      convert hd using 1
      rw [hyc]
      simp [mul_assoc]
    · simp only [ite_eq_right hkk]
      exact hasDerivAt_const (y c) _
  simpa using hsum.deriv

/-- Partial derivative of `spectralMomentMap n` with respect to a weight coordinate. -/
private theorem deriv_spectralMomentMap_weight (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1))
    (hc : ¬c.val < n + 1) :
    deriv (fun t => spectralMomentMap n (Function.update (spectralCoordEquiv n (lam, q')) c t) r)
        (spectralCoordEquiv n (lam, q') c) =
      lam ⟨c.val - (n + 1), by omega⟩ ^ (r.val + 1) - lam (Fin.last n) ^ (r.val + 1) := by
  let y := spectralCoordEquiv n (lam, q')
  let j₀ : {i : Fin (n + 1) // i ≠ Fin.last n} :=
    ⟨⟨c.val - (n + 1), by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
  have hfn : (fun t => spectralMomentMap n (Function.update y c t) r) =
      fun t => ∑ k : Fin (n + 1),
        dirichletChart (Fin.last n) (Function.update q' j₀ t) k * lam k ^ (r.val + 1) := by
    funext t
    rw [spectralMomentMap_apply]
    have hindex : spectralCoordIndexEquiv n (.inr j₀) = c := by
      apply Fin.ext
      simp [spectralCoordIndexEquiv_inr, spectralCoordWeightIndex, j₀]
      omega
    have hcoords :
        (spectralCoordEquiv n).symm (Function.update y c t) =
          (lam, Function.update q' j₀ t) := by
      rw [← hindex]
      simpa using spectralCoordEquiv_symm_update n lam q' (.inr j₀) t
    have hlam_eq : ((spectralCoordEquiv n).symm (Function.update y c t)).1 = lam :=
      congrArg Prod.fst hcoords
    have hq_eq : ((spectralCoordEquiv n).symm (Function.update y c t)).2 =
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

/-- The derivative-matrix entry of `spectralMomentMap` in an eigenvalue column. -/
theorem toMatrix'_fderiv_spectralMomentMap_apply_lam (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1))
    (hc : c.val < n + 1) :
    LinearMap.toMatrix' (fderiv ℝ (spectralMomentMap n)
      (spectralCoordEquiv n (lam, q'))) r c =
      dirichletChart (Fin.last n) q' ⟨c.val, hc⟩ * ((r.val + 1 : ℕ) : ℝ) *
        lam ⟨c.val, hc⟩ ^ r.val := by
  rw [toMatrix'_fderiv_apply
    (differentiable_spectralMomentMap n (spectralCoordEquiv n (lam, q'))) r c]
  exact deriv_spectralMomentMap_lam n lam q' r c hc

/-- The derivative-matrix entry of `spectralMomentMap` in a weight column. -/
theorem toMatrix'_fderiv_spectralMomentMap_apply_weight (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) (r c : Fin (2 * n + 1))
    (hc : ¬c.val < n + 1) :
    LinearMap.toMatrix' (fderiv ℝ (spectralMomentMap n)
      (spectralCoordEquiv n (lam, q'))) r c =
      lam ⟨c.val - (n + 1), by omega⟩ ^ (r.val + 1) - lam (Fin.last n) ^ (r.val + 1) := by
  rw [toMatrix'_fderiv_apply
    (differentiable_spectralMomentMap n (spectralCoordEquiv n (lam, q'))) r c]
  exact deriv_spectralMomentMap_weight n lam q' r c hc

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

/-- Add the last column to the difference columns of `spectralJacobianMatrix`. -/
private def augmentedSpectralJacobianMatrix (n : ℕ) (lam q : Fin (n + 1) → ℝ) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) ℝ :=
  Matrix.of fun m c =>
    if n + 1 ≤ c.val ∧ c.val < n + 1 + n then
      spectralJacobianMatrix n lam q m c +
        spectralJacobianMatrix n lam q m (Fin.last (2 * n + 1))
    else
      spectralJacobianMatrix n lam q m c

/-- Column weights in the confluent-Vandermonde factorization of the augmented Jacobian. -/
private def spectralJacobianColumnWeight (n : ℕ) (q : Fin (n + 1) → ℝ) :
    Fin (2 * n + 2) → ℝ :=
  fun c => if h : c.val < n + 1 then q ⟨c.val, h⟩ else 1

/-- The first-row cofactor expansion deletes the constant-moment row and last column. -/
private theorem abs_det_eq_abs_det_succ_last_minor {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (hMsub : A.submatrix Fin.succ (Fin.last N).succAbove = M)
    (hzero : ∀ c : Fin (N + 1), c ≠ Fin.last N → A 0 c = 0)
    (hlast : A 0 (Fin.last N) = 1) : |A.det| = |M.det| := by
  rw [Matrix.det_succ_row_zero]
  have hrow0 : ∀ c : Fin (N + 1),
      (-1 : ℝ) ^ c.val * A 0 c * (A.submatrix Fin.succ c.succAbove).det =
        if c = Fin.last N then (-1 : ℝ) ^ N * 1 * M.det else 0 := by
    intro c
    by_cases hc : c = Fin.last N
    · subst c
      rw [ite_eq_left rfl, hMsub, hlast, Fin.val_last]
    · rw [ite_eq_right hc, hzero _ hc, mul_zero, zero_mul]
  simp only [hrow0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Product of augmented Jacobian column weights is the product of the spectral weights. -/
private theorem prod_spectralJacobianColumnWeight (n : ℕ) (q : Fin (n + 1) → ℝ) :
    ∏ c : Fin (2 * n + 2), spectralJacobianColumnWeight n q c = ∏ k : Fin (n + 1), q k := by
  let w := spectralJacobianColumnWeight n q
  let s : Finset (Fin (2 * n + 2)) := Finset.univ.filter (fun c => c.val < n + 1)
  rw [← Finset.prod_subset (Finset.subset_univ s) (fun c _ hc => by
    have h : ¬(c.val < n + 1) := by simpa [s] using hc
    dsimp only [w, spectralJacobianColumnWeight]; rw [dite_eq_right h])]
  refine Finset.prod_bij (fun c hc => (⟨c.val, (Finset.mem_filter.mp hc).2⟩ : Fin (n + 1)))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n + 1)) h))
    (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
      Fin.ext rfl⟩)
    (fun c hc => by
      dsimp only [w, spectralJacobianColumnWeight]
      rw [dite_eq_left (Finset.mem_filter.mp hc).2])

/-- Determinant of the confluent Vandermonde for multiplicity two, in absolute value. -/
private theorem abs_det_confluentVandermonde_two (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    |(Matrix.confluentVandermonde lam (fun _ => 2)).det| =
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (lam i - lam j) ^ 4 := by
  rw [Matrix.det_confluentVandermonde]
  have h4 : ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
      (if i < j then (lam j - lam i) ^ (2 * 2) else (1 : ℝ)) =
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (lam i - lam j) ^ 4 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext j; simp) fun j _ => ?_
    ring
  rw [h4, abs_of_nonneg]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by positivity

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
  have hem : (e.symm m).val = m.val := rfl
  by_cases h1 : c.val < n + 1
  · have hnot : ¬(n + 1 ≤ c.val ∧ c.val < n + 1 + n) := by omega
    dsimp only [augmentedSpectralJacobianMatrix, spectralJacobianMatrix,
      spectralJacobianColumnWeight, confluentColEquiv, Equiv.trans_apply, Matrix.of_apply]
    rw [splitHalfEquiv_apply]
    rw [ite_eq_right hnot, dite_eq_left h1, dite_eq_left h1, dite_eq_left h1,
      Matrix.confluentVandermonde_finSigmaFinEquiv, Fin.val_one, hem]
    ring
  · by_cases h2 : c.val < 2 * n + 1
    · have hmem : n + 1 ≤ c.val ∧ c.val < n + 1 + n := by omega
      have hlast1 : ¬((Fin.last (2 * n + 1)).val < n + 1) := by simp; omega
      have hlast2 : ¬((Fin.last (2 * n + 1)).val < 2 * n + 1) := by simp
      dsimp only [augmentedSpectralJacobianMatrix, spectralJacobianMatrix,
        spectralJacobianColumnWeight, confluentColEquiv, Equiv.trans_apply, Matrix.of_apply]
      rw [splitHalfEquiv_apply]
      rw [ite_eq_left hmem, dite_eq_right h1, dite_eq_left h2, dite_eq_right hlast1,
        dite_eq_right hlast2, dite_eq_right h1, dite_eq_right h1,
        Matrix.confluentVandermonde_finSigmaFinEquiv, Fin.val_zero, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_zero, one_mul, mul_one, hem, sub_add_cancel]
    · have hnot : ¬(n + 1 ≤ c.val ∧ c.val < n + 1 + n) := by omega
      have hclast : (⟨c.val - (n + 1), by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp; omega
      dsimp only [augmentedSpectralJacobianMatrix, spectralJacobianMatrix,
        spectralJacobianColumnWeight, confluentColEquiv, Equiv.trans_apply, Matrix.of_apply]
      rw [splitHalfEquiv_apply]
      rw [ite_eq_right hnot, dite_eq_right h1, dite_eq_right h2, dite_eq_right h1,
        dite_eq_right h1, Matrix.confluentVandermonde_finSigmaFinEquiv, Fin.val_zero,
        Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, mul_one, hem, hclast]

/-- **Absolute Jacobian determinant of the spectral moment map**: at `(lam, q')`,
`|(fderiv ℝ (spectralMomentMap n) y).det| = |∏ k, q k| * ∏ i < j, (lam i - lam j) ^ 4`. -/
theorem abs_det_fderiv_spectralMomentMap (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (q' : {i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) :
    |(fderiv ℝ (spectralMomentMap n) (spectralCoordEquiv n (lam, q'))).det| =
      |∏ k : Fin (n + 1), dirichletChart (Fin.last n) q' k| *
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (lam i - lam j) ^ 4 := by
  let q : Fin (n + 1) → ℝ := fun k => dirichletChart (Fin.last n) q' k
  let M := LinearMap.toMatrix' (fderiv ℝ (spectralMomentMap n) (spectralCoordEquiv n (lam, q')) :
    (Fin (2 * n + 1) → ℝ) →ₗ[ℝ] (Fin (2 * n + 1) → ℝ))
  let A := spectralJacobianMatrix n lam q
  -- The derivative is the minor obtained by deleting the constant-moment row and last column.
  have hMsub : A.submatrix Fin.succ (Fin.last (2 * n + 1)).succAbove = M := by
    ext r c
    rw [Matrix.submatrix_apply, Fin.succAbove_last]
    dsimp only [M]
    have hMrc := toMatrix'_fderiv_apply
      (differentiable_spectralMomentMap n (spectralCoordEquiv n (lam, q'))) r c
    rw [hMrc]
    simp only [A, spectralJacobianMatrix, of_apply, Fin.val_castSucc, Fin.val_succ,
      Nat.choose_one_right, add_tsub_cancel_right, q]
    by_cases hc : c.val < n + 1
    · rw [dite_eq_left hc, deriv_spectralMomentMap_lam n lam q' r c hc]
    · rw [dite_eq_right hc, dite_eq_left c.isLt, deriv_spectralMomentMap_weight n lam q' r c hc]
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
  have hAdet := abs_det_eq_abs_det_succ_last_minor A M hMsub hAzero hAlast
  -- Add the last column to the difference columns without changing the determinant.
  let B := augmentedSpectralJacobianMatrix n lam q
  let colRange : Finset (Fin (2 * n + 2)) :=
    Finset.univ.filter fun c => n + 1 ≤ c.val ∧ c.val < n + 1 + n
  have hlast : Fin.last (2 * n + 1) ∉ colRange := by
    simp only [colRange, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
    omega
  have hBdet : B.det = A.det := by
    rw [← det_transpose B, ← det_transpose A]
    exact det_eq_of_forall_row_eq_smul_add_const (fun j => if j ∈ colRange then 1 else 0)
      (Fin.last _) (by simp [hlast])
      (by
        intro i j
        simp [B, A, colRange, augmentedSpectralJacobianMatrix, spectralJacobianMatrix]
        split_ifs <;> ring)
  -- The resulting matrix is a permuted confluent Vandermonde times a diagonal weight matrix.
  have hBfac := augmentedSpectralJacobianMatrix_eq_confluentVandermonde n lam q
  have hprodw := prod_spectralJacobianColumnWeight n q
  have hcv := abs_det_confluentVandermonde_two n lam
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  -- The determinant statement is now expressed for the matrix of the derivative.
  change |M.det| = _
  rw [← hAdet, ← hBdet]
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

/-- **Lebesgue integral change of variables between Jacobi and spectral chart coordinates**:
for any `ℝ≥0∞`-valued function `h` on spectral chart coordinates, its integral over
`spectralDomain n` equals the weighted integral of `h ∘ jacobiSpectralChart n` over
`jacobiDomain n` with Jacobian weight `2 ^ n * (∏ k, q k) / (∏ j, b j)`. -/
theorem setLIntegral_jacobiDomain_eq_setLIntegral_spectralDomain (n : ℕ)
    (h : (Fin (n + 1) → ℝ) × ({i : Fin (n + 1) // i ≠ Fin.last n} → ℝ) → ℝ≥0∞) :
    ∫⁻ p in jacobiDomain n,
        ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j) * h (jacobiSpectralChart n p) ∂(volume.prod volume) =
      ∫⁻ s in spectralDomain n, h s ∂(volume.prod volume) := by
  classical
  let eJ := jacobiCoordEquiv n
  let eS := spectralCoordEquiv n
  let UJ := eJ '' jacobiDomain n
  let US := eS '' spectralDomain n
  have hUJ : MeasurableSet UJ := eJ.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_jacobiDomain n)
  have hUS : MeasurableSet US := eS.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_spectralDomain n)
  let g : (Fin (2 * n + 1) → ℝ) → ℝ≥0∞ := fun z =>
    if hz : z ∈ spectralMomentMap n '' US then
      let y := hz.choose
      h (eS.symm y) / ENNReal.ofReal |(fderiv ℝ (spectralMomentMap n) y).det|
    else 0
  have hgG : ∀ y ∈ US, g (spectralMomentMap n y) =
      h (eS.symm y) / ENNReal.ofReal |(fderiv ℝ (spectralMomentMap n) y).det| := by
    intro y hy
    have hz : spectralMomentMap n y ∈ spectralMomentMap n '' US := ⟨y, hy, rfl⟩
    have hy' : hz.choose = y := injOn_spectralMomentMap n hz.choose_spec.1 hy hz.choose_spec.2
    simp only [g, dite_eq_left hz, hy']
  have hGpos : ∀ y ∈ US, 0 < |(fderiv ℝ (spectralMomentMap n) y).det| := by
    rintro y ⟨⟨lam, q'⟩, hs, rfl⟩
    obtain ⟨hlam, hq'⟩ := mem_spectralDomain_iff.mp hs
    rw [abs_det_fderiv_spectralMomentMap]
    refine mul_pos (abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun k _ =>
      (dirichletChart_pos hq' k).ne')) (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      pow_pos (sub_pos.mpr (hlam (Finset.mem_Ioi.mp hj))) 4)
  have hRHS : ∫⁻ z in spectralMomentMap n '' US, g z =
      ∫⁻ s in spectralDomain n, h s ∂(volume.prod volume) := by
    -- First change spectral-moment coordinates to the spectral chart coordinates.
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUS
      (fun y _ => (differentiable_spectralMomentMap n y).hasFDerivAt.hasFDerivWithinAt)
      (injOn_spectralMomentMap n) g]
    have hcongr : ∫⁻ y in US,
        ENNReal.ofReal |(fderiv ℝ (spectralMomentMap n) y).det| * g (spectralMomentMap n y) =
        ∫⁻ y in US, h (eS.symm y) := by
      refine setLIntegral_congr_fun hUS fun y hy => ?_
      rw [hgG y hy, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hGpos y hy)).ne'
        ENNReal.ofReal_ne_top]
    rw [hcongr, ← (measurePreserving_spectralCoordEquiv n).setLIntegral_comp_emb
      eS.measurableEmbedding (fun y => h (eS.symm y)) (spectralDomain n)]
    simp [eS]
  have hLHS : ∫⁻ z in jacobiMomentMap n '' UJ, g z =
      ∫⁻ p in jacobiDomain n,
        ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j) * h (jacobiSpectralChart n p) ∂(volume.prod volume) := by
    -- Then change Jacobi-moment coordinates back to the Jacobi chart and compare the two Jacobians.
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUJ
      (fun x _ => (differentiable_jacobiMomentMap n x).hasFDerivAt.hasFDerivWithinAt)
      (injOn_jacobiMomentMap n) g,
      ← (measurePreserving_jacobiCoordEquiv n).setLIntegral_comp_emb eJ.measurableEmbedding
        (fun x => ENNReal.ofReal |(fderiv ℝ (jacobiMomentMap n) x).det| *
          g (jacobiMomentMap n x)) (jacobiDomain n)]
    refine setLIntegral_congr_fun (measurableSet_jacobiDomain n) fun p hp => ?_
    have hpb : ∀ j, 0 < p.2 j := mem_jacobiDomain_iff.mp hp
    let s := jacobiSpectralChart n p
    have hs : s ∈ spectralDomain n := by
      rw [← image_jacobiSpectralChart_jacobiDomain n]; exact ⟨p, hp, rfl⟩
    have hys : eS s ∈ US := ⟨s, hs, rfl⟩
    have hΦG : jacobiMomentMap n (eJ p) = spectralMomentMap n (eS s) :=
      (spectralMomentMap_jacobiSpectralChart hp).symm
    rw [hΦG, hgG (eS s) hys, MeasurableEquiv.symm_apply_apply]
    have hdetΦ : |(fderiv ℝ (jacobiMomentMap n) (eJ p)).det| =
        2 ^ n * ∏ j : Fin n, p.2 j ^ (4 * (n - j.val) - 1) := by
      rw [det_fderiv_jacobiMomentMap]
      exact abs_of_pos (mul_pos (pow_pos two_pos n) (Finset.prod_pos fun j _ => pow_pos (hpb j) _))
    have hdetG : |(fderiv ℝ (spectralMomentMap n) (eS s)).det| =
        (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) *
          ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
            (jacobiEigenvalues p.1 p.2 i - jacobiEigenvalues p.1 p.2 j) ^ 4 := by
      rw [abs_det_fderiv_spectralMomentMap]
      simp_rw [dirichletChart_jacobiSpectralChart_snd hp, jacobiSpectralChart_fst]
      rw [abs_of_pos (Finset.prod_pos fun k _ => jacobiSpectralWeight_pos (fun j => (hpb j).ne') k)]
    rw [div_eq_mul_inv, mul_left_comm, mul_comm (h s), ← div_eq_mul_inv,
      ← ENNReal.ofReal_div_of_pos (hGpos (eS s) hys), hdetΦ, hdetG,
      jacobi_div_spectral_jacobian hpb]
  rw [← hLHS, ← hRHS, image_jacobiMomentMap_eq_image_spectralMomentMap n]

/-- **Change of variables for the Jacobi spectral chart**: pushing forward Lebesgue measure on
`jacobiDomain n` weighted by `2 ^ n * (∏ k, q k) / (∏ j, b j)` along `jacobiSpectralChart n`
yields Lebesgue measure restricted to `spectralDomain n`. -/
theorem map_withDensity_jacobiSpectralChart (n : ℕ) :
    (((volume.prod volume).restrict (jacobiDomain n)).withDensity
        fun p => ENNReal.ofReal (2 ^ n * (∏ k : Fin (n + 1), jacobiSpectralWeight p.1 p.2 k) /
          ∏ j : Fin n, p.2 j)).map (jacobiSpectralChart n) =
      (volume.prod volume).restrict (spectralDomain n) := by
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
  rw [hind, setLIntegral_jacobiDomain_eq_setLIntegral_spectralDomain n (s.indicator one),
    lintegral_indicator_one hs, Measure.restrict_apply hs]

end TauCeti
