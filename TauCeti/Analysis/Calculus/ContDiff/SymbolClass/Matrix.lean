/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Basic
public import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix

/-!
# Matrix-valued symbols

For the `L^∞` operator norm on real matrices, a matrix-valued map is a symbol of order `ℓ` and
regularity `n` along a filter exactly when each of its entries is
(`TauCeti.isSymbolAlong_matrix_iff`). Equivalently, passing to Euclidean operators via
`Matrix.toEuclideanCLM` preserves and reflects the symbol class
(`TauCeti.isSymbolAlong_toEuclideanCLM_iff`, `TauCeti.isSymbolAlong_toEuclideanCLM_sub_one_iff`).
This reduces the decay of matrix quantities, such as the inverse of the metric coefficients of an
asymptotically Euclidean end, to that of their entries. In particular, the Jacobian matrix
`TauCeti.derivMatrix F` of a symbol `F` on `ℝⁿ` of order `ℓ` and regularity `r + 1` is a symbol of
order `ℓ - 1` and regularity `r` (`TauCeti.IsSymbolAlong.derivMatrix`).
-/

public section

open scoped Matrix.Norms.Operator

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : Type*} [Fintype m]
  [Fintype n] {l : Filter E} {r : ℕ∞} {ℓ : ℝ} {A : E → Matrix m n ℝ}

/-- For the `L^∞` operator norm, a matrix-valued map is a symbol of order `ℓ` and regularity `r`
along `l` exactly when each of its entries is. -/
theorem isSymbolAlong_matrix_iff :
    IsSymbolAlong l r ℓ A ↔ ∀ i j, IsSymbolAlong l r ℓ fun x ↦ A x i j := by
  refine ⟨fun hA i j ↦
    (hA.continuousLinearMap_comp (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
      ).congr_of_eventually_nhds (.of_forall fun _ ↦ .of_forall fun x ↦
        (congrFun (LinearMap.coe_toContinuousLinearMap' _) (A x)).trans
          (Matrix.entryLinearMap_apply ..)),
    fun hA ↦ ?_⟩
  classical
  have hsum : A = fun x ↦ ∑ i, ∑ j, A x i j • Matrix.single i j (1 : ℝ) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (A x)]
    simp [Matrix.smul_single]
  rw [hsum]
  exact IsSymbolAlong.sum fun i _ ↦ IsSymbolAlong.sum fun j _ ↦ by
    simpa using (hA i j).smul (isSymbolAlong_const (Matrix.single i j (1 : ℝ)))

/-- Turning square matrix coefficients into Euclidean operators via `Matrix.toEuclideanCLM`
preserves and reflects the symbol class along `l`. -/
theorem isSymbolAlong_toEuclideanCLM_iff [DecidableEq n] {g : E → Matrix n n ℝ} :
    (IsSymbolAlong l r ℓ fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) ↔
      ∀ i j, IsSymbolAlong l r ℓ fun x ↦ g x i j := by
  refine ⟨fun hg ↦ isSymbolAlong_matrix_iff.1 ?_, fun hg ↦
    (isSymbolAlong_matrix_iff.2 hg).continuousLinearMap_comp
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).toLinearMap.toContinuousLinearMap⟩
  refine (hg.continuousLinearMap_comp
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).symm.toLinearMap.toContinuousLinearMap
    ).congr_of_eventually_nhds (.of_forall fun _ ↦ .of_forall fun x ↦ ?_)
  exact (congrFun (LinearMap.coe_toContinuousLinearMap' _) _).trans
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).symm_apply_apply (g x))

/-- For square matrix coefficients `g`, the operator difference `Matrix.toEuclideanCLM (g x) - 1`
is a symbol along `l` exactly when each entry of `g x - 1` is. -/
theorem isSymbolAlong_toEuclideanCLM_sub_one_iff [DecidableEq n] {g : E → Matrix n n ℝ} :
    (IsSymbolAlong l r ℓ fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) - 1) ↔
      ∀ i j, IsSymbolAlong l r ℓ fun x ↦ g x i j - (1 : Matrix n n ℝ) i j := by
  have heq : (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x - 1)) =
      fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) - 1 := funext fun x ↦
    (map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)) (g x) 1).trans (by rw [map_one])
  rw [← heq, isSymbolAlong_toEuclideanCLM_iff]
  simp_rw [Matrix.sub_apply]

/-- The Jacobian matrix of a symbol on `ℝⁿ` of order `ℓ` and regularity `r + 1` is a symbol of
order `ℓ - 1` and regularity `r`. -/
theorem IsSymbolAlong.derivMatrix {d : ℕ} {l : Filter (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : IsSymbolAlong l (r + 1) ℓ F) :
    IsSymbolAlong l r (ℓ - 1) fun x ↦ Matrix.of (TauCeti.derivMatrix F x) := by
  refine isSymbolAlong_matrix_iff.2 fun a b ↦ ?_
  simpa [derivMatrix_apply] using hF.fderiv.continuousLinearMap_comp
    ((EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single b 1)))

end TauCeti
