/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity

/-!
# Matrix-valued symbols

For the `L^∞` operator norm on real matrices, a matrix-valued map is a symbol of order `ℓ` and
regularity `n` along a filter exactly when each of its entries is
(`TauCeti.isSymbolAlong_matrix_iff`). Passing to Euclidean operators via `Matrix.toEuclideanCLM`
preserves the symbol class (`TauCeti.isSymbolAlong_toEuclideanCLM`,
`TauCeti.isSymbolAlong_toEuclideanCLM_sub_one`). This reduces the decay of
matrix quantities, such as the inverse of the metric coefficients of an asymptotically Euclidean
end, to that of their entries.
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

/-- Turning square matrix coefficients whose entries are symbols along `l` into Euclidean operators
`Matrix.toEuclideanCLM (g x)` preserves the symbol class. -/
theorem isSymbolAlong_toEuclideanCLM [DecidableEq n] {g : E → Matrix n n ℝ}
    (hg : ∀ i j, IsSymbolAlong l r ℓ fun x ↦ g x i j) :
    IsSymbolAlong l r ℓ fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) :=
  (isSymbolAlong_matrix_iff.2 hg).continuousLinearMap_comp
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).toLinearMap.toContinuousLinearMap

/-- Turning square matrix coefficients with `A - 1` a symbol along `l` into Euclidean operators
gives `Matrix.toEuclideanCLM (A x) - 1` in the same symbol class. -/
theorem isSymbolAlong_toEuclideanCLM_sub_one [DecidableEq n] {g : E → Matrix n n ℝ}
    (hg : ∀ i j, IsSymbolAlong l r ℓ fun x ↦ g x i j - (1 : Matrix n n ℝ) i j) :
    IsSymbolAlong l r ℓ fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x) - 1 := by
  refine (isSymbolAlong_toEuclideanCLM hg).congr_of_eventually_nhds
    (.of_forall fun _ ↦ .of_forall fun x ↦ ?_)
  exact (map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)) (g x) 1).trans (by rw [map_one])

open Filter in
/-- If each coefficient differs from a constant by a symbol along `l`, all coefficients
are simultaneously `C^r` eventually along `l`. -/
theorem eventually_forall_contDiffAt_of_isSymbolAlong_sub {ι κ : Type*} [Finite ι] [Finite κ]
    {g : E → ι → κ → ℝ} {c : ι → κ → ℝ}
    (hg : ∀ i j, IsSymbolAlong l r ℓ fun x ↦ g x i j - c i j) :
    ∀ᶠ x in l, ∀ i j, ContDiffAt ℝ r (fun y ↦ g y i j) x :=
  eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hg i j).eventually_contDiffAt_of_sub

end TauCeti
