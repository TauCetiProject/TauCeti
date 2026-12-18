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
`TauCeti.isSymbolAlong_toEuclideanCLM_sub_one`), and orthogonal conjugation of a matrix-valued
symbol near infinity preserves `IsSymbolAtInfinity`
(`LinearIsometryEquiv.isSymbolAtInfinity_sum_mul_apply_single_sub_one`). This reduces the decay of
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

/-- Conjugating a matrix-valued symbol `g - 1 = O_k(‖x‖ ^ ℓ)` at infinity by a linear isometric
equivalence `A` preserves `IsSymbolAtInfinity k ℓ`. -/
theorem _root_.LinearIsometryEquiv.isSymbolAtInfinity_sum_mul_apply_single_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {ℓ : ℝ}
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → ι → ι → ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity k ℓ fun x ↦ g x i j - (1 : Matrix ι ι ℝ) i j)
    (i j : ι) :
    IsSymbolAtInfinity k ℓ fun x ↦
      (∑ p, ∑ q, g (A x) p q * A (EuclideanSpace.single i 1) p *
        A (EuclideanSpace.single j 1) q) - (1 : Matrix ι ι ℝ) i j := by
  have hcol : ∑ p, A (EuclideanSpace.single i 1) p * A (EuclideanSpace.single j 1) p =
      (1 : Matrix ι ι ℝ) i j := by
    have h := (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner
      (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1))
    simpa [A.inner_map_map, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, Matrix.one_apply, eq_comm] using h
  have hsum : IsSymbolAtInfinity k ℓ fun x ↦
      ∑ p, ∑ q, (g (A x) p q - (1 : Matrix ι ι ℝ) p q) *
        A (EuclideanSpace.single i 1) p * A (EuclideanSpace.single j 1) q :=
    IsSymbolAlong.sum fun p _ ↦ IsSymbolAlong.sum fun q _ ↦ by
      have hterm := ((hg p q).comp_linearIsometryEquiv A).continuousLinearMap_comp
        ((A (EuclideanSpace.single i 1) p * A (EuclideanSpace.single j 1) q) •
          ContinuousLinearMap.id ℝ ℝ)
      exact IsSymbolAtInfinity.congr hterm
        (.of_forall fun x ↦ by simp [mul_assoc, mul_comm, mul_left_comm])
  refine IsSymbolAtInfinity.congr hsum (.of_forall fun x ↦ ?_)
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hcol]

open Filter Bornology in
/-- Coefficients whose difference from `δ_ij` is a symbol of regularity `2` at infinity are `C²`
near infinity. -/
theorem eventually_contDiffAt_of_isSymbolAtInfinity {n : ℕ} {ℓ : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity 2 ℓ fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    ∀ᶠ x in cobounded _, ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x := by
  exact eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hg i j).eventually_contDiffAt_of_sub

end TauCeti
