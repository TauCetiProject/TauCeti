/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.LinearAlgebra.Multilinear.MvPolynomial
import TauCeti.LinearAlgebra.QuadraticForm.LinearCombination

/-!
# Multilinear forms evaluated on quadratic maps

Let `φ` be a multilinear form in `d` variables over a commutative semiring, and let `Q₁, …, Q_d` be
quadratic maps with values in its arguments. On linear combinations of finite families of vectors
with common coefficients `xₖ`, the value of `φ` at `(Q₁, …, Q_d)` is a homogeneous polynomial of
degree `2d` in the `xₖ` (`MultilinearMap.exists_isHomogeneous_eval_eq_apply_quadraticMap`).
-/

public section

open MvPolynomial

/-- **A multilinear form evaluated on quadratic maps is a homogeneous polynomial.** If `φ` is a
multilinear form in the variables `ι` and `Q i` are quadratic maps on modules `M i`, then for all
finite families of vectors `v i : κ → M i` there is a homogeneous polynomial of degree `2 * |ι|`
whose value at `x : κ → R` is `φ (fun i ↦ Q i (∑ k, x k • v i k))`. -/
theorem MultilinearMap.exists_isHomogeneous_eval_eq_apply_quadraticMap {R ι κ : Type*}
    [CommSemiring R] [Fintype ι] [Fintype κ] {M N : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (φ : MultilinearMap (.id R) N R) (Q : ∀ i, QuadraticMap R (M i) (N i)) (v : ∀ i, κ → M i) :
    ∃ P : MvPolynomial κ R, P.IsHomogeneous (2 * Fintype.card ι) ∧
      ∀ x : κ → R, P.eval x = φ fun i ↦ Q i (∑ k, x k • v i k) := by
  choose w hw using fun i ↦ (Q i).exists_forall_apply_sum_smul_eq (v i)
  -- The value is a polynomial of degree `|ι|` in the products `xₖ xₗ`.
  obtain ⟨P, hP, hPx⟩ := φ.exists_isHomogeneous_eval_eq_apply_sum_smul w
  refine ⟨aeval (fun p : κ × κ ↦ X p.1 * X p.2) P,
    hP.aeval _ fun p ↦ (isHomogeneous_X R p.1).mul (isHomogeneous_X R p.2), fun x ↦ ?_⟩
  simp_rw [hw, ← hPx fun p ↦ x p.1 * x p.2]
  rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
  simp
