/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Derivatives of varying matrix quadratic forms

When the matrix and vector vary along a curve, each contributes a term to the derivative
of the quadratic form. For a symmetric matrix, the two terms from the varying vector agree.
This is the algebraic product rule used in the pointwise energy identity for symmetric
hyperbolic systems (F. John, *Partial Differential Equations*, 1982, Ch. 5, §3(a)).
-/

public section

open Matrix

namespace Matrix

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  {M : 𝕜 → Matrix ι ι 𝕜} {M' : Matrix ι ι 𝕜}
  {u : 𝕜 → ι → 𝕜} {u' : ι → 𝕜} {t : 𝕜}

/-- The derivative of a matrix quadratic form with varying coefficients and argument. -/
theorem hasDerivAt_dotProduct_mulVec_self
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (M s *ᵥ u s))
      (u' ⬝ᵥ (M t *ᵥ u t) + u t ⬝ᵥ (M' *ᵥ u t) + u t ⬝ᵥ (M t *ᵥ u')) t := by
  have hMu (i : ι) :
      HasDerivAt (fun s ↦ (M s *ᵥ u s) i) ((M' *ᵥ u t + M t *ᵥ u') i) t := by
    simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hM i j).mul (hu j))
  simpa only [dotProduct, Pi.add_apply, Pi.mul_apply, mul_add,
    Finset.sum_add_distrib, add_assoc] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hu i).mul (hMu i))

/-- Symmetry combines the two terms from differentiating the argument of the quadratic form. -/
theorem IsSymm.hasDerivAt_dotProduct_mulVec_self (hS : (M t).IsSymm)
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t)
    (hu : ∀ i, HasDerivAt (fun s ↦ u s i) (u' i) t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (M s *ᵥ u s))
      (u t ⬝ᵥ (M' *ᵥ u t) + 2 * (u t ⬝ᵥ (M t *ᵥ u'))) t := by
  have hswap : u' ⬝ᵥ (M t *ᵥ u t) = u t ⬝ᵥ (M t *ᵥ u') := by
    simpa only [hS.eq] using dotProduct_transpose_mulVec (M t) u' (u t)
  simpa only [hswap, two_mul, add_left_comm, add_assoc] using
    Matrix.hasDerivAt_dotProduct_mulVec_self hM hu

end Matrix
