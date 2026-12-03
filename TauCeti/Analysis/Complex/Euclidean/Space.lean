/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real coordinates of complex vectors

`complexToRealEuclidean` identifies a finite complex vector with its real and imaginary
coordinate blocks as a real continuous linear equivalence. It uses the product topology
on complex vectors and the Euclidean topology on the real coordinates, so both directions
are measurable for the Borel structures. `complexToRealPi` is the same splitting with plain
functions `ι ⊕ ι → ℝ` as target, the coordinate spaces in which semialgebraic subsets of
complex coordinate spaces are formed.
-/

public section

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- Split a complex vector into its real and imaginary coordinate blocks, as a real
continuous linear equivalence. -/
noncomputable def complexToRealEuclidean : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im))
      invFun := fun x i ↦ (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I
      left_inv := by intro z; ext i; simp
      right_inv := by intro x; ext j; cases j <;> simp
      map_add' := by intro z w; ext j; cases j <;> simp
      map_smul' := by intro r z; ext j; cases j <;> simp }

@[simp]
theorem complexToRealEuclidean_apply (z : ι → ℂ) (k : ι ⊕ ι) :
    complexToRealEuclidean ι z k =
      Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) k := (rfl)

/-- The real Euclidean pairing of split coordinates is the real part of the complex
Hermitian pairing. -/
@[simp]
theorem inner_complexToRealEuclidean (z w : ι → ℂ) :
    inner ℝ (complexToRealEuclidean ι z) (complexToRealEuclidean ι w) =
      (star z ⬝ᵥ w).re := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
    Complex.mul_re, Finset.sum_add_distrib, mul_comm]

/-- Splitting a complex vector into its real and imaginary coordinates preserves its Euclidean
norm. -/
@[simp]
theorem norm_complexToRealEuclidean (z : ι → ℂ) :
    ‖complexToRealEuclidean ι z‖ = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ι)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = inner ℝ (complexToRealEuclidean ι z) (complexToRealEuclidean ι z) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = (inner ℂ (WithLp.toLp 2 z : EuclideanSpace ℂ ι) (WithLp.toLp 2 z)).re := by
      rw [inner_complexToRealEuclidean, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm]
    _ = _ := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast

/-- Recombine the two real coordinate blocks into a complex vector. -/
theorem complexToRealEuclidean_symm_apply (x : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    (complexToRealEuclidean ι).symm x i =
      (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I := (rfl)

@[simp]
theorem complexToRealEuclidean_symm_apply_re (x : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    ((complexToRealEuclidean ι).symm x i).re = x (Sum.inl i) := by
  simp [complexToRealEuclidean_symm_apply]

@[simp]
theorem complexToRealEuclidean_symm_apply_im (x : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    ((complexToRealEuclidean ι).symm x i).im = x (Sum.inr i) := by
  simp [complexToRealEuclidean_symm_apply]

/-- Split a complex vector into its real and imaginary coordinate blocks, with plain functions
`ι ⊕ ι → ℝ` as target: `Sum.inl i` is the real part and `Sum.inr i` the imaginary part of the
`i`-th coordinate. This is `TauCeti.complexToRealEuclidean` followed by forgetting the Euclidean
structure. -/
noncomputable def complexToRealPi : (ι → ℂ) ≃L[ℝ] (ι ⊕ ι → ℝ) :=
  (complexToRealEuclidean ι).trans (EuclideanSpace.equiv (ι ⊕ ι) ℝ)

@[simp]
theorem complexToRealPi_apply (z : ι → ℂ) (k : ι ⊕ ι) :
    complexToRealPi ι z k = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) k := (rfl)

/-- Forgetting the Euclidean structure of `TauCeti.complexToRealEuclidean` gives
`TauCeti.complexToRealPi`. -/
theorem ofLp_complexToRealEuclidean (z : ι → ℂ) :
    (complexToRealEuclidean ι z).ofLp = complexToRealPi ι z := (rfl)

/-- Recombine two real coordinate blocks into a complex vector. -/
@[simp]
theorem complexToRealPi_symm_apply (a : ι ⊕ ι → ℝ) (i : ι) :
    (complexToRealPi ι).symm a i = (a (Sum.inl i) : ℂ) + (a (Sum.inr i) : ℂ) * Complex.I := (rfl)

/-- The real dot product of split coordinates is the real part of the complex Hermitian
pairing. -/
theorem complexToRealPi_dotProduct_complexToRealPi (z w : ι → ℂ) :
    complexToRealPi ι z ⬝ᵥ complexToRealPi ι w = (star z ⬝ᵥ w).re := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, ofLp_complexToRealEuclidean, dotProduct_comm]
    using inner_complexToRealEuclidean ι z w

end TauCeti
