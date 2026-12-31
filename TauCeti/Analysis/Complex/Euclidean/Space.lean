/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-!
# Real coordinates of complex vectors

`TauCeti.complexToRealPi` identifies a complex coordinate vector `z : ι → ℂ` with its real and
imaginary coordinate blocks `ι ⊕ ι → ℝ` (`Sum.inl i` for the real part and `Sum.inr i` for the
imaginary part of `z i`) as a real continuous linear equivalence for the product topologies, with
no finiteness assumption on `ι`.

`TauCeti.complexToRealEuclidean` is the same splitting with target `EuclideanSpace ℝ (ι ⊕ ι)`,
obtained by composing `TauCeti.complexToRealPi` with `(EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm`.
For a finite index type `ι`, it relates the real Euclidean inner product and norm to the complex
Hermitian pairing and Euclidean norm (`TauCeti.inner_complexToRealEuclidean`,
`TauCeti.norm_complexToRealEuclidean`). In the maximum norms, splitting a complex vector loses at
most a factor `√2`: `‖complexToRealPi ι z‖ ≤ ‖z‖ ≤ √2 * ‖complexToRealPi ι z‖`
(`TauCeti.norm_complexToRealPi_le`, `TauCeti.norm_le_sqrt_two_mul_norm_complexToRealPi`).
-/

public section

namespace TauCeti

variable (ι : Type*)

/-- Split a complex vector into its real and imaginary coordinate blocks, with plain functions
`ι ⊕ ι → ℝ` as target: `Sum.inl i` is the real part and `Sum.inr i` the imaginary part of the
`i`-th coordinate. -/
noncomputable def complexToRealPi : (ι → ℂ) ≃L[ℝ] (ι ⊕ ι → ℝ) where
  toFun z := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  invFun a i := (a (Sum.inl i) : ℂ) + (a (Sum.inr i) : ℂ) * Complex.I
  left_inv z := by ext i; simp
  right_inv a := by ext (i | i) <;> simp
  map_add' z w := by ext (i | i) <;> simp
  map_smul' r z := by ext (i | i) <;> simp
  continuous_toFun := continuous_pi fun k ↦ by cases k <;> dsimp <;> fun_prop
  continuous_invFun := continuous_pi fun i ↦ by fun_prop

@[simp]
theorem complexToRealPi_apply (z : ι → ℂ) (k : ι ⊕ ι) :
    complexToRealPi ι z k = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) k := (rfl)

/-- Recombine two real coordinate blocks into a complex vector. -/
@[simp]
theorem complexToRealPi_symm_apply (a : ι ⊕ ι → ℝ) (i : ι) :
    (complexToRealPi ι).symm a i = (a (Sum.inl i) : ℂ) + (a (Sum.inr i) : ℂ) * Complex.I := (rfl)

/-- Split a complex vector into its real and imaginary coordinate blocks, as a real
continuous linear equivalence into `EuclideanSpace ℝ (ι ⊕ ι)`. -/
noncomputable def complexToRealEuclidean : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
  (complexToRealPi ι).trans (EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm

/-- Forgetting the Euclidean structure of `TauCeti.complexToRealEuclidean` gives
`TauCeti.complexToRealPi`. -/
theorem ofLp_complexToRealEuclidean (z : ι → ℂ) :
    (complexToRealEuclidean ι z).ofLp = complexToRealPi ι z := (rfl)

@[simp]
theorem complexToRealEuclidean_apply (z : ι → ℂ) (k : ι ⊕ ι) :
    complexToRealEuclidean ι z k =
      Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) k := (rfl)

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

section Fintype

variable [Fintype ι]

/-- Splitting a complex vector into its real and imaginary coordinates does not increase its
maximum norm. -/
theorem norm_complexToRealPi_le (z : ι → ℂ) : ‖complexToRealPi ι z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun k ↦ ?_
  rcases k with i | i
  · simpa using (Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)
  · simpa using (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)

/-- The maximum norm of a complex vector is at most `√2` times the maximum norm of its real and
imaginary coordinates. -/
theorem norm_le_sqrt_two_mul_norm_complexToRealPi (z : ι → ℂ) :
    ‖z‖ ≤ √2 * ‖complexToRealPi ι z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (Complex.norm_le_sqrt_two_mul_max (z i)).trans ?_
  gcongr
  refine max_le ?_ ?_
  · simpa using norm_le_pi_norm (complexToRealPi ι z) (.inl i)
  · simpa using norm_le_pi_norm (complexToRealPi ι z) (.inr i)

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

end Fintype

end TauCeti
