/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
public import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Cauchy–Schwarz and Liouville inequalities for Gram determinants over a CM field

Let `E` be a CM field and `Q` a matrix over `E` that is positive semidefinite under every complex
embedding. For matrices `a` and `b` of the same shape, the Cauchy–Schwarz inequality for Gram
determinants at each infinite place multiplies out to the inequality
`|N det (aᴴ Q b)|² ≤ |N det (aᴴ Q a)| · |N det (bᴴ Q b)|` for the norm `N` to `ℚ`, since `|N x|` is
the product over the infinite places `w` of `w x ^ 2`.

Since the generalised index of the image of `x ∈ E` in the finite adeles is `|N x|`, this bounds
the generalised index of `det (vᴴ (aᴴ Q b) v')` for square matrices `v`, `v'` over the finite
adeles by `[det v] · (|N det (aᴴ Q a)| · |N det (bᴴ Q b)|)^(1/2) · [det v']`: a Liouville inequality
for Gram determinants.

If `a` and `b` have the same Gram matrix for `Q`, the complex bound
`‖det ((A - B)ᴴ G (A - B))‖ ≤ 4 ^ n ‖det (Aᴴ G A)‖` at each infinite place multiplies out to
`|N det ((a - b)ᴴ Q (a - b))| ≤ 4 ^ (n [E : ℚ]) · |N det (aᴴ Q a)|` for `n` columns.

## Main results

* `NumberField.IsCMField.abs_norm_det_conjTranspose_mul_mul_sq_le`: the Cauchy–Schwarz inequality
  for norms.
* `NumberField.IsCMField.genIndex_det_conjTranspose_mul_map_mul_sq_le`: the Liouville inequality.
* `NumberField.IsCMField.abs_norm_det_conjTranspose_sub_mul_mul_sub_le`: the Gram determinant of
  the difference of two families with the same Gram matrix.
* `NumberField.IsCMField.infinitePlace_det_conjTranspose_mul_mul_eq_norm`: the value of a Gram
  determinant at an infinite place, through the complex embedding.

## References

Adapted from `New.Filling.liouville_gram` in
`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), where `Q` is positive
definite, `v` and `v'` are invertible and the generalised index is bounded below by a real number
`x`. The bound for the Gram determinant of a difference is adapted from
`New.Filling.abs_norm_det_smul` and `New.Filling.abs_norm_det_gram_sub_le` in
`src/New/Spanning/RemainingTerms/Gain.lean` of the same repository and commit, where `Q` is the
form `S.positiveGram` of a filling and the exponent is written `2 * i * numInfPlaces E`.
-/

public section

open Matrix
open scoped ComplexOrder NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {τ σ : Type*} [Fintype τ]
  [Fintype σ] [DecidableEq σ]

/-- The value at an infinite place `w` of a Gram determinant over `E` is the modulus of the Gram
determinant of the images under `w.embedding`. -/
theorem infinitePlace_det_conjTranspose_mul_mul_eq_norm (w : InfinitePlace E) (Q : Matrix τ τ E)
    (c d : Matrix τ σ E) : w (cᴴ * Q * d).det =
      ‖((c.map w.embedding)ᴴ * Q.map w.embedding * d.map w.embedding).det‖ := by
  rw [← InfinitePlace.norm_embedding_eq, RingHom.map_det, RingHom.mapMatrix_apply,
    ← conjTranspose_map_mul_mul fun _ ↦ by simp [complexEmbedding_complexConj]]

/-- **Cauchy–Schwarz for norms of Gram determinants over a CM field.** If `Q` is positive
semidefinite under the embedding of every infinite place, then for matrices `a` and `b` of the
same shape, `|N det (aᴴ Q b)|² ≤ |N det (aᴴ Q a)| · |N det (bᴴ Q b)|`, `N` the norm to `ℚ`. -/
theorem abs_norm_det_conjTranspose_mul_mul_sq_le {Q : Matrix τ τ E}
    (hQ : ∀ w : InfinitePlace E, (Q.map w.embedding).PosSemidef) (a b : Matrix τ σ E) :
    |(Algebra.norm ℚ (aᴴ * Q * b).det : ℝ)| ^ 2 ≤
      |(Algebra.norm ℚ (aᴴ * Q * a).det : ℝ)| * |(Algebra.norm ℚ (bᴴ * Q * b).det : ℝ)| := by
  -- `|N x|` is the product of the `w x ^ 2`, as every infinite place of `E` is complex.
  have hN (x : E) : |(Algebra.norm ℚ x : ℝ)| = ∏ w : InfinitePlace E, w x ^ 2 := by
    rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm]
    simp [IsTotallyComplex.mult_eq]
  simp only [hN, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  simpa only [infinitePlace_det_conjTranspose_mul_mul_eq_norm] using
    (hQ w).norm_det_conjTranspose_mul_mul_sq_le (a.map w.embedding)
    (b.map w.embedding)

open NumberField.FiniteAdeleRing in
/-- **The Liouville inequality for Gram determinants.** Let `Q` be positive semidefinite under the
embedding of every infinite place, and let `v`, `v'` be square matrices over the finite adeles. The
generalised index of `det (vᴴ (aᴴ Q b) v')` satisfies
`[det (vᴴ (aᴴ Q b) v')]² ≤ [det v]² · |N det (aᴴ Q a)| · |N det (bᴴ Q b)| · [det v']²`. -/
theorem genIndex_det_conjTranspose_mul_map_mul_sq_le {Q : Matrix τ τ E}
    (hQ : ∀ w : InfinitePlace E, (Q.map w.embedding).PosSemidef) (a b : Matrix τ σ E)
    (v v' : Matrix σ σ 𝔸ᶠ[E]) :
    (genIndex E (vᴴ * (aᴴ * Q * b).map (algebraMap E 𝔸ᶠ[E]) * v').det : ℝ) ^ 2 ≤
      (genIndex E v.det : ℝ) ^ 2 * |(Algebra.norm ℚ (aᴴ * Q * a).det : ℝ)| *
        |(Algebra.norm ℚ (bᴴ * Q * b).det : ℝ)| * (genIndex E v'.det : ℝ) ^ 2 := by
  have h : (genIndex E (vᴴ * (aᴴ * Q * b).map (algebraMap E 𝔸ᶠ[E]) * v').det : ℝ) =
      genIndex E v.det * |(Algebra.norm ℚ (aᴴ * Q * b).det : ℝ)| * genIndex E v'.det := by
    rw [det_mul, det_mul, det_conjTranspose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      map_mul, map_mul, genIndex_star, genIndex_algebraMap]
    push_cast
    ring
  rw [h, mul_pow, mul_pow]
  calc _ ≤ (genIndex E v.det : ℝ) ^ 2 * (|(Algebra.norm ℚ (aᴴ * Q * a).det : ℝ)| *
        |(Algebra.norm ℚ (bᴴ * Q * b).det : ℝ)|) * (genIndex E v'.det : ℝ) ^ 2 := by
        gcongr
        exact abs_norm_det_conjTranspose_mul_mul_sq_le hQ a b
    _ = _ := by ring

/-- **Gram determinant of a difference over a CM field.** Let `Q` be positive semidefinite under
the embedding of every infinite place, and let `a` and `b` have the same Gram matrix for `Q`.
Then `|N det ((a - b)ᴴ Q (a - b))| ≤ 4 ^ (n d) · |N det (aᴴ Q a)|`, where `N` is the norm to `ℚ`,
`n` is the number of columns and `d = [E : ℚ]`. -/
theorem abs_norm_det_conjTranspose_sub_mul_mul_sub_le {Q : Matrix τ τ E}
    (hQ : ∀ w : InfinitePlace E, (Q.map w.embedding).PosSemidef) {a b : Matrix τ σ E}
    (h : bᴴ * Q * b = aᴴ * Q * a) :
    |(Algebra.norm ℚ ((a - b)ᴴ * Q * (a - b)).det : ℝ)| ≤
      4 ^ (Fintype.card σ * Module.finrank ℚ E) * |(Algebra.norm ℚ (aᴴ * Q * a).det : ℝ)| := by
  -- `N 4 = 4 ^ d`, and at each place the bound is the complex one.
  have h_four : |(Algebra.norm ℚ ((4 : E) ^ Fintype.card σ) : ℝ)| =
      4 ^ (Fintype.card σ * Module.finrank ℚ E) := by
    rw [map_pow, show (4 : E) = algebraMap ℚ E 4 by simp, Algebra.norm_algebraMap]
    push_cast
    rw [abs_pow, abs_pow, ← pow_mul, mul_comm]
    norm_num
  rw [← h_four, ← abs_mul, ← Rat.cast_mul, ← map_mul]
  refine InfinitePlace.abs_norm_le_abs_norm_of_forall_le fun w ↦ ?_
  have h_star (x : E) : w.embedding (star x) = star (w.embedding x) := by
    simp [complexEmbedding_complexConj]
  rw [map_mul, map_pow, InfinitePlace.map_ofNat, infinitePlace_det_conjTranspose_mul_mul_eq_norm,
    infinitePlace_det_conjTranspose_mul_mul_eq_norm, Matrix.map_sub _ (map_sub w.embedding)]
  refine (hQ w).norm_det_conjTranspose_sub_mul_mul_sub_le ?_
  rw [conjTranspose_map_mul_mul h_star, conjTranspose_map_mul_mul h_star, h]

end NumberField.IsCMField
