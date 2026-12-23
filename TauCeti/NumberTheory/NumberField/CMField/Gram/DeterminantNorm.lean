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

## Main results

* `NumberField.IsCMField.abs_norm_det_conjTranspose_mul_mul_sq_le`: the Cauchy–Schwarz inequality
  for norms.
* `NumberField.IsCMField.genIndex_det_conjTranspose_mul_map_mul_sq_le`: the Liouville inequality.

## References

Adapted from `New.Filling.liouville_gram` in
`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), where `Q` is positive
definite, `v` and `v'` are invertible and the generalised index is bounded below by a real number
`x`.
-/

public section

open Matrix
open scoped ComplexOrder NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {τ σ : Type*} [Fintype τ]
  [Fintype σ] [DecidableEq σ]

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
  have hw (w : InfinitePlace E) (c d : Matrix τ σ E) : w (cᴴ * Q * d).det =
      ‖((c.map w.embedding)ᴴ * Q.map w.embedding * d.map w.embedding).det‖ := by
    rw [← InfinitePlace.norm_embedding_eq, RingHom.map_det, RingHom.mapMatrix_apply,
      ← conjTranspose_map_mul_mul fun _ ↦ by simp [complexEmbedding_complexConj]]
  simp only [hN, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  simpa only [hw] using (hQ w).norm_det_conjTranspose_mul_mul_sq_le (a.map w.embedding)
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

end NumberField.IsCMField
