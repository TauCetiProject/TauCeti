/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Determinants of rectangular products

Over a commutative semiring, group the permutation terms of each sign in a rectangular
product `A * B` by the row selections of `B`. When the middle index type is strictly smaller,
every selection repeats a row, so the two sums agree. Subtracting the sums gives the ring
special cases `Matrix.det_mul_eq_sum_prod_mul_det_submatrix` and
`Matrix.det_mul_eq_zero_of_card_lt`. This also handles oversized minors of pairing matrices.
For a weighted Hermitian square `A * diagonal d * Aᴴ` over a star
ring, regrouping the expansion along the permutations of the rows gives the expansion of
`(card ι)! * det (A * diagonal d * Aᴴ)` as a sum of weighted squared column minors of `A`, over all
maps into the column index type.

## Main results

* `Matrix.detp_mul_eq_sum_prod_mul_detp_submatrix` expands the sum for either sign
  by choosing one row of the second factor for each row of the product.
* `Matrix.detp_mul_eq_of_card_lt` gives equality of the two sums when every choice
  must repeat a row.
* `Matrix.det_mul_eq_sum_prod_mul_det_submatrix`: the expansion of `det (A * B)` for a
  rectangular middle factor, as a sum over maps into the middle index type.
* `Matrix.det_map_mul_mul_eq_sum_smul`: the same expansion of `det ((M * Y) * Z)` along the rows
  of the middle factor `Y`, for `M`, `Y` over `R` and `Z` over an `R`-algebra.
* `Matrix.exists_det_submatrix_ne_zero_of_det_mul_ne_zero` selects a nonzero entry in each
  row of the first factor so the corresponding rows of the second form a nonzero minor.
* `Matrix.det_mul_map_ne_zero_of_linearIndependent_pow`: if `B` has a nonzero minor and
  enough powers of `x` are linearly independent, then the product of the matrix `(x ^ (l * n ^ b))`
  with `B` has nonzero determinant.
* `Matrix.det_submatrix_eq_zero_of_apply_eq`: a submatrix with a repeated row index has
  determinant zero.
* `Matrix.injective_row_indices_of_det_submatrix_ne_zero` and
  `Matrix.injective_col_indices_of_det_submatrix_ne_zero` give injectivity of both index maps
  of a nonzero minor.
* `Matrix.sum_det_submatrix_eq_sum_embedding`: the sum of `det (A.submatrix f f)` over all maps `f`
  is the sum over the injective ones.
* `Matrix.det_mul_eq_zero_of_card_lt`: a square matrix factoring through a strictly smaller
  index type has determinant zero.
* `Matrix.factorial_mul_det_mul_eq_sum_det_submatrix_mul_det_submatrix`: the factorial multiple
  `(card ι)! * det (A * B)` is the sum over all maps `f` of products of corresponding minors.
* `Matrix.factorial_mul_det_mul_diagonal_mul_conjTranspose`: `(card ι)! * det (A * diagonal d * Aᴴ)`
  is the sum over all maps `f` of `∏ i, d (f i)` times the squared column minor of `A` at `f`.

## Attribution

`Matrix.det_map_mul_mul_eq_sum_smul` is adapted from the proof of
`New.Rows.realPairWeil_mem_span_pairedDetProd` in `src/Lib/SiegelWeil/Reproduction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).

## References

* J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS (2009), (4.5.2).
-/

public section

namespace Matrix

section CommSemiring

variable {ι m R : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [CommSemiring R]

/-- The determinant terms of sign `s` in a rectangular product, grouped by row selections
of the second factor and weighted by the corresponding entries of the first. -/
theorem detp_mul_eq_sum_prod_mul_detp_submatrix (A : Matrix ι m R) (B : Matrix m ι R)
    (s : ℤˣ) :
    (A * B).detp s = ∑ f : ι → m, (∏ i, A i (f i)) * (B.submatrix f id).detp s := by
  simp only [detp, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib,
    submatrix_apply, id_eq, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- If a square matrix factors through a smaller index type, the sum of permutation
terms is independent of the chosen sign over any commutative semiring. -/
theorem detp_mul_eq_of_card_lt (A : Matrix ι m R) (B : Matrix m ι R)
    (h : Fintype.card m < Fintype.card ι) (s : ℤˣ := 1) (t : ℤˣ := -1) :
    (A * B).detp s = (A * B).detp t := by
  rw [detp_mul_eq_sum_prod_mul_detp_submatrix, detp_mul_eq_sum_prod_mul_detp_submatrix]
  refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) ?_
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  refine detp_eq_of_row_eq hij ?_ s t
  ext k
  simp only [row_apply, submatrix_apply, hf]

end CommSemiring

variable {ι m R : Type*} [CommRing R]

/-- **The determinant of a product through a rectangular middle factor.** For `A : ι × m` and
`B : m × ι`, the determinant of `A * B` is the sum, over all maps `f : ι → m`, of
`∏ i, A i (f i)` times the determinant of `B.submatrix f id`. This is multilinearity of the
determinant in the rows of `A * B`; after the repeated-row terms vanish, grouping the injective
terms by the image of `f` gives the Cauchy–Binet formula. -/
theorem det_mul_eq_sum_prod_mul_det_submatrix [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix ι m R) (B : Matrix m ι R) :
    (A * B).det = ∑ f : ι → m, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  simp only [det_eq_detp_sub_detp, detp_mul_eq_sum_prod_mul_detp_submatrix, mul_sub,
    Finset.sum_sub_distrib]

/-- **Expanding a determinant along the rows of a middle factor.** For `M : ι × k` and
`Y : k × m` over `R` and `Z : m × ι` over an `R`-algebra `S`, the determinant of `(M * Y) * Z` is
the sum, over all maps `r : ι → k`, of `∏ a, M a (r a)` times the determinant of the rows `r` of
`Y` times `Z`. -/
theorem det_map_mul_mul_eq_sum_smul {S k : Type*} [CommRing S] [Algebra R S] [Fintype ι]
    [DecidableEq ι] [Fintype k] [Fintype m] (M : Matrix ι k R) (Y : Matrix k m R)
    (Z : Matrix m ι S) :
    ((M * Y).map (algebraMap R S) * Z).det =
      ∑ r : ι → k, (∏ a, M a (r a)) • ((Y.submatrix r id).map (algebraMap R S) * Z).det := by
  rw [Matrix.map_mul, Matrix.mul_assoc, det_mul_eq_sum_prod_mul_det_submatrix]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Algebra.smul_def, map_prod, submatrix_mul _ _ r id id Function.bijective_id, submatrix_id_id,
    submatrix_map]
  simp only [map_apply]

/-- A nonzero determinant of a rectangular product selects a nonzero entry in each row
of the first factor such that the corresponding rows of the second form a nonzero minor. -/
theorem exists_det_submatrix_ne_zero_of_det_mul_ne_zero [Fintype ι] [DecidableEq ι] [Fintype m]
    {A : Matrix ι m R} {B : Matrix m ι R} (h : (A * B).det ≠ 0) :
    ∃ f : ι → m, (∀ i, A i (f i) ≠ 0) ∧ (B.submatrix f id).det ≠ 0 := by
  rw [det_mul_eq_sum_prod_mul_det_submatrix] at h
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨f, fun i hz ↦ left_ne_zero_of_mul hf (Finset.prod_eq_zero (Finset.mem_univ i) hz),
    right_ne_zero_of_mul hf⟩

/-- Let `B` be an `n × k` matrix over `R` with a nonzero `k × k` minor, and let the powers of
`x ∈ A` of exponent less than `n ^ k` be linearly independent over `R`. Then the product of the
`k × n` matrix with entries `x ^ (l * n ^ b)` and `B` has nonzero determinant. -/
theorem det_mul_map_ne_zero_of_linearIndependent_pow {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {k n : ℕ} {x : A} (hx : LinearIndependent R fun i : Fin (n ^ k) ↦ x ^ (i : ℕ))
    {B : Matrix (Fin n) (Fin k) R} {g : Fin k → Fin n} (hg : (B.submatrix g id).det ≠ 0) :
    ((of fun (b : Fin k) (l : Fin n) ↦ x ^ ((l : ℕ) * n ^ (b : ℕ))) *
      B.map (algebraMap R A)).det ≠ 0 := by
  -- The determinant is `∑ f, x ^ (∑ b, f b * n ^ b) * det (B.submatrix f id)`, and the exponents
  -- are the numbers less than `n ^ k`, each occurring once.
  have hterm (f : Fin k → Fin n) :
      (∏ b, x ^ ((f b : ℕ) * n ^ (b : ℕ))) * ((B.map (algebraMap R A)).submatrix f id).det =
        (B.submatrix f id).det • x ^ (finFunctionFinEquiv f : ℕ) := by
    rw [finFunctionFinEquiv_apply, ← Finset.prod_pow_eq_pow_sum, Algebra.smul_def, RingHom.map_det,
      RingHom.mapMatrix_apply, submatrix_map, mul_comm]
  intro h
  simp only [det_mul_eq_sum_prod_mul_det_submatrix, of_apply, hterm] at h
  exact hg (Fintype.linearIndependent_iff.1 ((linearIndependent_equiv finFunctionFinEquiv).2 hx)
    (fun f ↦ (B.submatrix f id).det) h g)

/-- A submatrix with a repeated row index has determinant zero: if `f i = f j` for `i ≠ j`, rows
`i` and `j` of `A.submatrix f g` agree. -/
theorem det_submatrix_eq_zero_of_apply_eq {n : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix m n R) {f : ι → m} (g : ι → n) {i j : ι} (hij : i ≠ j) (hf : f i = f j) :
    (A.submatrix f g).det = 0 :=
  det_zero_of_row_eq hij (by ext k; simp [hf])

/-- The row indices of a nonzero minor are distinct. -/
theorem injective_row_indices_of_det_submatrix_ne_zero {n : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix m n R} {f : ι → m} {g : ι → n} (h : (A.submatrix f g).det ≠ 0) :
    Function.Injective f :=
  fun _ _ he ↦ by_contra fun hne ↦ h (det_submatrix_eq_zero_of_apply_eq A g hne he)

/-- The column indices of a nonzero minor are distinct. -/
theorem injective_col_indices_of_det_submatrix_ne_zero {n : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix m n R} {f : ι → m} {g : ι → n} (h : (A.submatrix f g).det ≠ 0) :
    Function.Injective g := by
  rw [← det_transpose, transpose_submatrix] at h
  exact injective_row_indices_of_det_submatrix_ne_zero h

/-- In the sum of the determinants of `A.submatrix f f` over all maps `f : ι → n`, only the
injective maps contribute: the others give a determinant with two equal rows. -/
theorem sum_det_submatrix_eq_sum_embedding {n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : Matrix n n R) :
    ∑ f : ι → n, (A.submatrix f f).det = ∑ e : ι ↪ n, (A.submatrix e e).det := by
  refine (Fintype.sum_of_injective (fun e : ι ↪ n ↦ ⇑e) DFunLike.coe_injective _ _
    (fun f hf ↦ ?_) fun e ↦ rfl).symm
  by_contra h
  exact hf ⟨⟨f, injective_row_indices_of_det_submatrix_ne_zero h⟩, rfl⟩

/-- A square matrix factoring through a strictly smaller finite index type has determinant
zero, over any commutative ring. -/
theorem det_mul_eq_zero_of_card_lt [Fintype ι] [Fintype m] [DecidableEq ι]
    (M : Matrix ι m R) (N : Matrix m ι R)
    (h : Fintype.card m < Fintype.card ι) : (M * N).det = 0 := by
  rw [det_eq_detp_sub_detp, sub_eq_zero]
  exact detp_mul_eq_of_card_lt M N h

/-- **The determinant of a rectangular product, summed over all maps.** For `A : ι × κ` and
`B : κ × ι`, `(card ι)! * det (A * B)` is the sum, over all maps `f : ι → κ`, of the product of
the determinant of the columns `f` of `A` and the determinant of the rows `f` of `B`. -/
theorem factorial_mul_det_mul_eq_sum_det_submatrix_mul_det_submatrix {κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    ((Fintype.card ι).factorial : R) * (A * B).det =
      ∑ f : ι → κ, (A.submatrix id f).det * (B.submatrix f id).det := by
  set T : (ι → κ) → R := fun f ↦ (∏ i, A i (f i)) * (B.submatrix f id).det with hT
  have hperm (f : ι → κ) (σ : Equiv.Perm ι) :
      T (f ∘ σ) = ((Equiv.Perm.sign σ : ℤ) * ∏ i, (A.submatrix id f)ᵀ (σ i) i) *
        (B.submatrix f id).det := by
    have hB : B.submatrix (f ∘ σ) id = (B.submatrix f id).submatrix σ id := by
      ext i j
      simp only [submatrix_apply, Function.comp_apply, id_eq]
    simp only [hT, Function.comp_apply, hB, det_permute, transpose_apply, submatrix_apply, id_eq]
    ring
  have hsum (f : ι → κ) : ∑ σ : Equiv.Perm ι, T (f ∘ σ) =
      (A.submatrix id f).det * (B.submatrix f id).det := by
    simp_rw [hperm, ← Finset.sum_mul, ← det_apply', det_transpose]
  calc ((Fintype.card ι).factorial : R) * (A * B).det
      = ∑ _σ : Equiv.Perm ι, ∑ f, T f := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
          det_mul_eq_sum_prod_mul_det_submatrix]
    _ = ∑ σ : Equiv.Perm ι, ∑ f, T (f ∘ σ) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact (Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl κ)) T).symm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ ↦ hsum f

/-- **The determinant of a weighted Hermitian square, summed over all maps.** For `A : ι × κ`
and weights `d : κ → R` over a commutative star ring, `(card ι)! * det (A * diagonal d * Aᴴ)` is
the sum, over all maps `f : ι → κ`, of `∏ i, d (f i)` times `det M * star (det M)` for the column
minor `M = A.submatrix id f`. Maps that are not injective contribute `0`, and each set of
`card ι` columns is counted once for each of its orderings. -/
theorem factorial_mul_det_mul_diagonal_mul_conjTranspose [StarRing R] {κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R) (d : κ → R) :
    ((Fintype.card ι).factorial : R) * (A * diagonal d * Aᴴ).det =
      ∑ f : ι → κ, (∏ i, d (f i)) * ((A.submatrix id f).det * star (A.submatrix id f).det) := by
  rw [Matrix.mul_assoc, factorial_mul_det_mul_eq_sum_det_submatrix_mul_det_submatrix]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hrow : (diagonal d * Aᴴ).submatrix f id =
      of fun i j ↦ d (f i) * (A.submatrix id f)ᴴ i j := by
    ext i j
    simp [diagonal_mul]
  rw [hrow, det_mul_column, det_conjTranspose]
  ring

end Matrix
