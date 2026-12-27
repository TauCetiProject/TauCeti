/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Determinants with entries in row ideals

Every term `sign σ * ∏ i, A i (σ i)` of the Leibniz expansion of a square determinant takes exactly
one factor from each row. So if every entry of row `i` lies in an ideal `J i`, the determinant lies
in the product ideal `∏ i, J i`, and symmetrically for columns; conversely, the determinants with
rows in the `J i` generate `∏ i, J i`, already through diagonal matrices. The common-ideal form
puts the determinant in `J ^ card n`, and the divisibility form says that if `r i` divides every
entry of row `i` then `∏ i, r i` divides the determinant. The exact identity behind the
divisibility form, that scaling row `i` by `r i` multiplies the determinant by `∏ i, r i`, is
Mathlib's `Matrix.det_mul_column`.

Each membership and divisibility statement is applied to the full-row minors
`det (A.submatrix id c)` of a rectangular matrix `A`, for an arbitrary column choice `c`; nothing
requires `c` to be injective. The generation statement `Matrix.span_det_eq_prod_row_ideals` is
only stated for square matrices.

The empty product of ideals is `⊤`, which contains the determinant `1` of a `0 × 0` matrix, so no
statement needs the index type to be nonempty.

By multilinearity of the determinant in its columns, the determinant of a sum `∑ i, G i` is the
sum of the determinants of the matrices formed by picking each column `j` from some `G (f j)`.
So the determinant of an `R`-linear combination `∑ i, s i • G i` of matrices lies in an ideal `P`
whenever every matrix formed by picking each column `j` from some `G (f j)` has determinant in
`P`. Applied to a sum `Z + G` with the entries of
`G` in an ideal `I`, this bounds the determinant by the rank of `Z`: a column selection taking more
than `rank Z` columns from `Z` has dependent columns, and one taking at most `r` columns from `Z`
takes at least `card m - r` columns from `G`. So `det (Z + G) ∈ I ^ (card m - r)` when `Z` has rank
at most `r`, the rank being read in a domain into which `R` embeds: `R` itself when it is a domain,
or a field containing `R`. For `Z` with entries in `p ^ (-b) ℤ` and `G` with entries in `p ^ q ℤ`,
scaling by `p ^ b` reduces to the integral case, and `det (Z + G) ∈ p ^ (q (s - r) - b r) ℤ` for
matrices of size `s`. The same count gives an ultrametric form: for a nonarchimedean absolute value
`abv`, if the entries of `Z` lie in the unit ball and those of `G` have absolute value at most
`ε ≤ 1`, then `abv (det (Z + G)) ≤ ε ^ (card m - r)`.

## Main results

* `Matrix.det_mem_prod_row_ideals`, `Matrix.det_mem_prod_col_ideals`: the determinant lies in the
  product of the row ideals, and of the column ideals.
* `Matrix.span_det_eq_prod_row_ideals`: these determinants generate the product of the row
  ideals.
* `Matrix.det_mem_pow_card`: the determinant of a matrix with all entries in `J` lies in
  `J ^ card n`.
* `Matrix.prod_dvd_det_of_dvd_row`, `Matrix.prod_mul_prod_dvd_det_of_dvd`,
  `Matrix.pow_card_dvd_det`: row divisors (and combined row-and-column divisors) multiply to a
  divisor of the determinant, and a common divisor `r` of all entries gives `r ^ card n ∣ det A`.
* `Matrix.det_submatrix_mem_prod_row_ideals` and its companions: the membership and
  divisibility statements for every full-row minor of a rectangular matrix.
* `Matrix.dvd_det_of_forall_row_mem_span`: if every row of a square matrix `N` lies in the row span
  of `M`, any common divisor of the full-column minors of `M` divides `N.det`.
* `Matrix.det_sum_eq_sum_det`: the multilinear expansion of the determinant of a sum by columns.
* `Matrix.det_eq_zero_of_rank_map_le_of_col_eq`: a square matrix sharing more than `rank Z`
  columns with `Z` has determinant zero.
* `Matrix.det_sum_smul_mem_of_forall_det_mem`: the determinant of `∑ i, s i • G i` lies in an
  ideal `P` whenever every column-selection matrix `of fun r j ↦ G (f j) r j` has determinant in
  `P`.
* `Matrix.det_add_mem_pow_of_rank_map_le`, `Matrix.pow_dvd_det_add_of_rank_map_le`: if `Z` has
  rank at most `r` over a domain containing `R` and the entries of `G` lie in `I` (or are divisible
  by `d`), then `det (Z + G) ∈ I ^ (card m - r)` (or `d ^ (card m - r) ∣ det (Z + G)`).
* `Matrix.abv_det_add_le_pow_of_rank_map_le`: for a nonarchimedean absolute value, if `Z` has
  rank at most `r` and entries in the unit ball and the entries of `G` are at most `ε ≤ 1`, then
  `abv (det (Z + G)) ≤ ε ^ (card m - r)`.
* `Matrix.exists_det_add_eq_pow_mul_of_rank_le`: if `Z` has integer entries and rank at most `r`
  and `G` has entries in `d ℤ`, then `det (Z + G) ∈ d ^ (s - r) ℤ`, for matrices of size `s`.
* `Matrix.exists_det_add_eq_zpow_mul_of_rank_le`: if `Z` has entries in `p ^ (-b) ℤ` and rank at
  most `r` and `G` has entries in `p ^ q ℤ`, then `det (Z + G) ∈ p ^ (q (s - r) - b r) ℤ`.
* `Matrix.zpow_le_abs_det_add_of_rank_le`: over an ordered field, such a determinant, if nonzero,
  is at least `p ^ (q (s - r) - b r)` in absolute value.

## References

* S. Treil, *Linear Algebra Done Wrong*, Chapter 3, formula (4.2): every term of the expansion
  contains exactly one entry from each row and each column.
* The row-span determinant divisibility theorem is adapted from `grh-lean`,
  `src/Lib/General/Algebra/SharpMinors.lean`
  (Copyright 2026 Anthropic, PBC, Apache 2.0).
-/

public section

namespace Matrix

open Finset

variable {m n R : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- **Determinants lie in the product of the row ideals.** If every entry of row `i` lies in the
ideal `J i`, then `det A ∈ ∏ i, J i`. The empty product is `⊤`. -/
theorem det_mem_prod_row_ideals (A : Matrix m m R) (J : m → Ideal R) (h : ∀ i j, A i j ∈ J i) :
    A.det ∈ ∏ i, J i := by
  rw [← det_transpose, det_apply']
  exact sum_mem fun σ _ ↦
    Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ ↦ h i (σ i))

/-- **Determinants lie in the product of the column ideals.** If every entry of column `j` lies in
the ideal `J j`, then `det A ∈ ∏ j, J j`. -/
theorem det_mem_prod_col_ideals (A : Matrix m m R) (J : m → Ideal R) (h : ∀ i j, A i j ∈ J j) :
    A.det ∈ ∏ j, J j := by
  rw [← det_transpose]
  exact det_mem_prod_row_ideals Aᵀ J fun i j ↦ h j i

open scoped Pointwise in
/-- **Row ideals generate their product.** The determinants of the square matrices whose `i`-th
row has entries in `J i` generate the product ideal `∏ i, J i`: diagonal matrices already give
every product `∏ i, x i` with `x i ∈ J i`. -/
theorem span_det_eq_prod_row_ideals (J : m → Ideal R) :
    Ideal.span {d | ∃ A : Matrix m m R, (∀ i j, A i j ∈ J i) ∧ A.det = d} = ∏ i, J i := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨A, hA, rfl⟩
    exact det_mem_prod_row_ideals A J hA
  · calc ∏ i, J i = ∏ i, Ideal.span (J i : Set R) := by simp only [Ideal.span_eq]
      _ = Ideal.span (∏ i, (J i : Set R)) := Ideal.prod_span _ _
      _ ≤ _ := Ideal.span_mono fun x hx ↦ by
        obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod _ x).mp hx
        refine ⟨diagonal g, fun i j ↦ ?_, det_diagonal⟩
        by_cases hij : i = j
        · simpa [hij] using hg j
        · simp [diagonal_apply_ne _ hij]

/-- **Common-ideal form.** If every entry of a square matrix lies in `J`, its determinant lies in
`J ^ card m`. -/
theorem det_mem_pow_card (A : Matrix m m R) {J : Ideal R} (h : ∀ i j, A i j ∈ J) :
    A.det ∈ J ^ Fintype.card m := by
  simpa using det_mem_prod_row_ideals A (fun _ ↦ J) h

/-- **Row-divisor form.** If `r i` divides every entry of row `i`, then `∏ i, r i` divides the
determinant. -/
theorem prod_dvd_det_of_dvd_row (A : Matrix m m R) (r : m → R) (h : ∀ i j, r i ∣ A i j) :
    ∏ i, r i ∣ A.det := by
  simpa [← Ideal.mem_span_singleton, ← Ideal.prod_span_singleton] using
    det_mem_prod_row_ideals A (fun i ↦ Ideal.span {r i}) fun i j ↦
      Ideal.mem_span_singleton.2 (h i j)

/-- **Row-and-column-divisor form.** If `r i * c j` divides entry `(i, j)` of `A`, then
`(∏ i, r i) * (∏ j, c j)` divides `A.det`. -/
theorem prod_mul_prod_dvd_det_of_dvd (A : Matrix m m R) (r c : m → R)
    (h : ∀ i j, r i * c j ∣ A i j) :
    (∏ i, r i) * (∏ j, c j) ∣ A.det := by
  choose M hM using h
  have hmat : A = Matrix.diagonal r * Matrix.of M * Matrix.diagonal c := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, hM i j]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact ⟨(Matrix.of M).det, by ring⟩

/-- **Principal form.** If `r` divides every entry of a square matrix, then `r ^ card m` divides
its determinant. -/
theorem pow_card_dvd_det (A : Matrix m m R) {r : R} (h : ∀ i j, r ∣ A i j) :
    r ^ Fintype.card m ∣ A.det := by
  simpa using prod_dvd_det_of_dvd_row A (fun _ ↦ r) h

/-! ### Full-row minors of rectangular matrices -/

/-- Every full-row minor of a rectangular matrix whose row `i` has entries in `J i` lies in
`∏ i, J i`. -/
theorem det_submatrix_mem_prod_row_ideals (A : Matrix m n R) (J : m → Ideal R)
    (h : ∀ i j, A i j ∈ J i) (c : m → n) : (A.submatrix id c).det ∈ ∏ i, J i :=
  det_mem_prod_row_ideals _ J fun i j ↦ h i (c j)

/-- If column `j` of a rectangular matrix has entries in `J j`, the full-row minor on the columns
`c` lies in `∏ i, J (c i)`. -/
theorem det_submatrix_mem_prod_col_ideals (A : Matrix m n R) (J : n → Ideal R)
    (h : ∀ i j, A i j ∈ J j) (c : m → n) : (A.submatrix id c).det ∈ ∏ i, J (c i) :=
  det_mem_prod_col_ideals _ (J ∘ c) fun i j ↦ h i (c j)

/-- Every full-row minor of a rectangular matrix with entries in `J` lies in `J ^ card m`. -/
theorem det_submatrix_mem_pow_card (A : Matrix m n R) {J : Ideal R} (h : ∀ i j, A i j ∈ J)
    (c : m → n) : (A.submatrix id c).det ∈ J ^ Fintype.card m :=
  det_mem_pow_card _ fun i j ↦ h i (c j)

/-- If `r i` divides every entry of row `i` of a rectangular matrix, then `∏ i, r i` divides every
full-row minor. -/
theorem prod_dvd_det_submatrix_of_dvd_row (A : Matrix m n R) (r : m → R)
    (h : ∀ i j, r i ∣ A i j) (c : m → n) : ∏ i, r i ∣ (A.submatrix id c).det :=
  prod_dvd_det_of_dvd_row _ r fun i j ↦ h i (c j)

/-- If `r` divides every entry of a rectangular matrix, then `r ^ card m` divides every full-row
minor. -/
theorem pow_card_dvd_det_submatrix (A : Matrix m n R) {r : R} (h : ∀ i j, r ∣ A i j)
    (c : m → n) : r ^ Fintype.card m ∣ (A.submatrix id c).det :=
  pow_card_dvd_det _ fun i j ↦ h i (c j)

/-- **Multilinear expansion of the determinant of a sum.** The determinant of `∑ i, G i` is the
sum, over all choices `f` of a summand `G (f j)` for every column `j`, of the determinant of the
matrix whose column `j` is that of `G (f j)`. -/
theorem det_sum_eq_sum_det {ι : Type*} [Fintype ι] (G : ι → Matrix m m R) :
    (∑ i, G i).det = ∑ f : m → ι, (of fun i j ↦ G (f j) i j).det := by
  rw [← det_transpose]
  have h_rows : (∑ i, G i)ᵀ = fun j : m ↦ ∑ i, (G i)ᵀ j :=
    funext₂ fun j l ↦ by simp [Matrix.sum_apply, Finset.sum_apply]
  rw [h_rows]
  -- `Matrix.det` is definitionally `detRowAlternating` applied to the rows of the matrix.
  change detRowAlternating (fun j : m ↦ ∑ i, (G i)ᵀ j) = _
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine sum_congr rfl fun f _ ↦ ?_
  -- Again by the definition of `Matrix.det`, now for the matrix with columns `G (f j)`.
  rw [← det_transpose]
  rfl

/-- **Determinant of a linear combination of matrices in an ideal.** If every matrix assembled by
choosing column `j` from `G (f j)` has determinant in an ideal `P`, then the determinant of any
`R`-linear combination `∑ i, s i • G i` also lies in `P`. -/
theorem det_sum_smul_mem_of_forall_det_mem {ι : Type*} [Fintype ι] {P : Ideal R} {s : ι → R}
    {G : ι → Matrix m m R} (hcol : ∀ f : m → ι, (of fun i j ↦ G (f j) i j).det ∈ P) :
    (∑ i : ι, s i • G i).det ∈ P := by
  rw [det_sum_eq_sum_det]
  refine sum_mem fun f _ ↦ ?_
  -- Column `j` of the selection is `s (f j)` times that of `G (f j)`.
  convert P.mul_mem_left (∏ j, s (f j)) (hcol f) using 1
  rw [← det_mul_row]
  rfl

/-- **More columns than the rank.** Let `R` embed into a domain `K` by `f`, and let the image of
`Z` in `K` have rank at most `r`. A square matrix `M` sharing with `Z` the columns `j` with `p j`,
of which there are more than `r`, has determinant zero. -/
theorem det_eq_zero_of_rank_map_le_of_col_eq {K : Type*} [CommRing K] [IsDomain K] {f : R →+* K}
    (hf : Function.Injective f) {Z M : Matrix m m R} {r : ℕ} (hZ : (Z.map f).rank ≤ r)
    (p : m → Prop) [DecidablePred p] (hp : r < #{j | p j}) (hM : ∀ j, p j → M.col j = Z.col j) :
    M.det = 0 := by
  by_contra hne
  have hli := linearIndependent_cols_of_det_ne_zero (A := M.map f)
    (by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero_iff f hf])
  have hcols : ((Z.map f).submatrix id (Subtype.val : {j // p j} → m)).col =
      (M.map f).col ∘ Subtype.val := by
    ext ⟨j, hj⟩ i
    simpa using congrArg f (congrFun (hM j hj) i).symm
  have := rank_submatrix_le_of_finite_width (Z.map f) id (Subtype.val : {j // p j} → m)
  rw [← finrank_span_range_col, hcols, finrank_span_eq_card (hli.comp _ Subtype.val_injective),
    Fintype.card_subtype] at this
  omega

/-- **The determinant of a matrix of small rank plus a matrix in an ideal.** Let `R` embed into a
domain `K` by `f`. If the image of `Z` in `K` has rank at most `r` and every entry of `G` lies in
the ideal `I`, then `det (Z + G) ∈ I ^ (card m - r)`. -/
theorem det_add_mem_pow_of_rank_map_le {K : Type*} [CommRing K] [IsDomain K] {f : R →+* K}
    (hf : Function.Injective f) {I : Ideal R} {Z G : Matrix m m R} {r : ℕ}
    (hZ : (Z.map f).rank ≤ r) (hG : ∀ i j, G i j ∈ I) :
    (Z + G).det ∈ I ^ (Fintype.card m - r) := by
  have hsum : Z + G = ∑ k : Fin 2, (1 : R) • ![Z, G] k := by
    simp [Fin.sum_univ_two]
  rw [hsum]
  -- Expand by columns: the column selection `c` takes column `j` from `Z` when `c j = 0` and from
  -- `G` otherwise.
  refine det_sum_smul_mem_of_forall_det_mem fun c ↦ ?_
  generalize hM : (of fun i j ↦ ![Z, G] (c j) i j) = M
  have hZcol (j : m) (hj : c j = 0) : M.col j = Z.col j := by
    ext i
    simp [← hM, hj]
  have hGcol (i j : m) (hj : c j ≠ 0) : M i j = G i j := by
    simp [← hM, Fin.eq_one_of_ne_zero _ hj]
  by_cases hJr : #{j | c j = 0} ≤ r
  · -- At least `card m - r` columns come from `G`.
    have hmem := det_mem_prod_col_ideals M (fun j ↦ if c j = 0 then ⊤ else I) fun i j ↦ by
      split_ifs with hj
      · exact Submodule.mem_top
      · exact hGcol i j hj ▸ hG i j
    rw [prod_ite, prod_const, prod_const, Ideal.top_pow, Ideal.top_mul] at hmem
    refine Ideal.pow_le_pow_right ?_ hmem
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
    omega
  · -- More than `r` columns come from `Z`, so they are dependent and the determinant vanishes.
    rw [det_eq_zero_of_rank_map_le_of_col_eq hf hZ (c · = 0) (by omega) hZcol]
    exact zero_mem _

/-- **The determinant of a matrix of small rank plus a small matrix, ultrametric form.** Let
`abv` be a nonarchimedean absolute value on `R`, and let `R` embed into a domain `K` by `f`. If the
image of `Z` in `K` has rank at most `r`, the entries of `Z` lie in the unit ball of `abv` and those
of `G` have absolute value at most `ε ≤ 1`, then `abv (det (Z + G)) ≤ ε ^ (card m - r)`. -/
theorem abv_det_add_le_pow_of_rank_map_le {S : Type*} [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] {abv : AbsoluteValue R S} (habv : IsNonarchimedean abv)
    {K : Type*} [CommRing K] [IsDomain K] {f : R →+* K} (hf : Function.Injective f)
    {Z G : Matrix m m R} {r : ℕ} (hZ : (Z.map f).rank ≤ r) (hZ1 : ∀ i j, abv (Z i j) ≤ 1)
    {ε : S} (hε1 : ε ≤ 1) (hG : ∀ i j, abv (G i j) ≤ ε) :
    abv (Z + G).det ≤ ε ^ (Fintype.card m - r) := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · simpa using abv_det_le_prod_of_le' (Z + G) habv (b := fun _ ↦ 1) fun i ↦ isEmptyElim i
  have hε0 : 0 ≤ ε := (abv.nonneg _).trans (hG i₀ i₀)
  have hsum : Z + G = ∑ k : Fin 2, ![Z, G] k := by simp [Fin.sum_univ_two]
  -- Expand by columns and keep the largest column selection `c`: it takes column `j` from `Z`
  -- when `c j = 0` and from `G` otherwise.
  rw [hsum, det_sum_eq_sum_det]
  obtain ⟨c, -, hc⟩ := habv.finset_image_add_of_nonempty
    (fun c : m → Fin 2 ↦ (of fun i j ↦ ![Z, G] (c j) i j).det) univ_nonempty
  refine hc.trans ?_
  by_cases hJr : #{j | c j = 0} ≤ r
  · -- At least `card m - r` columns come from `G`, each bounded by `ε`.
    refine (abv_det_le_prod_of_le' _ habv (b := fun j ↦ if c j = 0 then 1 else ε)
      fun i j ↦ ?_).trans ?_
    · split_ifs with hj
      · simpa [hj] using hZ1 i j
      · simpa [Fin.eq_one_of_ne_zero _ hj] using hG i j
    · rw [prod_ite, prod_const_one, one_mul, prod_const]
      refine pow_le_pow_of_le_one hε0 hε1 ?_
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ]
      omega
  · -- More than `r` columns come from `Z`, so the determinant vanishes.
    rw [det_eq_zero_of_rank_map_le_of_col_eq hf hZ (c · = 0) (by omega) fun j hj ↦ by
      ext i; simp [hj], map_zero]
    exact pow_nonneg hε0 _

/-- **Divisibility form.** Let `R` embed into a domain `K` by `f`. If the image of `Z` in `K` has
rank at most `r` and `d` divides every entry of `G`, then `d ^ (card m - r) ∣ det (Z + G)`. -/
theorem pow_dvd_det_add_of_rank_map_le {K : Type*} [CommRing K] [IsDomain K] {f : R →+* K}
    (hf : Function.Injective f) {d : R} {Z G : Matrix m m R} {r : ℕ}
    (hZ : (Z.map f).rank ≤ r) (hG : ∀ i j, d ∣ G i j) :
    d ^ (Fintype.card m - r) ∣ (Z + G).det := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  exact det_add_mem_pow_of_rank_map_le hf hZ fun i j ↦ Ideal.mem_span_singleton.2 (hG i j)

/-- **Divisible minors, integral form.** Let `Z` and `G` be square matrices of size `s` over a
domain `K` with entries in the image of `ℤ`, every entry of `G` an integer multiple of the integer
`d`. If `Z` has rank at most `r`, then `det (Z + G)` lies in `d ^ (s - r) ℤ`. -/
theorem exists_det_add_eq_pow_mul_of_rank_le {K : Type*} [CommRing K] [IsDomain K] {d : ℤ}
    {r : ℕ} {Z G : Matrix m m K} (hZ : Z.rank ≤ r) (hZi : ∀ i j, ∃ k : ℤ, Z i j = k)
    (hG : ∀ i j, ∃ k : ℤ, G i j = d * k) :
    ∃ l : ℤ, (Z + G).det = (d : K) ^ (Fintype.card m - r) * l := by
  choose kZ hkZ using hZi
  choose kG hkG using hG
  -- Work in the image `S` of `ℤ` in `K`, through `φ : ℤ →+* S`.
  let S := (Int.castRingHom K).range
  let φ : ℤ →+* S := (Int.castRingHom K).rangeRestrict
  have hφ (k : ℤ) : (φ k : K) = k := by simp [φ]
  have hZS : S.subtype.mapMatrix (of fun i j ↦ φ (kZ i j)) = Z := by
    ext i j
    simp [hkZ]
  have hGS : S.subtype.mapMatrix (of fun i j ↦ φ (d * kG i j)) = G := by
    ext i j
    simp [hkG]
  obtain ⟨x, hx⟩ := pow_dvd_det_add_of_rank_map_le (f := S.subtype) Subtype.val_injective
    (r := r) (by rwa [← RingHom.mapMatrix_apply, hZS]) (d := φ d)
    (G := of fun i j ↦ φ (d * kG i j)) fun i j ↦ by simp
  obtain ⟨l, rfl⟩ := RingHom.rangeRestrict_surjective _ x
  refine ⟨l, ?_⟩
  have hdet := congrArg S.subtype hx
  rw [RingHom.map_det, map_add, hZS, hGS] at hdet
  simpa [hφ] using hdet

/-- **Divisible minors.** Let `p` be an integer, nonzero in the field `K`, and `Z` and `G` square
matrices over `K` of size `s`. If the entries of `Z` lie in `p ^ (-b) ℤ`, the rank of `Z` is at
most `r` and the entries of `G` lie in `p ^ q ℤ`, then `det (Z + G)` lies in
`p ^ (q (s - r) - b r) ℤ`. -/
theorem exists_det_add_eq_zpow_mul_of_rank_le {K : Type*} [Field K] {p : ℤ} (hp : (p : K) ≠ 0)
    {b q r : ℕ} {Z G : Matrix m m K} (hZ : Z.rank ≤ r)
    (hZp : ∀ i j, ∃ k : ℤ, Z i j = k / (p : K) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : K) ^ q * k) :
    ∃ l : ℤ, (Z + G).det = (p : K) ^ ((q : ℤ) * (Fintype.card m - r) - b * r) * l := by
  have hpb : (p : K) ^ b ≠ 0 := pow_ne_zero _ hp
  -- Scaling by `p ^ b` makes `Z` integral and `G` divisible by `p ^ (b + q)`.
  have hrank : ((p : K) ^ b • Z).rank ≤ r :=
    (rank_smul_of_mem_nonZeroDivisors Z (mem_nonZeroDivisors_of_ne_zero hpb)).trans_le hZ
  obtain ⟨l, hl⟩ := exists_det_add_eq_pow_mul_of_rank_le (d := p ^ (b + q))
    (G := (p : K) ^ b • G) hrank
    (fun i j ↦ by
      obtain ⟨k, hk⟩ := hZp i j
      exact ⟨k, by simp [hk, mul_div_cancel₀ _ hpb]⟩)
    (fun i j ↦ by
      obtain ⟨k, hk⟩ := hG i j
      exact ⟨k, by rw [Matrix.smul_apply, hk, smul_eq_mul]; push_cast; ring⟩)
  rw [← smul_add, det_smul] at hl
  -- Now `p ^ (b s) det (Z + G) = p ^ ((b + q) (s - r)) l`; compare the exponents.
  have hpow : ((p : K) ^ b) ^ Fintype.card m * (p : K) ^ ((q : ℤ) * (Fintype.card m - r) - b * r) *
      ((p : K) ^ (b + q)) ^ (r - Fintype.card m) =
        ((p : K) ^ (b + q)) ^ (Fintype.card m - r) := by
    have h : ((Fintype.card m - r : ℕ) : ℤ) - (r - Fintype.card m : ℕ) = Fintype.card m - r := by
      omega
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp]
    congr 1
    push_cast
    linear_combination -(b + q : ℤ) * h
  refine ⟨(p ^ (b + q)) ^ (r - Fintype.card m) * l,
    mul_left_cancel₀ (pow_ne_zero (Fintype.card m) hpb) ?_⟩
  push_cast at hl ⊢
  linear_combination hl - (l : K) * hpow

/-- **Nonzero divisible minors.** Over an ordered field, if `det (Z + G)` is nonzero, with `Z` and
`G` as in `Matrix.exists_det_add_eq_zpow_mul_of_rank_le`, then
`p ^ (q (s - r) - b r) ≤ |det (Z + G)|`. -/
theorem zpow_le_abs_det_add_of_rank_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : ℤ} (hp : (p : K) ≠ 0) {b q r : ℕ} {Z G : Matrix m m K}
    (hZ : Z.rank ≤ r) (hZp : ∀ i j, ∃ k : ℤ, Z i j = k / (p : K) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (p : K) ^ q * k) (hdet : (Z + G).det ≠ 0) :
    (p : K) ^ ((q : ℤ) * (Fintype.card m - r) - b * r) ≤ |(Z + G).det| := by
  obtain ⟨l, hl⟩ := exists_det_add_eq_zpow_mul_of_rank_le hp hZ hZp hG
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hdet (by simpa using hl)
  rw [hl, abs_mul]
  exact (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hl0))

/-- If every row of a square matrix `N` lies in the row span of a matrix `M`, then any common
divisor `x` of the full-column minors `(M.submatrix f id).det` divides `N.det`. -/
theorem dvd_det_of_forall_row_mem_span {M : Matrix n m R} {N : Matrix m m R} {x : R}
    (h_minor : ∀ f : m → n, x ∣ (M.submatrix f id).det)
    (h_row : ∀ i : m, N.row i ∈ Submodule.span R (Set.range M.row)) : x ∣ N.det := by
  rw [← Ideal.mem_span_singleton]
  have h := TauCeti.det_mem_of_mem_span (I := Ideal.span {x})
    (fun j : m ↦ LinearMap.proj (R := R) j) h_row fun w hw ↦ by
      choose f hf using hw
      have hM : (Matrix.of fun i j ↦ w i j) = M.submatrix f id := by
        ext i j
        exact congrFun (hf i).symm j
      simpa [hM, Ideal.mem_span_singleton] using h_minor f
  have hN : (Matrix.of fun i j ↦ N i j) = N := by ext i j; simp
  simpa [hN] using h

end Matrix
