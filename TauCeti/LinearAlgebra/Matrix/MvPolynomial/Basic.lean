/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Support
import TauCeti.LinearAlgebra.Matrix.Defs

/-!
# Determinants of matrices of multivariate polynomials

Let `A` be a square matrix with entries in `MvPolynomial σ R` whose `l`-th column has partial
degree at most `e l` in the variable `Xᵢ`. Every term of the Leibniz expansion of `det A` is, up
to sign, a product containing exactly one entry from each column, so `det A` has partial degree
at most `∑ l, e l` in `Xᵢ`.

The minors of a matrix `Z`, and of its powers, are polynomials in the entries of `Z`: they are
the values at `Z` of the corresponding minors of the generic matrix `Matrix.mvPolynomialX`.

The generic determinant of an `n × n` matrix is homogeneous of degree `n`: every term of its
Leibniz expansion is, up to sign, a product of `n` variables. Over a nontrivial ring it is nonzero,
so its total degree is exactly `n`, and so is that of `det - 1`, which is therefore nonzero for
`n ≠ 0`.

The generic determinant is a non-zero-divisor over every commutative ring.
Translating the generic matrix by the identity and embedding into power series
reduces this to its constant coefficient being one.

Order the variables `X (i, j)` of the generic matrix row by row, by renaming them along `toLex`
to the lexicographically ordered pairs `m ×ₗ n`, and use the lexicographic monomial order
`MonomialOrder.lex`, for which `X (0, 0)` is the largest variable, followed by `X (0, 1)`. Every
minor on sorted rows `r` and sorted columns `c` then has its main diagonal `∏ i, X (r i, c i)` as
leading term, with coefficient one: in the Leibniz expansion, a permutation other than the
identity first differs from the diagonal at some row `r j₀`, where it uses a column to the right
of `c j₀`, so the diagonal exponent is lexicographically larger. Thus this order is a diagonal
term order on the generic matrix. Leading terms of minors are the input to Gröbner and SAGBI
bases of determinantal and flag-minor algebras. For finite index types such as `Fin p` and
`Fin q`, the hypothesis `WellFoundedGT (m ×ₗ n)` is found by instance search.

## Main results

* `Matrix.degreeOf_det_le_sum`: the partial degree of a determinant is bounded by
  the sum of the column-wise partial-degree bounds.
* `Matrix.isWeightedHomogeneous_det`: if the weighted degree of each entry is the sum of a
  row and a column weight, the determinant has degree the sum of all row and column weights.
* `Matrix.isHomogeneous_det`: the determinant of a matrix with entries homogeneous of degree `k`
  is homogeneous of degree `Fintype.card n * k`.
* `Matrix.isHomogeneous_det_mvPolynomialX`, `Matrix.totalDegree_det_mvPolynomialX` and
  `Matrix.totalDegree_det_mvPolynomialX_sub_one`: the generic determinant is homogeneous of
  degree `Fintype.card n`, and over a nontrivial ring both it and `det - 1` have total degree
  `Fintype.card n`.
* `Matrix.det_mvPolynomialX_sub_one_ne_zero`: over a nontrivial ring, `det - 1` of the generic
  matrix is nonzero for `n` nonempty.
* `Matrix.aeval_det_submatrix_mvPolynomialX` and `Matrix.aeval_det_submatrix_pow_mvPolynomialX`:
  the minors of a matrix `Z`, and of `Z ^ j`, are evaluations of minors of the generic matrix.
* `Matrix.eval_map_det_mvPolynomialX_pow`: the value of a power of the generic determinant at the
  image of a matrix under a ring homomorphism.
* `Matrix.eval_mvPolynomialX_pow_apply`: the entries of `Z ^ k` are evaluations of the entries
  of the `k`-th power of the generic matrix.
* `Matrix.det_mvPolynomialX_mem_nonZeroDivisors`: the generic determinant is regular.
* `Matrix.map_rename_sigmaMk_submatrix_mvPolynomialX`: renaming a submatrix of `mvPolynomialX`
  into the `τ`-th place of a multi-place polynomial ring yields the matrix of entries
  `X ⟨τ, r i, c j⟩`.
* `AlgHom.map_det_map_C_mul`: applying an `R`-algebra homomorphism `φ : MvPolynomial σ R →ₐ[R] S`
  to `det (ξ.map C * Y)` yields `det (ξ.map (algebraMap R S) * Y.map φ)`.
* `Matrix.aeval_det_sum_X_smul_map_C`: the determinant of the generic linear combination
  `∑ k, X k • M k` of matrices evaluates at `c` to `det (∑ k, c k • M k)`.
* `Matrix.det_submatrix_mvPolynomialX_eq_sum_monomial`: the monomial expansion of a generic minor.
  For the full determinant, each support exponent comes from a column permutation, so the support
  has at most factorial size.
* `Matrix.degree_rename_toLex_det_submatrix_mvPolynomialX`,
  `Matrix.monic_rename_toLex_det_submatrix_mvPolynomialX` and
  `Matrix.leadingTerm_rename_toLex_det_submatrix_mvPolynomialX`: for the row-major
  lexicographic order, a minor of the generic matrix on sorted rows and columns is monic with
  leading term the product of its diagonal entries.

## References

* E. Miller, B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics
  227, Springer, 2005, Chapter 14 (diagonal term orders and leading terms of minors).
-/

public section

namespace Matrix

open MvPolynomial Finset

section Degree

variable {R σ n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- If the `l`-th column of a matrix `A` of multivariate polynomials has partial degree at most
`e l` in `Xᵢ`, then `det A` has partial degree at most `∑ l, e l` in `Xᵢ`. -/
theorem degreeOf_det_le_sum (A : Matrix n n (MvPolynomial σ R)) (i : σ) (e : n → ℕ)
    (hA : ∀ k l, (A k l).degreeOf i ≤ e l) :
    A.det.degreeOf i ≤ ∑ l, e l := by
  rw [det_apply]
  refine (degreeOf_sum_le i univ _).trans (Finset.sup_le fun p _ ↦ ?_)
  calc
    (Equiv.Perm.sign p • ∏ l, A (p l) l).degreeOf i =
        (∏ l, A (p l) l).degreeOf i := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp
      · rw [hp, one_smul]
      · rw [hp, Units.neg_smul, one_smul, degreeOf_neg]
    _ ≤ ∑ l, (A (p l) l).degreeOf i := degreeOf_prod_le i univ _
    _ ≤ ∑ l, e l := Finset.sum_le_sum fun l _ ↦ hA (p l) l

/-- If entry `(i, j)` has weighted degree `s i + t j`, the determinant is weighted homogeneous
of degree the sum of all row and column weights. -/
theorem isWeightedHomogeneous_det {M : Type*} [AddCommMonoid M]
    (A : Matrix n n (MvPolynomial σ R)) {w : σ → M} (s t : n → M)
    (hA : ∀ i j, (A i j).IsWeightedHomogeneous w (s i + t j)) :
    A.det.IsWeightedHomogeneous w ((∑ i, s i) + ∑ j, t j) := by
  rw [det_apply']
  apply IsWeightedHomogeneous.sum
  intro p _
  have hp := IsWeightedHomogeneous.prod Finset.univ (fun j ↦ A (p j) j)
    (fun j ↦ s (p j) + t j) (fun j _ ↦ hA (p j) j)
  rw [Finset.sum_add_distrib, Equiv.sum_comp p s] at hp
  simpa using hp.C_mul ((Equiv.Perm.sign p : ℤ) : R)

/-- The determinant of a matrix with entries homogeneous of degree `k` is homogeneous of
degree `Fintype.card n * k`. -/
theorem isHomogeneous_det {k : ℕ} (M : Matrix n n (MvPolynomial σ R))
    (hM : ∀ i j, (M i j).IsHomogeneous k) :
    M.det.IsHomogeneous (Fintype.card n * k) := by
  simpa [IsHomogeneous] using M.isWeightedHomogeneous_det (w := 1) (fun _ ↦ 0) (fun _ ↦ k)
    (by simpa [IsHomogeneous] using hM)

/-- The generic determinant of an `n × n` matrix is homogeneous of degree `Fintype.card n`. -/
theorem isHomogeneous_det_mvPolynomialX :
    (mvPolynomialX n n R).det.IsHomogeneous (Fintype.card n) := by
  simpa using isHomogeneous_det (mvPolynomialX n n R) (k := 1) fun i j ↦ isHomogeneous_X R (i, j)

/-- Over a nontrivial ring, the generic determinant of an `n × n` matrix has total degree
`Fintype.card n`. -/
theorem totalDegree_det_mvPolynomialX [Nontrivial R] :
    (mvPolynomialX n n R).det.totalDegree = Fintype.card n :=
  isHomogeneous_det_mvPolynomialX.totalDegree (det_mvPolynomialX_ne_zero (m := n) (R := R))

/-- Over a nontrivial ring, the polynomial `det - 1` of the generic `n × n` matrix has total degree
`Fintype.card n`. For empty `n` this polynomial is `0`. -/
theorem totalDegree_det_mvPolynomialX_sub_one [Nontrivial R] :
    ((mvPolynomialX n n R).det - 1).totalDegree = Fintype.card n := by
  cases isEmpty_or_nonempty n
  · simp
  have hn : 0 < Fintype.card n := Fintype.card_pos
  rw [sub_eq_add_neg, ← C_1, ← map_neg C, totalDegree_add_eq_left_of_totalDegree_lt
    (by rw [totalDegree_C, totalDegree_det_mvPolynomialX]; omega), totalDegree_det_mvPolynomialX]

/-- Over a nontrivial ring, for a nonempty index type `n`, the polynomial `det - 1` of the generic
`n × n` matrix is nonzero. -/
theorem det_mvPolynomialX_sub_one_ne_zero [Nontrivial R] (hn : Fintype.card n ≠ 0) :
    (mvPolynomialX n n R).det - 1 ≠ 0 := fun h ↦
  hn <| by rw [← totalDegree_det_mvPolynomialX_sub_one (R := R), h, totalDegree_zero]

/-- The generic determinant is a non-zero-divisor over every commutative ring,
including the zero ring and matrices of size zero. -/
theorem det_mvPolynomialX_mem_nonZeroDivisors :
    (mvPolynomialX n n R).det ∈ nonZeroDivisors (MvPolynomial (n × n) R) := by
  let t : MvPolynomial (n × n) R →ₐ[R] MvPolynomial (n × n) R :=
    aeval fun ij => X ij + C ((1 : Matrix n n R) ij.1 ij.2)
  let u : MvPolynomial (n × n) R →ₐ[R] MvPolynomial (n × n) R :=
    aeval fun ij => X ij - C ((1 : Matrix n n R) ij.1 ij.2)
  have hut : u.comp t = AlgHom.id R _ := by
    ext ij
    simp [t, u]
  have hleft : Function.LeftInverse u t := fun p => DFunLike.congr_fun hut p
  have ht : Function.Injective t := hleft.injective
  let f : MvPolynomial (n × n) R →+* MvPowerSeries (n × n) R :=
    MvPolynomial.coeToMvPowerSeries.ringHom.comp t.toRingHom
  have hf : Function.Injective f := (MvPolynomial.coe_injective _ _).comp ht
  apply mem_nonZeroDivisors_of_injective hf
  apply MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff
  have hm : (MvPowerSeries.constantCoeff.comp f).mapMatrix (mvPolynomialX n n R) = 1 := by
    ext i j
    simp [f, t]
  -- Bundle the constant-coefficient evaluation so map_det applies to the ring homomorphism.
  change (MvPowerSeries.constantCoeff.comp f) (mvPolynomialX n n R).det ∈ _
  rw [RingHom.map_det, hm, det_one]
  exact one_mem _

end Degree

section Minors

variable {R S m n l : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype l] [DecidableEq l]

/-- The minors of a matrix `Z` are the values at the entries of `Z` of the corresponding minors
of the generic matrix `Matrix.mvPolynomialX`. -/
theorem aeval_det_submatrix_mvPolynomialX (Z : Matrix m n S) (r : l → m) (c : l → n) :
    aeval (Function.uncurry Z) ((mvPolynomialX m n R).submatrix r c).det =
      (Z.submatrix r c).det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map]
  congr 2
  ext i j
  rw [map_apply, mvPolynomialX_apply, aeval_X]
  exact Function.uncurry_apply_pair (f := Z) i j

/-- The minors of the `j`-th power of a matrix `Z` are the values at the entries of `Z` of the
corresponding minors of the `j`-th power of the generic matrix `Matrix.mvPolynomialX`. -/
theorem aeval_det_submatrix_pow_mvPolynomialX [Fintype n] [DecidableEq n] (Z : Matrix n n S)
    (j : ℕ) (r c : l → n) :
    aeval (Function.uncurry Z) ((mvPolynomialX n n R ^ j).submatrix r c).det =
      ((Z ^ j).submatrix r c).det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map, ← AlgHom.mapMatrix_apply,
    map_pow]
  exact congrArg (fun A : Matrix n n S ↦ ((A ^ j).submatrix r c).det)
    (mvPolynomialX_mapMatrix_aeval R Z)

omit [Algebra R S] in
/-- The value of a power of the generic determinant over `S` at the image of a matrix `Z` over `R`
under a ring homomorphism `f : R →+* S` is the image of the power of `det Z`. -/
theorem eval_map_det_mvPolynomialX_pow (f : R →+* S) (Z : Matrix l l R) (d : ℕ) :
    eval (fun i ↦ f (Z i.1 i.2)) ((mvPolynomialX l l S).det ^ d) = f (Z.det ^ d) := by
  have h : (of fun i j ↦ f (Z i j)) = f.mapMatrix Z := by
    ext i j
    rw [of_apply, RingHom.mapMatrix_apply, map_apply]
  rw [map_pow, eval_det_mvPolynomialX, h, ← RingHom.map_det, map_pow]

end Minors

/-- Evaluating the entries of a power of the generic matrix `Matrix.mvPolynomialX n n R` at a
matrix `Z` gives the entries of the same power of `Z`. -/
@[simp]
theorem eval_mvPolynomialX_pow_apply {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (Z : Matrix n n R) (k : ℕ) (a b : n) :
    eval (fun p ↦ Z p.1 p.2) ((mvPolynomialX n n R ^ k) a b) = (Z ^ k) a b := by
  rw [← map_apply (f := eval _), ← RingHom.mapMatrix_apply, map_pow,
    mvPolynomialX_mapMatrix_eval]

section Leibniz

variable {R m n ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]

/-- The determinant of a square submatrix of the generic matrix is a sum of signed monomials.
For each column permutation, the exponent vector counts the selected variables, including
multiplicities when the row or column selection repeats an index. -/
theorem det_submatrix_mvPolynomialX_eq_sum_monomial (r : ι → m) (c : ι → n) :
    ((mvPolynomialX m n R).submatrix r c).det =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) •
        monomial (∑ i, Finsupp.single (r i, c (σ i)) 1) (1 : R)) := by
  rw [← det_transpose, det_apply]
  simp only [transpose_apply, submatrix_apply, mvPolynomialX_apply, Units.smul_def,
    monomial_sum_one, X]

/-- Every exponent in the support of the generic determinant is supplied by a permutation
of the columns. -/
theorem exists_perm_of_mem_support_det_mvPolynomialX {a : (ι × ι) →₀ ℕ}
    (ha : a ∈ (mvPolynomialX ι ι R).det.support) :
    ∃ σ : Equiv.Perm ι, a = ∑ i, Finsupp.single (i, σ i) 1 := by
  classical
  rw [← submatrix_id_id (mvPolynomialX ι ι R), det_submatrix_mvPolynomialX_eq_sum_monomial] at ha
  simp_rw [id_eq, smul_monomial] at ha
  obtain ⟨σ, _, hσ⟩ := mem_image.mp
    (support_sum_monomial_subset univ
      (fun σ : Equiv.Perm ι ↦ ∑ i, Finsupp.single (i, σ i) 1)
      (fun σ ↦ (Equiv.Perm.sign σ : ℤ) • (1 : R)) ha)
  exact ⟨σ, hσ.symm⟩

/-- The generic determinant has at most one support monomial per column permutation. -/
theorem card_support_det_mvPolynomialX_le :
    (mvPolynomialX ι ι R).det.support.card ≤ (Fintype.card ι).factorial := by
  rw [← submatrix_id_id (mvPolynomialX ι ι R), det_submatrix_mvPolynomialX_eq_sum_monomial]
  simp_rw [smul_monomial]
  exact (card_support_sum_monomial_le _ _ _).trans_eq (by simp [Fintype.card_perm])

end Leibniz

section LeadingTerm

open MonomialOrder

variable {R m n ι : Type*} [CommRing R] [LinearOrder ι] [Fintype ι]

/-- The Leibniz expansion of a minor of the generic matrix, with its variables indexed by the
lexicographically ordered pairs: the term of `σ` is the monomial `∏ i, X (r i, c (σ i))`. -/
private theorem rename_toLex_det_submatrix_mvPolynomialX (r : ι → m) (c : ι → n) :
    rename toLex ((mvPolynomialX m n R).submatrix r c).det =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) •
        monomial (∑ i, Finsupp.single (toLex (r i, c (σ i))) 1) (1 : R)) := by
  rw [det_submatrix_mvPolynomialX_eq_sum_monomial, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [rename_monomial, Finsupp.mapDomain_finsetSum]

variable [LinearOrder m] [LinearOrder n]

/-- For sorted rows `r` and columns `c`, the exponent of the main diagonal is lexicographically
larger than the exponent of the term of any other permutation in the Leibniz expansion. -/
private theorem toLex_sum_single_lt {r : ι → m} {c : ι → n} (hr : StrictMono r)
    (hc : StrictMono c) {σ : Equiv.Perm ι} (hσ : σ ≠ 1) :
    toLex (∑ i, Finsupp.single (toLex (r i, c (σ i))) 1) <
      toLex (∑ i, Finsupp.single (toLex (r i, c i)) 1) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
    by_contra! h
    exact hσ (Equiv.ext h)
  -- Let `j₀` be the first index moved by `σ`. It is sent to a larger index.
  set s := Finset.univ.filter fun j ↦ σ j ≠ j
  have hs : s.Nonempty := ⟨j, by simp [s, hj]⟩
  let j₀ := s.min' hs
  have hj₀ : σ j₀ ≠ j₀ := by simpa [s] using s.min'_mem hs
  have hfix : ∀ i < j₀, σ i = i := fun i hi ↦ by
    by_contra h
    exact (s.min'_le i (by simp [s, h])).not_gt hi
  have hlt : j₀ < σ j₀ :=
    lt_of_le_of_ne (not_lt.1 fun h ↦ hj₀ (σ.injective (hfix _ h))) hj₀.symm
  -- From row `j₀` on, both monomials only involve variables at least `(r j₀, c j₀)`.
  have hge : ∀ i, j₀ ≤ i → toLex (r j₀, c j₀) ≤ toLex (r i, c (σ i)) ∧
      toLex (r j₀, c j₀) ≤ toLex (r i, c i) := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · simp [Prod.Lex.toLex_le_toLex, (hc hlt).le]
    · simp [Prod.Lex.toLex_le_toLex, hr hi]
  rw [Finsupp.Lex.lt_iff]
  refine ⟨toLex (r j₀, c j₀), fun w hw ↦ ?_, ?_⟩
  · simp only [ofLex_toLex, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i < j₀
    · rw [hfix i hi]
    · obtain ⟨h₁, h₂⟩ := hge i (not_lt.1 hi)
      rw [Finsupp.single_eq_of_ne (hw.trans_le h₁).ne, Finsupp.single_eq_of_ne (hw.trans_le h₂).ne]
  · simp only [ofLex_toLex, sum_apply]
    -- The variable `(r j₀, c j₀)` occurs on the diagonal but not in the term of `σ`.
    rw [Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne fun h ↦ ?_]
    · exact (Finset.single_le_sum (f := fun i ↦ Finsupp.single (toLex (r i, c i)) 1 _)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans_lt' (by simp)
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (toLex.injective h)
      obtain rfl := hr.injective h₁
      exact hj₀ (hc.injective h₂.symm)

/-- The diagonal monomial occurs with coefficient one in a minor on sorted rows and columns. -/
private theorem coeff_rename_toLex_det_submatrix_mvPolynomialX {r : ι → m} {c : ι → n}
    (hr : StrictMono r) (hc : StrictMono c) :
    (rename toLex ((mvPolynomialX m n R).submatrix r c).det).coeff
      (∑ i, Finsupp.single (toLex (r i, c i)) 1) = 1 := by
  classical
  rw [rename_toLex_det_submatrix_mvPolynomialX, coeff_sum, Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    have h : ∑ i, Finsupp.single (toLex (r i, c (σ i))) 1 ≠
        ∑ i, Finsupp.single (toLex (r i, c i)) 1 :=
      fun h ↦ (toLex_sum_single_lt hr hc hσ).ne (congrArg toLex h)
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
    simp [h.symm]
  · simp

variable [WellFoundedGT (m ×ₗ n)]

/-- Every monomial of a minor on sorted rows and columns is at most the diagonal monomial. -/
private theorem le_of_mem_support_rename_toLex_det_submatrix_mvPolynomialX {r : ι → m}
    {c : ι → n} (hr : StrictMono r) (hc : StrictMono c) {a : m ×ₗ n →₀ ℕ}
    (ha : a ∈ (rename toLex ((mvPolynomialX m n R).submatrix r c).det).support) :
    a ≼[lex] ∑ i, Finsupp.single (toLex (r i, c i)) 1 := by
  classical
  rw [mem_support_iff, rename_toLex_det_submatrix_mvPolynomialX, coeff_sum] at ha
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_monomial] at hσ
  obtain rfl : ∑ i, Finsupp.single (toLex (r i, c (σ i))) 1 = a := by
    by_contra h
    simp [Ne.symm h] at hσ
  rw [lex_le_iff]
  rcases eq_or_ne σ 1 with rfl | hσ₁
  · simp
  · exact (toLex_sum_single_lt hr hc hσ₁).le

/-- For the lexicographic order on the variables `X (i, j)` ordered row by row, a minor of the
generic matrix on sorted rows `r` and sorted columns `c` has the main diagonal
`∏ i, X (r i, c i)` as its leading monomial. -/
@[simp]
theorem degree_rename_toLex_det_submatrix_mvPolynomialX [Nontrivial R] {r : ι → m}
    {c : ι → n} (hr : StrictMono r) (hc : StrictMono c) :
    lex.degree (rename toLex ((mvPolynomialX m n R).submatrix r c).det) =
      ∑ i, Finsupp.single (toLex (r i, c i)) 1 :=
  lex.toSyn.injective <| le_antisymm
    (lex.degree_le_iff.2 fun _ ↦ le_of_mem_support_rename_toLex_det_submatrix_mvPolynomialX hr hc)
    (lex.le_degree <| by
      rw [mem_support_iff, coeff_rename_toLex_det_submatrix_mvPolynomialX hr hc]
      exact one_ne_zero)

/-- For the lexicographic order on the variables `X (i, j)` ordered row by row, a minor of the
generic matrix on sorted rows and sorted columns is monic. -/
@[simp]
theorem monic_rename_toLex_det_submatrix_mvPolynomialX {r : ι → m} {c : ι → n}
    (hr : StrictMono r) (hc : StrictMono c) :
    lex.Monic (rename toLex ((mvPolynomialX m n R).submatrix r c).det) := by
  nontriviality R
  rw [Monic, leadingCoeff, degree_rename_toLex_det_submatrix_mvPolynomialX hr hc,
    coeff_rename_toLex_det_submatrix_mvPolynomialX hr hc]

/-- For the lexicographic order on the variables `X (i, j)` ordered row by row, the leading term
of a minor of the generic matrix on sorted rows `r` and sorted columns `c` is the product
`∏ i, X (r i, c i)` of its diagonal entries. -/
@[simp]
theorem leadingTerm_rename_toLex_det_submatrix_mvPolynomialX {r : ι → m} {c : ι → n}
    (hr : StrictMono r) (hc : StrictMono c) :
    lex.leadingTerm (rename toLex ((mvPolynomialX m n R).submatrix r c).det) =
      ∏ i, X (toLex (r i, c i)) := by
  nontriviality R
  rw [leadingTerm, degree_rename_toLex_det_submatrix_mvPolynomialX hr hc,
    (monic_rename_toLex_det_submatrix_mvPolynomialX hr hc).leadingCoeff_eq_one, monomial_sum_one]
  simp [X]

end LeadingTerm

/-- Renaming a submatrix of the generic matrix `mvPolynomialX (m τ) (n τ) R` into the `τ`-th place
of a multi-place polynomial ring gives the matrix with entries `X ⟨τ, r i, c j⟩`. -/
@[simp]
theorem map_rename_sigmaMk_submatrix_mvPolynomialX {R Φ : Type*} [CommSemiring R]
    {m n : Φ → Type*} {k l : Type*} {τ : Φ} (r : l → m τ) (c : k → n τ) :
    ((mvPolynomialX (m τ) (n τ) R).submatrix r c).map
        (rename (Sigma.mk (β := fun τ ↦ m τ × n τ) τ)) =
      Matrix.of fun i j ↦ (X ⟨τ, r i, c j⟩ : MvPolynomial (Σ τ, m τ × n τ) R) := by
  ext i j
  simp [mvPolynomialX_apply]

/-- The determinant of the generic linear combination `∑ k, X k • M k` of a finite family of square
matrices over `R` evaluates at a family `c` in an `R`-algebra `S` to `det (∑ k, c k • M k)`. -/
@[simp]
theorem aeval_det_sum_X_smul_map_C {R S κ n : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype κ] [Fintype n] [DecidableEq n] (M : κ → Matrix n n R) (c : κ → S) :
    aeval c (∑ k, (X k : MvPolynomial κ R) • (M k).map C).det =
      (∑ k, c k • (M k).map (algebraMap R S)).det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_sum_smul]
  simp [Function.comp_def]

end Matrix

/-- Applying an `R`-algebra homomorphism `φ : MvPolynomial σ R →ₐ[R] S` to the determinant of
`ξ.map C * Y` yields the determinant of `ξ.map (algebraMap R S) * Y.map φ`. -/
@[simp]
theorem AlgHom.map_det_map_C_mul {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (φ : MvPolynomial σ R →ₐ[R] S) (ξ : Matrix p m R) (Y : Matrix m p (MvPolynomial σ R)) :
    φ (ξ.map MvPolynomial.C * Y).det = (ξ.map (algebraMap R S) * Y.map φ).det := by
  rw [AlgHom.map_det]
  congr 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map]
  congr 1
  ext i j
  simp
