/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Basic
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Rank
import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Valuation
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Elementary divisors over the valuation ring of an absolute value

Let `v` be a nonarchimedean absolute value on a field `K`, with valuation ring
`O_v = {x | v x ≤ 1}` (`AbsoluteValue.valuationSubring`). Every `m × n` matrix `M` over `K` factors
as `M = U * D * V` with `U ∈ GL_m(O_v)`, `V ∈ GL_n(O_v)` and `D` rectangular diagonal, whose
diagonal entries `d₀, d₁, …` (`Matrix.rectDiag`) have decreasing absolute values
`v d₀ ≥ v d₁ ≥ ⋯`. These are the elementary divisors of `M` over `O_v`, up to units of `O_v`.

For every such factorization:

* the product `v d₀ ⋯ v dₖ₋₁` is the largest absolute value of a `k × k` minor of `M`, taken over
  all choices of `k` rows and `k` columns, not only the principal ones; in particular `v d₀` is the
  largest absolute value of an entry of `M`, and the absolute values of the elementary divisors are
  determined by `M`;
* exactly the first `rank M` diagonal entries are nonzero;
* if every entry of `M - Z` has absolute value at most `ε ≥ 0`, then at most `rank Z` of the
  diagonal entries have absolute value larger than `ε`.

The existence comes from the Smith normal form over `O_v`
(`Matrix.exists_isRectDiag_smith_normal_form_of_preValuationRing`), applied to `M` with its
denominators cleared; the divisibility chain of its diagonal is the ordering of the absolute values.
The minors are compared through divisibility in `O_v`, where a minor dividing all the others exists
because divisibility is total. The perturbation bound is the bound for `D` itself
(`Matrix.IsRectDiag.card_lt_abv_rectDiag_le_rank_of_abv_sub_le`), transported along `U⁻¹ · V⁻¹`,
and the count of the nonzero entries is `Matrix.IsRectDiag.rectDiag_ne_zero_iff_lt_rank`, which
holds for every such factorization over an integral domain. The absolute value may take values in
any linearly ordered semifield.

## Main results

* `Matrix.exists_isRectDiag_eq_mul_mul_of_isNonarchimedean`: the factorization `M = U * D * V`.
* `Matrix.abv_map_valuationSubring_subtype_apply_le_one`: the matrices `U` and `V` have entries of
  absolute value at most `1`.
* `Matrix.abv_det_submatrix_le_prod_abv_rectDiag`,
  `Matrix.exists_abv_det_submatrix_eq_prod_abv_rectDiag`: `v d₀ ⋯ v dₖ₋₁` is the largest absolute
  value of a `k × k` minor of `M`. The upper bound holds for all matrices `U` and `V` over `O_v`,
  invertible or not.
* `Matrix.rectDiag_ne_zero_iff_lt_rank_of_isNonarchimedean`: the nonzero diagonal entries are the
  first `rank M`.
* `Matrix.card_lt_abv_rectDiag_le_rank`: the perturbation bound. More generally,
  `Matrix.card_lt_abv_rectDiag_le_rank_of_mul_mul_eq` and
  `Matrix.card_lt_abv_le_rank_of_mul_mul_eq_diagonal` bound the number of large diagonal entries of
  a rectangular diagonal or diagonal product `X * M * Y`, for all matrices `X` and `Y` over `O_v`.
* `Matrix.exists_rank_le_card_lt_abv`: the perturbation bound is attained.

## References

* N. Jacobson, *Basic Algebra I*, second edition, W. H. Freeman, 1985, §3.7, for invariant factors
  and the greatest common divisors of minors over a principal ideal domain.
-/

public section

open Finset

namespace Matrix

variable {K S : Type*} [Field K] [Semifield S] [LinearOrder S] [IsStrictOrderedRing S]
  {v : AbsoluteValue K S} {m n : ℕ}

variable (hv : IsNonarchimedean v)

/-- The entries of the image in `GL n K` of an invertible matrix over the valuation ring have
absolute value at most `1`. -/
theorem abv_map_valuationSubring_subtype_apply_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : GL ι (v.valuationSubring hv)) (i j : ι) :
    v ((GeneralLinearGroup.map (v.valuationSubring hv).subtype W).val i j) ≤ 1 := by
  rw [GeneralLinearGroup.map_apply]
  exact (v.mem_valuationSubring_iff hv).1 (W.val i j).property

/-- Clearing denominators: some nonzero multiple `c • M` of a matrix over `K`, with `c` in the
valuation ring, is the image of a matrix over the valuation ring. -/
private theorem exists_map_subtype_eq_smul {ι κ : Type*} [Finite ι] [Finite κ] (M : Matrix ι κ K) :
    ∃ (c : v.valuationSubring hv) (A : Matrix ι κ (v.valuationSubring hv)),
      (c : K) ≠ 0 ∧ A.map (v.valuationSubring hv).subtype = (c : K) • M := by
  set O := v.valuationSubring hv
  obtain ⟨c, A, hA⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors O) M
  rw [← algebraMap_smul K, show algebraMap O K = O.subtype from RingHom.ext O.algebraMap_apply,
    O.subtype_apply] at hA
  exact ⟨c, A, by simp, hA⟩

/-- **Elementary divisors over the valuation ring of an absolute value.** For a nonarchimedean
absolute value `v` on `K`, every `m × n` matrix `M` over `K` is `U * D * V` with `U`, `V`
invertible over the valuation ring `O_v` and `D` rectangular diagonal with diagonal entries of
decreasing absolute value. -/
theorem exists_isRectDiag_eq_mul_mul_of_isNonarchimedean (M : Matrix (Fin m) (Fin n) K) :
    ∃ (U : GL (Fin m) (v.valuationSubring hv)) (D : Matrix (Fin m) (Fin n) K)
      (V : GL (Fin n) (v.valuationSubring hv)),
      D.IsRectDiag ∧ Antitone (fun i ↦ v (D.rectDiag i)) ∧
      M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
        (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val := by
  set O := v.valuationSubring hv
  obtain ⟨c, A, hc, hA⟩ := exists_map_subtype_eq_smul hv M
  obtain ⟨L, Q, D₀, hL, hQ, hD₀, hs, h⟩ := exists_isRectDiag_smith_normal_form_of_preValuationRing A
  set L' : GL (Fin m) O := GeneralLinearGroup.mk'' L hL
  set Q' : GL (Fin n) O := GeneralLinearGroup.mk'' Q hQ
  refine ⟨L'⁻¹, (c : K)⁻¹ • D₀.map O.subtype, Q'⁻¹, (hD₀.map (map_zero _)).smul _,
    fun i j hij ↦ ?_, ?_⟩
  · -- the divisibility chain orders the absolute values
    simp only [rectDiag_smul, rectDiag_map _ (map_zero _), Pi.smul_apply, Function.comp_apply,
      smul_eq_mul, map_mul]
    exact mul_le_mul_of_nonneg_left ((v.dvd_valuationSubring_iff hv).1 (hs hij)) (v.nonneg _)
  · have hA' : L'⁻¹.val * D₀ * Q'⁻¹.val = A :=
      (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq L' Q').2 h
    have hM : L'⁻¹.val.map O.subtype * D₀.map O.subtype * Q'⁻¹.val.map O.subtype = (c : K) • M := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hA', hA]
    simp only [GeneralLinearGroup.val_map_apply, Matrix.mul_smul, Matrix.smul_mul, hM,
      inv_smul_smul₀ hc]

variable {D : Matrix (Fin m) (Fin n) K}

/-- A factorization `M = U * D * V` with `U`, `V` over the valuation ring and `D` rectangular
diagonal of decreasing absolute values becomes, after clearing the denominators of `D` by `c`, a
factorization `c • M = U * D' * V` over the valuation ring whose diagonal entries form a
divisibility chain. -/
private theorem exists_smith_normal_form_of_eq_mul_mul {ι κ : Type*}
    {U : Matrix ι (Fin m) (v.valuationSubring hv)} {V : Matrix (Fin n) κ (v.valuationSubring hv)}
    {M : Matrix ι κ K} (hD : D.IsRectDiag) (hd : Antitone fun i ↦ v (D.rectDiag i))
    (h : M = U.map (v.valuationSubring hv).subtype * D * V.map (v.valuationSubring hv).subtype) :
    ∃ (c : v.valuationSubring hv) (D' : Matrix (Fin m) (Fin n) (v.valuationSubring hv)),
      (c : K) ≠ 0 ∧ D'.IsRectDiag ∧ (∀ ⦃i j : Fin m⦄, i ≤ j → D'.rectDiag i ∣ D'.rectDiag j) ∧
      (∀ i, (D'.rectDiag i : K) = c * D.rectDiag i) ∧
      (U * D' * V).map (v.valuationSubring hv).subtype = (c : K) • M := by
  set O := v.valuationSubring hv
  obtain ⟨c, D', hc, hD'⟩ := exists_map_subtype_eq_smul hv D
  have hdiag (i : Fin m) : (D'.rectDiag i : K) = c * D.rectDiag i := by
    have h := congrFun (rectDiag_map D' (f := O.subtype) (map_zero _)) i
    rw [hD', rectDiag_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  refine ⟨c, D', hc, fun i j hij ↦ ?_,
    fun i j hij ↦ (v.dvd_valuationSubring_iff hv).2 ?_, hdiag, ?_⟩
  · have := congrFun (congrFun hD' i) j
    rw [map_apply, Matrix.smul_apply, hD hij, smul_zero] at this
    exact Subtype.ext this
  · rw [hdiag, hdiag, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (hd hij) (v.nonneg _)
  · rw [Matrix.map_mul, Matrix.map_mul, hD', h, Matrix.mul_smul, Matrix.smul_mul]

/-- The absolute value of a minor of a matrix over the valuation ring that maps to `c • A`. -/
private theorem abv_det_submatrix_of_map_eq_smul {ι κ : Type*} {c : v.valuationSubring hv}
    {A' : Matrix ι κ (v.valuationSubring hv)} {A : Matrix ι κ K}
    (hA : A'.map (v.valuationSubring hv).subtype = (c : K) • A) {k : ℕ} (f : Fin k → ι)
    (g : Fin k → κ) :
    v ((A'.submatrix f g).det : K) = v (c : K) ^ k * v (A.submatrix f g).det := by
  rw [← ValuationSubring.subtype_apply, RingHom.map_det_submatrix, hA]
  simp [submatrix_smul]

/-- The absolute value of a product of diagonal entries of a matrix over the valuation ring whose
diagonal entries are those of `D` multiplied by `c`. -/
private theorem abv_prod_rectDiag_of_eq_mul {c : v.valuationSubring hv}
    {D' : Matrix (Fin m) (Fin n) (v.valuationSubring hv)}
    (hdiag : ∀ i, (D'.rectDiag i : K) = c * D.rectDiag i) {k : ℕ} (hkm : k ≤ m) :
    v ((∏ j : Fin k, D'.rectDiag (Fin.castLE hkm j) : v.valuationSubring hv) : K) =
      v (c : K) ^ k * ∏ j : Fin k, v (D.rectDiag (Fin.castLE hkm j)) := by
  rw [← ValuationSubring.subtype_apply, map_prod, map_prod]
  simp only [ValuationSubring.subtype_apply, hdiag, map_mul, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]

/-- **The minors are bounded by the leading elementary divisors.** If `M = U * D * V` with `U`, `V`
over the valuation ring, not necessarily invertible or square, and `D` rectangular diagonal with
diagonal entries of decreasing absolute value, then every `k × k` minor of `M` has absolute value at
most the product of the absolute values of the first `k` diagonal entries of `D`. -/
theorem abv_det_submatrix_le_prod_abv_rectDiag {ι κ : Type*}
    {U : Matrix ι (Fin m) (v.valuationSubring hv)} {V : Matrix (Fin n) κ (v.valuationSubring hv)}
    {M : Matrix ι κ K} (hD : D.IsRectDiag) (hd : Antitone fun i ↦ v (D.rectDiag i))
    (h : M = U.map (v.valuationSubring hv).subtype * D * V.map (v.valuationSubring hv).subtype)
    {k : ℕ} (hkm : k ≤ m) (f : Fin k → ι) (g : Fin k → κ) :
    v (M.submatrix f g).det ≤ ∏ j : Fin k, v (D.rectDiag (Fin.castLE hkm j)) := by
  obtain ⟨c, D', hc, hD', hs, hdiag, hA⟩ := exists_smith_normal_form_of_eq_mul_mul hv hD hd h
  have hdvd := (v.dvd_valuationSubring_iff hv).1
    (dvd_det_submatrix_mul_mul (hD'.prod_castLE_dvd_det_submatrix hs hkm) U V f g)
  rw [abv_det_submatrix_of_map_eq_smul hv hA, abv_prod_rectDiag_of_eq_mul hv hdiag] at hdvd
  exact le_of_mul_le_mul_left hdvd (pow_pos (v.pos hc) k)

variable {U : GL (Fin m) (v.valuationSubring hv)} {V : GL (Fin n) (v.valuationSubring hv)}
  {M : Matrix (Fin m) (Fin n) K}

/-- **Some minor attains the bound.** If `M = U * D * V` with `U`, `V` invertible over the
valuation ring and `D` rectangular diagonal with diagonal entries of decreasing absolute value,
then for `k ≤ m, n` some `k × k` minor of `M` has absolute value exactly the product of the
absolute values of the first `k` diagonal entries of `D`. With
`Matrix.abv_det_submatrix_le_prod_abv_rectDiag`, this product is the largest absolute value of a
`k × k` minor of `M`. -/
theorem exists_abv_det_submatrix_eq_prod_abv_rectDiag (hD : D.IsRectDiag)
    (hd : Antitone fun i ↦ v (D.rectDiag i))
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val)
    {k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    ∃ (f : Fin k → Fin m) (g : Fin k → Fin n),
      v (M.submatrix f g).det = ∏ j : Fin k, v (D.rectDiag (Fin.castLE hkm j)) := by
  rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply] at h
  obtain ⟨c, D', hc, hD', -, hdiag, hA⟩ := exists_smith_normal_form_of_eq_mul_mul hv hD hd h
  -- a `k × k` minor of the integral matrix `U * D' * V` dividing all the others
  have : Nonempty ((Fin k → Fin m) × (Fin k → Fin n)) := ⟨(Fin.castLE hkm, Fin.castLE hkn)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := TauCeti.PreValuationRing.exists_forall_dvd
    fun p : (Fin k → Fin m) × (Fin k → Fin n) ↦ ((U.val * D' * V.val).submatrix p.1 p.2).det
  refine ⟨f, g, le_antisymm (abv_det_submatrix_le_prod_abv_rectDiag hv hD hd h hkm f g) ?_⟩
  -- it divides the leading minor of `D' = U⁻¹ * (U * D' * V) * V⁻¹`
  have hD'eq : U⁻¹.val * (U.val * D' * V.val) * V⁻¹.val = D' :=
    (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq U V).2 rfl
  have hdvd := (v.dvd_valuationSubring_iff hv).1 (dvd_det_submatrix_mul_mul
    (fun f' g' ↦ hfg (f', g')) U⁻¹.val V⁻¹.val (Fin.castLE hkm) (Fin.castLE hkn))
  rw [hD'eq, hD'.det_submatrix_castLE hkm hkn, abv_det_submatrix_of_map_eq_smul hv hA,
    abv_prod_rectDiag_of_eq_mul hv hdiag] at hdvd
  exact le_of_mul_le_mul_left hdvd (pow_pos (v.pos hc) k)

/-- **The rank counts the nonzero elementary divisors.** If `M = U * D * V` with `U`, `V`
invertible over the valuation ring and `D` rectangular diagonal with diagonal entries of decreasing
absolute value, then the nonzero diagonal entries of `D` are exactly the first `rank M`. -/
theorem rectDiag_ne_zero_iff_lt_rank_of_isNonarchimedean (hD : D.IsRectDiag)
    (hd : Antitone fun i ↦ v (D.rectDiag i))
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val) (i : Fin m) :
    D.rectDiag i ≠ 0 ↔ (i : ℕ) < M.rank := by
  refine hD.rectDiag_ne_zero_iff_lt_rank (fun i j hij hi ↦ ?_) h i
  have hj : v (D.rectDiag j) ≤ v (D.rectDiag i) := hd hij
  rw [hi, map_zero] at hj
  exact v.eq_zero.1 (hj.antisymm (v.nonneg _))

include hv in
/-- **Perturbation of a rectangular diagonal product.** If `X * M * Y = D` is rectangular diagonal,
with `X` and `Y` over the valuation ring but not necessarily invertible or square, and every entry
of `M - Z` has absolute value at most `ε ≥ 0`, then at most `rank Z` diagonal entries of `D` have
absolute value larger than `ε`. -/
theorem card_lt_abv_rectDiag_le_rank_of_mul_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix (Fin m) ι K} {M Z : Matrix ι κ K} {Y : Matrix κ (Fin n) K} (hD : D.IsRectDiag)
    (hX : ∀ i k, v (X i k) ≤ 1) (hY : ∀ l j, v (Y l j) ≤ 1) (h : X * M * Y = D) {ε : S}
    (hε : 0 ≤ ε) (hZ : ∀ k l, v (M k l - Z k l) ≤ ε) :
    #{i | ε < v (D.rectDiag i)} ≤ Z.rank := by
  refine (hD.card_lt_abv_rectDiag_le_rank_of_abv_sub_le hv hε (Z := X * Z * Y)
    fun i j ↦ ?_).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  rw [← h]
  exact abv_mul_mul_apply_sub_mul_mul_apply_le_of_isNonarchimedean hv hε (hX i) hZ fun l ↦ hY l j

include hv in
/-- **Perturbation of a diagonal product.** If `X * M * Y` is the diagonal matrix of `d`, with `X`
and `Y` over the valuation ring, and every entry of `M - Z` has absolute value at most `ε ≥ 0`, then
at most `rank Z` of the `d t` have absolute value larger than `ε`. -/
theorem card_lt_abv_le_rank_of_mul_mul_eq_diagonal {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ] [DecidableEq τ] {X : Matrix τ ι K} {M Z : Matrix ι κ K} {Y : Matrix κ τ K}
    {d : τ → K} (hX : ∀ t k, v (X t k) ≤ 1) (hY : ∀ l t, v (Y l t) ≤ 1)
    (h : X * M * Y = diagonal d) {ε : S} (hε : 0 ≤ ε) (hZ : ∀ k l, v (M k l - Z k l) ≤ ε) :
    #{t | ε < v (d t)} ≤ Z.rank := by
  let e := (Fintype.equivFin τ).symm
  have h' : X.submatrix e id * M * Y.submatrix id e = diagonal (d ∘ e) := by
    rw [submatrix_mul_mul_submatrix, h, submatrix_diagonal_equiv]
  have hcard := card_lt_abv_rectDiag_le_rank_of_mul_mul_eq hv
    (isRectDiag_iff_isDiag.2 (isDiag_diagonal _))
    (fun i k ↦ by rw [submatrix_apply]; exact hX _ _)
    (fun l j ↦ by rw [submatrix_apply]; exact hY _ _) h' hε hZ
  rw [rectDiag_eq_diag, diag_diagonal] at hcard
  refine (card_equiv e fun i ↦ ?_).symm.trans_le hcard
  simp

include hv in
/-- **The perturbation bound is attained.** For matrices `B` and `C` over the valuation ring and
`ε ≥ 0`, some matrix within `ε` of `B * A * C` has rank at most the number of entries of `A` of
absolute value larger than `ε`: drop the other entries of `A`. If `A` is diagonal and
`A = B' * (B * A * C) * C'` with `B'` and `C'` over the valuation ring, no such matrix has smaller
rank, by `Matrix.card_lt_abv_le_rank_of_mul_mul_eq_diagonal`. -/
theorem exists_rank_le_card_lt_abv {ι κ ι' κ' : Type*} [Finite κ] [Fintype ι'] [Fintype κ']
    {B : Matrix ι ι' K} (A : Matrix ι' κ' K) {C : Matrix κ' κ K} (hB : ∀ i k, v (B i k) ≤ 1)
    (hC : ∀ l j, v (C l j) ≤ 1) {ε : S} (hε : 0 ≤ ε) :
    ∃ Z : Matrix ι κ K, Z.rank ≤ #{p : ι' × κ' | ε < v (A p.1 p.2)} ∧
      ∀ i j, v ((B * A * C) i j - Z i j) ≤ ε := by
  classical
  let A' : Matrix ι' κ' K := of fun i j ↦ if ε < v (A i j) then A i j else 0
  let s : Finset (ι' × κ') := {p | ε < v (A p.1 p.2)}
  -- the nonzero rows of `A'` are among the rows of the remaining entries
  have hA' : A'.rank ≤ #s := by
    refine (A'.rank_le_card_of_support_subset (s.image Prod.fst) fun i hi ↦ ?_).trans card_image_le
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
    simp only [A', row_apply, of_apply, Pi.zero_apply, ne_eq, ite_eq_right_iff,
      Classical.not_imp] at hj
    exact mem_coe.2 (mem_image.2 ⟨(i, j), (mem_filter_univ _).2 hj.1, rfl⟩)
  refine ⟨B * A' * C, (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hA'),
    fun i j ↦ abv_mul_mul_apply_sub_mul_mul_apply_le_of_isNonarchimedean hv hε (hB i)
      (fun k l ↦ ?_) fun l ↦ hC l j⟩
  simp only [A', of_apply]
  split_ifs with h
  · simpa using hε
  · simpa using le_of_not_gt h

/-- **Perturbation of the elementary divisors.** If `M = U * D * V` with `U`, `V` invertible over
the valuation ring and `D` rectangular diagonal, and every entry of `M - Z` has absolute value at
most `ε ≥ 0`, then at most `rank Z` diagonal entries of `D` have absolute value larger than `ε`. -/
theorem card_lt_abv_rectDiag_le_rank (hD : D.IsRectDiag)
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val)
    {Z : Matrix (Fin m) (Fin n) K} {ε : S} (hε : 0 ≤ ε) (hZ : ∀ i j, v (M i j - Z i j) ≤ ε) :
    #{i | ε < v (D.rectDiag i)} ≤ Z.rank := by
  refine card_lt_abv_rectDiag_le_rank_of_mul_mul_eq hv hD (fun i k ↦ ?_) (fun l j ↦ ?_)
    ((GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq _ _).2 h.symm) hε hZ
  · rw [← map_inv]
    exact abv_map_valuationSubring_subtype_apply_le_one hv U⁻¹ i k
  · rw [← map_inv]
    exact abv_map_valuationSubring_subtype_apply_le_one hv V⁻¹ l j

end Matrix
