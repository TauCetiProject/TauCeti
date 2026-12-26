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
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic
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
(`Matrix.IsRectDiag.card_lt_abv_rectDiag_le_rank_of_abv_sub_le`), transported along `U⁻¹ · V⁻¹`.

## Main results

* `Matrix.exists_isRectDiag_eq_mul_mul_of_isNonarchimedean`: the factorization `M = U * D * V`.
* `Matrix.abv_det_submatrix_le_prod_abv_rectDiag`,
  `Matrix.exists_abv_det_submatrix_eq_prod_abv_rectDiag`: `v d₀ ⋯ v dₖ₋₁` is the largest absolute
  value of a `k × k` minor of `M`. The upper bound holds for all matrices `U` and `V` over `O_v`,
  invertible or not.
* `Matrix.rectDiag_ne_zero_iff_lt_rank`: the nonzero diagonal entries are the first `rank M`.
* `Matrix.card_lt_abv_rectDiag_le_rank`: the perturbation bound.

## References

* N. Jacobson, *Basic Algebra I*, second edition, W. H. Freeman, 1985, §3.9, for invariant factors
  and the greatest common divisors of minors over a principal ideal domain.
-/

public section

open Finset

namespace Matrix

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {m n : ℕ}

variable (hv : IsNonarchimedean v)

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
  obtain ⟨c, A, hA⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors O) M
  rw [← algebraMap_smul K, show algebraMap O K = O.subtype from RingHom.ext O.algebraMap_apply,
    O.subtype_apply] at hA
  have hc : ((c : O) : K) ≠ 0 := by simp
  obtain ⟨L, Q, D₀, hL, hQ, hD₀, hs, h⟩ := exists_isRectDiag_smith_normal_form_of_preValuationRing A
  set L' : GL (Fin m) O := GeneralLinearGroup.mk'' L hL
  set Q' : GL (Fin n) O := GeneralLinearGroup.mk'' Q hQ
  refine ⟨L'⁻¹, ((c : O) : K)⁻¹ • D₀.map O.subtype, Q'⁻¹, (hD₀.map (map_zero _)).smul _,
    fun i j hij ↦ ?_, ?_⟩
  · -- the divisibility chain orders the absolute values
    simp only [rectDiag_smul, rectDiag_map _ (map_zero _), Pi.smul_apply, Function.comp_apply,
      smul_eq_mul, map_mul]
    exact mul_le_mul_of_nonneg_left ((v.dvd_valuationSubring_iff hv).1 (hs hij)) (v.nonneg _)
  · have hA' : L'⁻¹.val * D₀ * Q'⁻¹.val = A :=
      (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq L' Q').2 h
    rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, hA', hA, smul_smul, inv_mul_cancel₀ hc,
      one_smul]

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
  obtain ⟨c, D', hD'⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors O) D
  rw [← algebraMap_smul K, show algebraMap O K = O.subtype from RingHom.ext O.algebraMap_apply,
    O.subtype_apply] at hD'
  have hdiag (i : Fin m) : (D'.rectDiag i : K) = (c : O) * D.rectDiag i := by
    have h := congrFun (rectDiag_map D' (f := O.subtype) (map_zero _)) i
    rw [hD', rectDiag_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  refine ⟨c, D', by simp, fun i j hij ↦ ?_,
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
theorem rectDiag_ne_zero_iff_lt_rank (hD : D.IsRectDiag) (hd : Antitone fun i ↦ v (D.rectDiag i))
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val) (i : Fin m) :
    D.rectDiag i ≠ 0 ↔ (i : ℕ) < M.rank := by
  rw [← Nat.succ_le_iff, le_rank_iff_exists_det_submatrix_ne_zero]
  constructor
  · intro hi
    have hin : (i : ℕ) < n := not_imp_comm.1 (rectDiag_of_not_lt D) hi
    obtain ⟨f, g, hfg⟩ := exists_abv_det_submatrix_eq_prod_abv_rectDiag hv hD hd h
      (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt hin)
    -- the leading diagonal entries are nonzero, so this minor is nonzero
    have hne : (M.submatrix f g).det ≠ 0 := by
      rw [← v.pos_iff, hfg]
      refine prod_pos fun j _ ↦ v.pos_iff.2 fun hj ↦ hi ?_
      have hji : Fin.castLE (Nat.succ_le_of_lt i.isLt) j ≤ i :=
        Fin.le_def.2 (by simpa using Nat.le_of_lt_succ j.isLt)
      rw [← v.eq_zero]
      exact le_antisymm ((hd hji).trans_eq (by simp only [hj, map_zero])) (v.nonneg _)
    exact ⟨⟨f, injective_row_indices_of_det_submatrix_ne_zero hne⟩,
      ⟨g, injective_col_indices_of_det_submatrix_ne_zero hne⟩, hne⟩
  · rintro ⟨r, c, hrc⟩
    have hle := abv_det_submatrix_le_prod_abv_rectDiag hv (U := U.val) (V := V.val) hD hd
      (by simpa only [GeneralLinearGroup.val_map_apply] using h) (Nat.succ_le_of_lt i.isLt) r c
    have hpos : 0 < ∏ j : Fin (i + 1), v (D.rectDiag (Fin.castLE _ j)) :=
      (v.pos hrc).trans_le hle
    intro hi
    rw [prod_eq_zero (mem_univ (Fin.last i)) (by simp [Fin.castLE, hi])] at hpos
    exact lt_irrefl _ hpos

/-- **Perturbation of the elementary divisors.** If `M = U * D * V` with `U`, `V` invertible over
the valuation ring and `D` rectangular diagonal, and every entry of `M - Z` has absolute value at
most `ε ≥ 0`, then at most `rank Z` diagonal entries of `D` have absolute value larger than `ε`. -/
theorem card_lt_abv_rectDiag_le_rank (hD : D.IsRectDiag)
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val)
    {Z : Matrix (Fin m) (Fin n) K} {ε : ℝ} (hε : 0 ≤ ε) (hZ : ∀ i j, v (M i j - Z i j) ≤ ε) :
    #{i | ε < v (D.rectDiag i)} ≤ Z.rank := by
  set φ := GeneralLinearGroup.map (n := Fin m) (v.valuationSubring hv).subtype
  set ψ := GeneralLinearGroup.map (n := Fin n) (v.valuationSubring hv).subtype
  -- move `Z` along with `M`; the rank does not change
  have hrank : ((φ U⁻¹).val * Z * (ψ V⁻¹).val).rank = Z.rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units _),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units _)]
  have hDZ : (φ U⁻¹).val * (M - Z) * (ψ V⁻¹).val = D - (φ U⁻¹).val * Z * (ψ V⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, map_inv, map_inv,
      (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq (φ U) (ψ V)).2 h.symm]
  rw [← hrank]
  refine hD.card_lt_abv_rectDiag_le_rank_of_abv_sub_le hv hε fun i j ↦ ?_
  rw [← Matrix.sub_apply, ← hDZ]
  refine abv_mul_mul_apply_le_of_isNonarchimedean hv hε (fun a ↦ ?_) (fun a b ↦ hZ a b) fun b ↦ ?_
  · rw [GeneralLinearGroup.map_apply]
    exact (v.mem_valuationSubring_iff hv).1 (U⁻¹.val i a).property
  · rw [GeneralLinearGroup.map_apply]
    exact (v.mem_valuationSubring_iff hv).1 (V⁻¹.val b j).property

end Matrix
