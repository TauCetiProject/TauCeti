/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Basic
import Mathlib.RingTheory.Localization.Integer
import TauCeti.LinearAlgebra.Matrix.Determinant.Valuation
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic
import TauCeti.RingTheory.Valuation.AbsoluteValue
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
because divisibility is total. The perturbation bound rests on the nonvanishing of a determinant
whose diagonal dominates every row (`Matrix.det_ne_zero_of_valuation_row`).

## Main results

* `Matrix.exists_isRectDiag_eq_mul_mul_of_isNonarchimedean`: the factorization `M = U * D * V`.
* `Matrix.abv_det_submatrix_le_prod_abv_rectDiag`,
  `Matrix.exists_abv_det_submatrix_eq_prod_abv_rectDiag`: `v d₀ ⋯ v dₖ₋₁` is the largest absolute
  value of a `k × k` minor of `M`.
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

/-- Clearing denominators: some nonzero element of the valuation ring multiplies a matrix over `K`
into a matrix over the valuation ring. -/
private theorem exists_map_eq_smul {ι κ : Type*} [Finite ι] [Finite κ] (A : Matrix ι κ K) :
    ∃ (c : v.valuationSubring hv) (A' : Matrix ι κ (v.valuationSubring hv)),
      (c : K) ≠ 0 ∧ A'.map (v.valuationSubring hv).subtype = (c : K) • A := by
  obtain ⟨⟨c, hc⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (v.valuationSubring hv)) fun p : ι × κ ↦ A p.1 p.2
  choose A' hA' using h
  refine ⟨c, of fun i j ↦ A' (i, j), fun h0 ↦ nonZeroDivisors.coe_ne_zero ⟨c, hc⟩ ?_,
    Matrix.ext fun i j ↦ ?_⟩
  · exact Subtype.ext h0
  · simpa [Algebra.smul_def] using hA' (i, j)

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
  obtain ⟨c, A, hc, hA⟩ := exists_map_eq_smul hv M
  obtain ⟨L, Q, D₀, hL, hQ, hD₀, hs, h⟩ := exists_isRectDiag_smith_normal_form_of_preValuationRing A
  refine ⟨GeneralLinearGroup.mk'' L⁻¹ (isUnit_nonsing_inv_det L hL), (c : K)⁻¹ • D₀.map O.subtype,
    GeneralLinearGroup.mk'' Q⁻¹ (isUnit_nonsing_inv_det Q hQ), (hD₀.map (map_zero _)).smul _,
    fun i j hij ↦ ?_, ?_⟩
  · -- the divisibility chain orders the absolute values
    simp only [rectDiag_smul, rectDiag_map _ (map_zero _), Pi.smul_apply, Function.comp_apply,
      smul_eq_mul, map_mul]
    exact mul_le_mul_of_nonneg_left ((v.dvd_valuationSubring_iff hv).1 (hs hij)) (v.nonneg _)
  · have hA' : A = L⁻¹ * D₀ * Q⁻¹ := by
      rw [← h]
      calc A = L⁻¹ * L * A * (Q * Q⁻¹) := by
            rw [nonsing_inv_mul _ hL, mul_nonsing_inv _ hQ, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    simp only [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'']
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← hA', hA,
      smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {U : GL (Fin m) (v.valuationSubring hv)} {V : GL (Fin n) (v.valuationSubring hv)}
  {D M : Matrix (Fin m) (Fin n) K}

/-- A factorization `M = U * D * V` with `D` rectangular diagonal of decreasing absolute values
becomes, after clearing the denominators of `D` by `c`, a factorization `c • M = U * D' * V` over
the valuation ring whose diagonal entries form a divisibility chain. -/
private theorem exists_smith_normal_form_of_eq_mul_mul (hD : D.IsRectDiag)
    (hd : Antitone fun i ↦ v (D.rectDiag i))
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val) :
    ∃ (c : v.valuationSubring hv) (D' : Matrix (Fin m) (Fin n) (v.valuationSubring hv)),
      (c : K) ≠ 0 ∧ D'.IsRectDiag ∧ (∀ ⦃i j : Fin m⦄, i ≤ j → D'.rectDiag i ∣ D'.rectDiag j) ∧
      (∀ i, (D'.rectDiag i : K) = c * D.rectDiag i) ∧
      (U.val * D' * V.val).map (v.valuationSubring hv).subtype = (c : K) • M := by
  obtain ⟨c, D', hc, hD'⟩ := exists_map_eq_smul hv D
  have hdiag (i : Fin m) : (D'.rectDiag i : K) = c * D.rectDiag i := by
    have h := congrFun (rectDiag_map D' (f := (v.valuationSubring hv).subtype) (map_zero _)) i
    rw [hD', rectDiag_smul, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  refine ⟨c, D', hc, fun i j hij ↦ ?_, fun i j hij ↦ (v.dvd_valuationSubring_iff hv).2 ?_, hdiag,
    ?_⟩
  · have := congrFun (congrFun hD' i) j
    rw [map_apply, Matrix.smul_apply, hD hij, smul_zero] at this
    exact Subtype.ext this
  · rw [hdiag, hdiag, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (hd hij) (v.nonneg _)
  · rw [Matrix.map_mul, Matrix.map_mul, hD', h, Matrix.mul_smul, Matrix.smul_mul,
      GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply]

/-- The absolute value of a minor of a matrix over the valuation ring that maps to `c • A`. -/
private theorem abv_det_submatrix_of_map_eq_smul {ι κ : Type*} {c : v.valuationSubring hv}
    {A' : Matrix ι κ (v.valuationSubring hv)} {A : Matrix ι κ K}
    (hA : A'.map (v.valuationSubring hv).subtype = (c : K) • A) {k : ℕ} (f : Fin k → ι)
    (g : Fin k → κ) :
    v ((A'.submatrix f g).det : K) = v (c : K) ^ k * v (A.submatrix f g).det := by
  rw [← ValuationSubring.subtype_apply, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map,
    hA, submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul, Fintype.card_fin, map_mul, map_pow]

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
invertible over the valuation ring and `D` rectangular diagonal with diagonal entries of decreasing
absolute value, then every `k × k` minor of `M` has absolute value at most the product of the
absolute values of the first `k` diagonal entries of `D`. -/
theorem abv_det_submatrix_le_prod_abv_rectDiag (hD : D.IsRectDiag)
    (hd : Antitone fun i ↦ v (D.rectDiag i))
    (h : M = (GeneralLinearGroup.map (v.valuationSubring hv).subtype U).val * D *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype V).val)
    {k : ℕ} (hkm : k ≤ m) (f : Fin k → Fin m) (g : Fin k → Fin n) :
    v (M.submatrix f g).det ≤ ∏ j : Fin k, v (D.rectDiag (Fin.castLE hkm j)) := by
  obtain ⟨c, D', hc, hD', hs, hdiag, hA⟩ := exists_smith_normal_form_of_eq_mul_mul hv hD hd h
  have hdvd := (v.dvd_valuationSubring_iff hv).1
    (dvd_det_submatrix_mul_mul (hD'.prod_castLE_dvd_det_submatrix hs hkm) U.val V.val f g)
  rw [abv_det_submatrix_of_map_eq_smul hv hA, abv_prod_rectDiag_of_eq_mul hv hdiag] at hdvd
  exact le_of_mul_le_mul_left hdvd (pow_pos (v.pos hc) k)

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
  obtain ⟨c, D', hc, hD', -, hdiag, hA⟩ := exists_smith_normal_form_of_eq_mul_mul hv hD hd h
  -- a `k × k` minor of the integral matrix `U * D' * V` dividing all the others
  have : Nonempty ((Fin k → Fin m) × (Fin k → Fin n)) := ⟨(Fin.castLE hkm, Fin.castLE hkn)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := TauCeti.PreValuationRing.exists_forall_dvd
    fun p : (Fin k → Fin m) × (Fin k → Fin n) ↦ ((U.val * D' * V.val).submatrix p.1 p.2).det
  refine ⟨f, g, le_antisymm (abv_det_submatrix_le_prod_abv_rectDiag hv hD hd h hkm f g) ?_⟩
  -- it divides the leading minor of `D' = U⁻¹ * (U * D' * V) * V⁻¹`
  have hD'eq : U⁻¹.val * (U.val * D' * V.val) * V⁻¹.val = D' := by
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    simp [Matrix.mul_assoc]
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
    have hin : (i : ℕ) < n := by
      by_contra hni
      exact hi (rectDiag_of_not_lt D hni)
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
    have hf : Function.Injective f := fun a b hab ↦ by
      by_contra hne'
      exact hne (det_zero_of_row_eq hne' (by ext; simp [hab]))
    have hg : Function.Injective g := fun a b hab ↦ by
      by_contra hne'
      exact hne (det_zero_of_column_eq hne' fun _ ↦ by simp [hab])
    exact ⟨⟨f, hf⟩, ⟨g, hg⟩, hne⟩
  · rintro ⟨r, c, hrc⟩
    have hle := abv_det_submatrix_le_prod_abv_rectDiag hv hD hd h (Nat.succ_le_of_lt i.isLt) r c
    have hpos : 0 < ∏ j : Fin (i + 1), v (D.rectDiag (Fin.castLE _ j)) :=
      (v.pos hrc).trans_le hle
    intro hi
    rw [prod_eq_zero (mem_univ (Fin.last i)) (by simp [Fin.castLE, hi])] at hpos
    exact lt_irrefl _ hpos

/-- The entries of `P * A * Q`, with `P`, `Q` invertible over the valuation ring, have absolute
value at most a common bound `ε ≥ 0` of the entries of `A`. -/
private theorem abv_mul_mul_apply_le {l o : ℕ} (P : GL (Fin l) (v.valuationSubring hv))
    (Q : GL (Fin o) (v.valuationSubring hv)) {A : Matrix (Fin l) (Fin o) K} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ i j, v (A i j) ≤ ε) (i : Fin l) (j : Fin o) :
    v (((GeneralLinearGroup.map (v.valuationSubring hv).subtype P).val * A *
      (GeneralLinearGroup.map (v.valuationSubring hv).subtype Q).val) i j) ≤ ε := by
  have hP (a b : Fin l) : v ((GeneralLinearGroup.map (v.valuationSubring hv).subtype P) a b) ≤ 1 :=
    by rw [GeneralLinearGroup.map_apply]; exact (v.mem_valuationSubring_iff hv).1 (P a b).property
  have hQ (a b : Fin o) : v ((GeneralLinearGroup.map (v.valuationSubring hv).subtype Q) a b) ≤ 1 :=
    by rw [GeneralLinearGroup.map_apply]; exact (v.mem_valuationSubring_iff hv).1 (Q a b).property
  -- the ultrametric inequality for a sum, empty or not
  have hsum {p : ℕ} (x : Fin p → K) (hx : ∀ a, v (x a) ≤ ε) : v (∑ a, x a) ≤ ε := by
    rcases (univ : Finset (Fin p)).eq_empty_or_nonempty with he | hne
    · simpa [he] using hε
    · exact (hv.apply_sum_le_sup hne).trans (sup'_le _ _ fun a _ ↦ hx a)
  rw [Matrix.mul_apply]
  refine hsum _ fun b ↦ ?_
  rw [map_mul, Matrix.mul_apply]
  refine (mul_le_of_le_one_right (v.nonneg _) (hQ b j)).trans (hsum _ fun a ↦ ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hP i a)).trans (hA a b)

/-- A matrix entrywise within `ε ≥ 0` of a rectangular diagonal matrix `D` has rank at least the
number of diagonal entries of `D` of absolute value larger than `ε`: on those rows and the matching
columns its minor has a dominant diagonal. -/
private theorem card_lt_abv_rectDiag_le_rank_of_abv_sub_le (hv : IsNonarchimedean v)
    (hD : D.IsRectDiag)
    {Z : Matrix (Fin m) (Fin n) K} {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ i j, v (D i j - Z i j) ≤ ε) :
    #{i | ε < v (D.rectDiag i)} ≤ Z.rank := by
  -- enumerate the diagonal entries larger than `ε`; their columns exist
  set s : Finset (Fin m) := {i | ε < v (D.rectDiag i)}
  have hgt (a : Fin #s) : ε < v (D.rectDiag (s.orderEmbOfFin rfl a)) :=
    (mem_filter.1 (s.orderEmbOfFin_mem rfl a)).2
  have hlt (a : Fin #s) : ((s.orderEmbOfFin rfl a : Fin m) : ℕ) < n := by
    by_contra hn
    have := hgt a
    rw [rectDiag_of_not_lt D hn, map_zero] at this
    exact hε.not_gt this
  let e : Fin #s ↪ Fin m := (s.orderEmbOfFin rfl).toEmbedding
  let e' : Fin #s ↪ Fin n :=
    ⟨fun a ↦ ⟨e a, hlt a⟩, fun a b hab ↦ e.injective (Fin.ext (Fin.mk.inj_iff.1 hab))⟩
  -- on these rows and columns the minor of `Z` has a dominant diagonal
  have hdiag (a : Fin #s) : v (Z.submatrix e e' a a) = v (D.rectDiag (e a)) := by
    have hDa : D (e a) (e' a) = D.rectDiag (e a) := (rectDiag_of_lt D (hlt a)).symm
    rw [submatrix_apply, show Z (e a) (e' a) = D (e a) (e' a) + -(D (e a) (e' a) - Z (e a) (e' a))
      by abel, hDa]
    refine hv.add_eq_left_of_lt v.map_neg ?_
    rw [v.map_neg, ← hDa]
    exact (hE _ _).trans_lt (hDa ▸ hgt a)
  have hoff (a b : Fin #s) (hab : a ≠ b) :
      v (Z.submatrix e e' a b) < v (Z.submatrix e e' a a) := by
    have hD0 : D (e a) (e' b) = 0 := hD fun hval ↦ hab (e.injective (Fin.ext hval))
    rw [hdiag, submatrix_apply, ← v.map_neg,
      show -Z (e a) (e' b) = D (e a) (e' b) - Z (e a) (e' b) by rw [hD0, zero_sub]]
    exact (hE _ _).trans_lt (hgt a)
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨e, e', det_ne_zero_of_valuation_row _ (v.toValuation hv) (fun a ↦ ?_)
    (fun a b hba ↦ ?_) fun a b hab ↦ ?_⟩
  · rw [Ne, ← NNReal.coe_eq_zero, AbsoluteValue.coe_toValuation_apply, hdiag]
    exact (hε.trans_lt (hgt a)).ne'
  · rw [← NNReal.coe_le_coe, AbsoluteValue.coe_toValuation_apply,
      AbsoluteValue.coe_toValuation_apply]
    exact (hoff a b hba.ne').le
  · rw [← NNReal.coe_lt_coe, AbsoluteValue.coe_toValuation_apply,
      AbsoluteValue.coe_toValuation_apply]
    exact hoff a b hab.ne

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
  have hDZ : D - (φ U⁻¹).val * Z * (ψ V⁻¹).val = (φ U⁻¹).val * (M - Z) * (ψ V⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h]
    simp only [← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mul]
    simp [Matrix.mul_assoc]
  rw [← hrank]
  refine card_lt_abv_rectDiag_le_rank_of_abv_sub_le hv hD hε fun i j ↦ ?_
  rw [← Matrix.sub_apply, hDZ]
  exact abv_mul_mul_apply_le hv U⁻¹ V⁻¹ hε (fun a b ↦ hZ a b) i j

end Matrix
