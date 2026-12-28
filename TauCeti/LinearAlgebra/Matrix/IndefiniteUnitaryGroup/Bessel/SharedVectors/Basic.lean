/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Volume
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Span.LeadingPairs
import TauCeti.LinearAlgebra.Matrix.Determinant.SharedColumns
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# The volume ratio of two Bessel frames modulo their shared vectors

Let `J` be the split form of `r` hyperbolic planes, a positive part `X₀` indexed by `κ` and one
vector `z` of norm `-1`, with frame `f = (e₀, …, e_{r-1}, z)`, and let `V₋` be the `-1`
eigenspace of `J`. For `γ, y` in the unitary group of `J`, `besselFrameVolumeRatio γ y` is the
ratio `ν_γ(y)` of the volumes of the projections of `γ f` and `f` to `y V₋`.

If the flags of `f` and `γ f` share vectors from index `j` on, with one common pair of leading
coefficients `c` and `1`, `c * star c = 1` (`TauCeti.BesselNormOnePairOccursFrom`), then `ν_γ(y)`
can be computed on the subframe `e₀, …, e_{i-1}, z` for any `i ≤ r` with `min r j ≤ i`, in any
family `ω` of vectors of `y V₋ ∩ I^⊥`, `I = A ∩ γ A`, `A` the span of the `e_a`, that pairs
perfectly with the subframe (`TauCeti.IsBesselNegativeFrame.besselFrameVolumeRatio_eq`).

## Main definitions and results

* `TauCeti.BesselNormOnePairOccursFrom`: norm-one pairs occur for `γ` from index `j`;
  `TauCeti.besselNormOnePairOccursFrom_iff_exists` unfolds it into shared vectors.
* `TauCeti.pairOccursInColumnsAt_besselFrame_iff`: a pair of leading coefficients occurs at `j`
  exactly when it is read off a relation `f x = γ f y` vanishing above `j`.
* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq`: the shared vectors as combinations of the
  frame and of its image under `γ`.
* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_and_apply_eq`,
  `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_and_apply_eq_left`: shared vectors whose
  coefficients in `γ f`, respectively in `f`, are prescribed from `j` on.
* `TauCeti.BesselNormOnePairOccursFrom.of_mul_eq_one`,
  `TauCeti.besselNormOnePairOccursFrom_inv_iff`: norm-one pairs occur for `γ⁻¹` from `j` exactly
  when they occur for `γ`.
* `TauCeti.mul_star_last_eq_of_besselFrame_mulVec_eq`: the coefficients at `z` and `γ z` of a shared
  vector have the same norm.
* `TauCeti.apply_last_eq_zero_iff_of_besselFrame_mulVec_eq`: a shared vector `f x = γ f x'` has no
  `z` coefficient in `x` exactly when it has none in `x'`, by the equality of norms.
* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_of_notMem_range_besselSubframe`: the shared
  vectors at the frame indices outside the subframe.
* `TauCeti.frameGram_mulVec_eq_zero_of_besselNormOnePairOccursFrom`: if `γ` preserves the split form
  of `diag(1_κ, -N)` and norm-one pairs occur from `j`, a vector `y` without `z`-coefficient whose
  first `j` rows of `Z y` vanish, `Z` the frame Gram matrix of `γ`, has `Z y = 0`.
* `TauCeti.IsBesselNegativeFrame`: the columns of `ω` lie in `y V₋`, are orthogonal to `A ∩ γ A`
  and pair perfectly with the subframe.
* `TauCeti.conjTranspose_mul_splitGram_mul_submatrix_besselFrame`: the products of `ω` with a frame
  `g f` factor through the matrix `fᴴ (1 - J) y⁻¹ g f`.
* `TauCeti.conjTranspose_mul_splitGram_submatrix`, `TauCeti.submatrix_splitGram_mul_eq_neg`: the
  products of `ω` read as rows are the conjugate transpose of those read as columns, and the
  products of the frame with `ω` are `-Qᴴ c` for `Q = fᴴ (1 - J) y⁻¹ f`.
* `TauCeti.IsBesselNegativeFrame.besselFrameVolumeRatio_eq`: the volume ratio modulo the shared
  vectors.

Adapted from `New.PairOccursAt` and `New.NormOnePairOccursFrom`
(`src/New/Spanning/Unfolding/Terms.lean`), from `New.Filling.exists_frameImage_eq_of_pairOccursAt`
(`src/New/Spanning/Unfolding/Link.lean`), from `New.Filling.CharsAgree.leadingMinor_ne_zero`
(`src/New/Spanning/Unfolding/Climbing.lean`) and from `New.RealPlace.subframeIndex`,
`New.RealPlace.IsNegativeBasis` and `New.RealPlace.IsNegativeBasis.volumeRatio_eq`
(`src/New/Spanning/RemainingTerms/OneRealPlace.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean.
-/

public section

open Matrix

namespace TauCeti

section Pairs

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

/-- Norm-one pairs occur for `γ` from index `j`: for one `c` with `c * star c = 1` and every index
`b ≥ j` of the frame `(e₀, …, e_{ϱ-1}, z)`, the flags of the frame and of its image under `γ`
share a vector whose coefficients at `b` are `c` and `1` respectively. -/
def BesselNormOnePairOccursFrom (j : ℕ) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    Prop :=
  ∃ c : R, c * star c = 1 ∧ ∀ b : Fin (ϱ + 1), j ≤ b →
    PairOccursInColumnsAt ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
      besselFrame)ᵀ (γ.submatrix id besselFrame)ᵀ b c 1

/-- Unfolds `BesselNormOnePairOccursFrom`: there is one `c` with `c * star c = 1` such that, for
every index `b ≥ j` of the frame, a pair with leading coefficients `c` and `1` occurs at `b` in the
columns of the frame and of its image under `γ`. -/
theorem besselNormOnePairOccursFrom_iff {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} :
    BesselNormOnePairOccursFrom j γ ↔ ∃ c : R, c * star c = 1 ∧ ∀ b : Fin (ϱ + 1), j ≤ b →
      PairOccursInColumnsAt ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id
        besselFrame)ᵀ (γ.submatrix id besselFrame)ᵀ b c 1 := .rfl

/-- Unfolds `BesselNormOnePairOccursFrom` into shared vectors: there is one `c` with
`c * star c = 1` such that, for every index `b ≥ j` of the frame, a combination `x` of the frame
`f` equals a combination `x'` of `γ f`, where `x` and `x'` vanish above `b`, `x b = c` and
`x' b = 1`. -/
theorem besselNormOnePairOccursFrom_iff_exists {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} :
    BesselNormOnePairOccursFrom j γ ↔ ∃ c : R, c * star c = 1 ∧ ∀ b : Fin (ϱ + 1), j ≤ b →
      ∃ x x' : Fin (ϱ + 1) → R,
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
          γ.submatrix id besselFrame *ᵥ x' ∧ x b = c ∧
        x' b = 1 ∧ ∀ a, ¬ a ≤ b → x a = 0 ∧ x' a = 0 := by
  rw [besselNormOnePairOccursFrom_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall₂_congr fun b _ ↦ ?_
  refine pairOccursInColumnsAt_iff_exists_sum_eq.trans ?_
  simp only [mulVec_eq_sum, op_smul_eq_smul]

omit [StarRing R] in
/-- A relation between the frame and its image under `γ`, read as families of vectors, is the
equation `f x = γ f y` of matrices. -/
theorem sum_smul_besselFrame_eq_iff [Fintype κ]
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (x y : Fin (ϱ + 1) → R) :
    (∑ i, x i • ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame)ᵀ i) =
        ∑ i, y i • (γ.submatrix id besselFrame)ᵀ i ↔
      besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) := by
  rw [← one_mulVec (besselFrameMatrix *ᵥ x), ← submatrix_besselFrame_mulVec,
    ← submatrix_besselFrame_mulVec]
  simp only [mulVec_eq_sum, op_smul_eq_smul]

omit [StarRing R] in
/-- A pair occurs at `j` exactly when `f x = γ f y` for coefficients `x`, `y` vanishing above
`j` with `x j = a` and `y j = b`. -/
theorem pairOccursInColumnsAt_besselFrame_iff [Fintype κ]
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} {j : Fin (ϱ + 1)} {a b : R} :
    PairOccursInColumnsAt
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame)ᵀ
        (γ.submatrix id besselFrame)ᵀ j a b ↔
      ∃ x y : Fin (ϱ + 1) → R,
      besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) ∧ x j = a ∧ y j = b ∧
        ∀ i, j < i → x i = 0 ∧ y i = 0 :=
  pairOccursInColumnsAt_iff_exists_sum_eq.trans <| exists₂_congr fun x y ↦
    and_congr (sum_smul_besselFrame_eq_iff x y) (by simp only [not_le])

/-- If norm-one pairs occur for `γ` from `j`, then for every index `b ≥ j` a combination `x` of the
frame `f` equals a combination `x'` of `γ f`, where `x` and `x'` vanish above `b`,
`x b * star (x b) = 1` and `x' b = 1`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (hγ : BesselNormOnePairOccursFrom j γ)
    {b : Fin (ϱ + 1)} (hb : j ≤ b) :
    ∃ x x' : Fin (ϱ + 1) → R,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧
      x b * star (x b) = 1 ∧ x' b = 1 ∧ ∀ a, b < a → x a = 0 ∧ x' a = 0 := by
  obtain ⟨c, hc, h⟩ := besselNormOnePairOccursFrom_iff_exists.1 hγ
  obtain ⟨x, x', hxx', hxb, hx'b, habove⟩ := h b hb
  exact ⟨x, x', hxx', hxb ▸ hc, hx'b, fun a ha ↦ habove a (not_le.2 ha)⟩

/-- If norm-one pairs occur for `γ` from `j`, then for every `v` a combination `x` of the frame
`f` equals a combination `x'` of `γ f` whose coefficients agree with `v` at the indices from `j`
on. If `v` vanishes from some index `m` on, so do `x` and `x'`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_and_apply_eq {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (hγ : BesselNormOnePairOccursFrom j γ)
    (v : Fin (ϱ + 1) → R) :
    ∃ x x' : Fin (ϱ + 1) → R,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧ (∀ a : Fin (ϱ + 1), j ≤ a → x' a = v a) ∧
      ∀ m : ℕ, (∀ a : Fin (ϱ + 1), m ≤ a → v a = 0) →
        ∀ a : Fin (ϱ + 1), m ≤ a → x a = 0 ∧ x' a = 0 := by
  obtain ⟨c, -, hpair⟩ := besselNormOnePairOccursFrom_iff.1 hγ
  obtain ⟨x, x', hsum, hx', hzero⟩ := exists_sum_eq_and_apply_eq_of_pairOccursInColumnsAt
    (a := fun _ ↦ c) (b := fun _ ↦ 1) hpair (fun _ _ ↦ isUnit_one) v
  exact ⟨x, x', by simpa [mulVec_eq_sum] using hsum, hx', hzero⟩

/-- If norm-one pairs occur for `γ` from `j`, then for every `v` a combination `x` of the frame
`f` equals a combination `x'` of `γ f`, where `x` agrees with `v` at the indices from `j` on. If `v`
vanishes from some index `m` on, so do `x` and `x'`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_and_apply_eq_left {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (hγ : BesselNormOnePairOccursFrom j γ)
    (v : Fin (ϱ + 1) → R) :
    ∃ x x' : Fin (ϱ + 1) → R,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧ (∀ a : Fin (ϱ + 1), j ≤ a → x a = v a) ∧
      ∀ m : ℕ, (∀ a : Fin (ϱ + 1), m ≤ a → v a = 0) →
        ∀ a : Fin (ϱ + 1), m ≤ a → x a = 0 ∧ x' a = 0 := by
  obtain ⟨c, hc, hpair⟩ := besselNormOnePairOccursFrom_iff.1 hγ
  obtain ⟨x', x, hsum, hx, hzero⟩ := exists_sum_eq_and_apply_eq_of_pairOccursInColumnsAt
    (a := fun _ ↦ 1) (b := fun _ ↦ c) (fun b hb ↦ (hpair b hb).symm)
    (fun _ _ ↦ .of_mul_eq_one (star c) hc) v
  exact ⟨x, x', by simpa [mulVec_eq_sum] using hsum.symm, hx,
    fun m hm a ha ↦ (hzero m hm a ha).symm⟩

/-- Let `γ` preserve the split form of `diag(1_κ, -N)` and let norm-one pairs occur for `γ` from
`j`. If `y` has no `z`-coefficient and the rows of `Z y` below `j` vanish, `Z` the frame Gram matrix
of `γ`, then `Z y = 0`. -/
theorem frameGram_mulVec_eq_zero_of_besselNormOnePairOccursFrom [Fintype κ] {N : R}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) {j : ℕ}
    (hpairs : BesselNormOnePairOccursFrom j γ) {y : Fin (ϱ + 1) → R}
    (hlast : y (Fin.last ϱ) = 0)
    (hlow : ∀ a : Fin (ϱ + 1), (a : ℕ) < j → (frameGram (middleGram N) γ *ᵥ y) a = 0) :
    frameGram (middleGram N) γ *ᵥ y = 0 := by
  set Z := frameGram (middleGram N) γ with hZ
  obtain ⟨c, hc, hpair⟩ := besselNormOnePairOccursFrom_iff.1 hpairs
  suffices h : ∀ n : ℕ, ∀ b : Fin (ϱ + 1), (b : ℕ) < n → (Z *ᵥ y) b = 0 from
    funext fun b ↦ h _ b (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun b hb ↦ absurd hb (Nat.not_lt_zero _)
  | succ n ih =>
    intro b hb
    by_cases hbj : (b : ℕ) < j
    · exact hlow b hbj
    -- A shared vector `f x = γ f x'` with `x b = c` and `x' b = 1`, both vanishing above `b`.
    obtain ⟨x, x', hxx', rfl, -, habove⟩ :=
      pairOccursInColumnsAt_besselFrame_iff.1 (hpair b (not_lt.1 hbj))
    -- Its pairing with `γ f y` is `-(star x_z * N * y_z) = 0`. Since the rows of `Z y` before
    -- `b` vanish, the pairing is also `star (x b)` times the row `b`.
    have hpairing : star x ⬝ᵥ Z *ᵥ y = 0 := by
      rw [hZ, ← frameColumns_gram, ← besselFrameMatrix_eq_submatrix,
        star_dotProduct_conjTranspose_mul_mul_mulVec, ← mulVec_mulVec, hxx',
        ← star_dotProduct_conjTranspose_mul_mul_mulVec, hγ,
        ← star_dotProduct_conjTranspose_mul_mul_mulVec, besselFrameMatrix_selfGram]
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and, hlast]
    rw [dotProduct, Fintype.sum_eq_single b fun a hab ↦ ?_, Pi.star_apply] at hpairing
    · linear_combination x b * hpairing - (Z *ᵥ y) b * hc
    · obtain hlt | hgt := hab.lt_or_gt
      · rw [ih a (by omega), mul_zero]
      · rw [Pi.star_apply, (habove a hgt).1, star_zero, zero_mul]

/-- If norm-one pairs occur for `γ` from `j` and `γ' γ = 1`, they occur for `γ'` from `j`.

Adapted from `New.NormOnePairOccursFrom.inv` (`src/New/Spanning/Unfolding/Link.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. -/
theorem BesselNormOnePairOccursFrom.of_mul_eq_one [Fintype κ] {j : ℕ}
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (h : BesselNormOnePairOccursFrom j γ)
    (hγ : γ' * γ = 1) : BesselNormOnePairOccursFrom j γ' := by
  obtain ⟨c, hc, hpair⟩ := besselNormOnePairOccursFrom_iff.1 h
  refine besselNormOnePairOccursFrom_iff.2 ⟨star c, by rw [star_star, mul_comm, hc], fun b hb ↦ ?_⟩
  -- Apply `γ'` to the shared vector at `b`, then scale it by `star c`.
  have hmap := (hpair b hb).map γ'.mulVecLin
  rw [← transpose_submatrix_id_mul γ' γ besselFrame, ← transpose_submatrix_id_mul γ' 1 besselFrame,
    hγ, Matrix.mul_one] at hmap
  refine pairOccursInColumnsAt_iff_sub_mem_span.2 ?_
  convert Submodule.smul_mem _ (star c) (pairOccursInColumnsAt_iff_sub_mem_span.1 hmap.symm)
    using 1
  rw [smul_sub, smul_smul, smul_smul, mul_one, mul_comm (star c), hc]

/-- Norm-one pairs occur for `γ⁻¹` from `j` exactly when they occur for `γ`. -/
theorem besselNormOnePairOccursFrom_inv_iff [Fintype κ] {j : ℕ} {γ : GL (BesselIndex ϱ κ) R} :
    BesselNormOnePairOccursFrom j ((γ⁻¹ : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ↔
      BesselNormOnePairOccursFrom j (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :=
  ⟨fun h ↦ h.of_mul_eq_one γ.mul_inv, fun h ↦ h.of_mul_eq_one γ.inv_mul⟩

end Pairs

section LastCoefficient

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Let `γ` be an isometry of the split form of `diag(1, -N)`, for a left-regular `N`. The
coefficients at `z` and `γ z` of a common vector `f x = γ f y` of the frame `f` and of its image
have the same norm. -/
theorem mul_star_last_eq_of_besselFrame_mulVec_eq {N : R} (hN : IsLeftRegular N)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {x y : Fin (ϱ + 1) → R}
    (hxy : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
      γ *ᵥ (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ y) :
    x (Fin.last ϱ) * star (x (Fin.last ϱ)) = y (Fin.last ϱ) * star (y (Fin.last ϱ)) := by
  have hform (w : Fin (ϱ + 1) → R) := star_mulVec_dotProduct_splitGram_mulVec_besselFrame
    (κ := κ) (N := N) w
  simp only [Equiv.coe_refl] at hform
  have h := star_dotProduct_conjTranspose_mul_mul_mulVec γ (splitGram ϱ (middleGram N)) γ
    ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ y)
    ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ y)
  rw [hγ, ← hxy, hform, hform] at h
  have h' : N * (x (Fin.last ϱ) * star (x (Fin.last ϱ))) =
      N * (y (Fin.last ϱ) * star (y (Fin.last ϱ))) := by
    linear_combination h
  exact hN h'

/-- Let `γ` be an isometry of the split form of `diag(1, -N)`, for a left-regular `N`, over a ring
with a proper star. A common vector `f x = γ f y` of the frame `f` and of its image has no `z`
coefficient in `x` exactly when it has none in `y`. For `N = 1` this says that the vectors `f x` of
the orthogonality condition of `TauCeti.IsBesselNegativeFrame` are images of combinations of
`e₀, …, e_{ϱ-1}`. -/
theorem apply_last_eq_zero_iff_of_besselFrame_mulVec_eq [IsProperStar R] {N : R}
    (hN : IsLeftRegular N)
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {x y : Fin (ϱ + 1) → R}
    (hxy : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
      γ *ᵥ (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ y) :
    x (Fin.last ϱ) = 0 ↔ y (Fin.last ϱ) = 0 := by
  rw [← mul_star_self_eq_zero, mul_star_last_eq_of_besselFrame_mulVec_eq hN hγ hxy,
    mul_star_self_eq_zero]

end LastCoefficient

section Subframe

variable {ϱ i : ℕ}

/-- If norm-one pairs occur for `γ` from `j` and `min ϱ j ≤ i`, then for every index `b` of the
frame outside the subframe `e₀, …, e_{i-1}, z`, a combination `x` of the frame `f` with no `z`
coefficient equals a combination `x'` of `γ f`, where `x` and `x'` vanish above `b` and have
coefficients of the same nonzero norm at `b`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_of_notMem_range_besselSubframe
    {𝕜 κ : Type*} [RCLike 𝕜] [DecidableEq κ] {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜} (hγ : BesselNormOnePairOccursFrom j γ)
    {hi : i ≤ ϱ} (hij : min ϱ j ≤ i) {b : Fin (ϱ + 1)} (hb : b ∉ Set.range (besselSubframe hi)) :
    ∃ x x' : Fin (ϱ + 1) → 𝕜,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧ x (Fin.last ϱ) = 0 ∧
      ‖x b‖ = ‖x' b‖ ∧ x' b ≠ 0 ∧ ∀ a, b < a → x a = 0 ∧ x' a = 0 := by
  obtain ⟨hle, hne⟩ := not_or.1 ((mem_range_besselSubframe_iff hi).not.1 hb)
  obtain ⟨x, x', hshare, hxb, hx'b, habove⟩ :=
    hγ.exists_mulVec_eq (b := b) (by have := Fin.val_lt_last hne; omega)
  refine ⟨x, x', hshare, (habove _ (Fin.lt_last_iff_ne_last.2 hne)).1, ?_, by simp [hx'b], habove⟩
  rw [hx'b, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (by simpa [sq] using congrArg norm hxb)

end Subframe

variable {r i : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J

/-- The columns of `ω` are vectors of `y V₋ ∩ I^⊥` adapted to the subframe `e₀, …, e_{i-1}, z`,
where `V₋` is the `-1` eigenspace of `J`, `I = A ∩ γ A` and `A` is the span of the `e_a`: they lie
in `y V₋`, they are orthogonal for `J` to every vector of `A` that is the image under `γ` of a
combination of the frame, and their products with the subframe form an invertible matrix. The last
condition makes the columns linearly independent. The predicate does not require them to span
`y V₋ ∩ I^⊥`; `IsBesselNegativeFrame.besselFrameVolumeRatio_eq` uses only the three conditions. -/
structure IsBesselNegativeFrame (hi : i ≤ r) (γ y : G)
    (ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ) : Prop where
  /-- The columns of `y⁻¹ ω` lie in `V₋`. -/
  splitGram_mul : J * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)
  /-- The columns of `ω` are orthogonal to every vector `f x = γ f x'` of `A`. -/
  orthogonal : ∀ x x' : Fin (r + 1) → ℂ, x (Fin.last r) = 0 →
    (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id besselFrame *ᵥ x =
      γ.val.val.submatrix id besselFrame *ᵥ x' →
    (ωᴴ * J).submatrix id besselFrame *ᵥ x = 0
  /-- The products of the columns of `ω` with the subframe form an invertible matrix. -/
  det_ne_zero : ((ωᴴ * J).submatrix id (besselFrame ∘ besselSubframe hi)).det ≠ 0

/-- The `-1` eigenspace `V₋` of `J` is spanned by the columns of `(1 - J) f`: a matrix `W` with
`J W = -W` is `(1 - J) f c` for some matrix `c`. -/
lemma exists_eq_one_sub_splitGram_mul_submatrix {m : Type*} {W : Matrix (BesselIndex r κ) m ℂ}
    (hW : J * W = -W) :
    ∃ c : Matrix (Fin (r + 1)) m ℂ, W = (1 - J) * ((1 : Matrix (BesselIndex r κ)
      (BesselIndex r κ) ℂ).submatrix id besselFrame * c) := by
  -- The entries of `W` at `e*_a` are minus those at `e_a`, those at `X₀` vanish.
  have h (k : BesselIndex r κ) (l : m) := congrFun (congrFun hW k) l
  refine ⟨of fun a l ↦ Fin.lastCases (W (BesselIndex.z r κ) l / 2) (fun b ↦ W (.inl b) l) a, ?_⟩
  ext k l
  obtain b | (k | u) | b := k
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc]
  · have hk : W (.inr (.inl (.inl k))) l = -W (.inr (.inl (.inl k))) l := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using
        h (.inr (.inl (.inl k))) l
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, self_eq_neg.1 hk]
  · cases u
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc,
      one_add_one_eq_two, mul_div_cancel₀]
  · have hb : W (.inr (.inr b)) l = -W (.inl b) l := by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h (.inl b) l
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc, hb]

/-- **The products of `ω` with a frame `g f`.** Let `y` be an isometry of `J` and let
`y⁻¹ ω = (1 - J) f c`. Then the products `ωᴴ J g f` of the columns of `ω` with the frame `g f` are
`-cᴴ` times the matrix `fᴴ (1 - J) y⁻¹ g f`. -/
theorem conjTranspose_mul_splitGram_mul_submatrix_besselFrame {m : Type*} {y : G}
    {ω : Matrix (BesselIndex r κ) m ℂ} {c : Matrix (Fin (r + 1)) m ℂ}
    (hc : y⁻¹.val.val * ω = (1 - J) * ((1 : Matrix (BesselIndex r κ)
      (BesselIndex r κ) ℂ).submatrix id besselFrame * c))
    (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
    (ωᴴ * J * g).submatrix id besselFrame =
      -cᴴ * ((1 - J) * y⁻¹.val.val * g).submatrix besselFrame besselFrame := by
  have hyJ : (y.val.val)ᴴ * J = J * y⁻¹.val.val := by
    rw [← star_eq_conjTranspose]
    exact (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf y.property).symm
  have hyY : y.val.val * y⁻¹.val.val = 1 := by simp
  have hω : ω = y.val.val * (y⁻¹.val.val * ω) := by
    rw [← Matrix.mul_assoc, hyY, Matrix.one_mul]
  -- `(1 - J) J = -(1 - J)`, since `J * J = 1`.
  have h1J (M : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
      (1 - J) * (J * M) = -((1 - J) * M) := by
    rw [← Matrix.mul_assoc, one_sub_mul_splitGram_middleGram_one, Matrix.neg_mul]
  rw [← Equiv.coe_refl, ← besselFrameMatrix_eq_submatrix] at hc
  calc (ωᴴ * J * g).submatrix id besselFrame
      = (-cᴴ * (besselFrameMatrixᴴ * ((1 - J) * y⁻¹.val.val * g))).submatrix id besselFrame := by
        congr 1
        rw [hω, conjTranspose_mul, Matrix.mul_assoc _ (y.val.val)ᴴ, hyJ, hc]
        simp [Matrix.mul_assoc, h1J]
    _ = -cᴴ * ((1 - J) * y⁻¹.val.val * g).submatrix besselFrame besselFrame := by
        rw [submatrix_mul _ _ id id besselFrame Function.bijective_id,
          besselFrameMatrix_conjTranspose_mul]
        simp

/-- The products of the columns of `ω` with the vectors at `g`, read as rows, are the conjugate
transpose of the products read as columns. -/
theorem conjTranspose_mul_splitGram_submatrix {n o : Type*}
    (ω : Matrix (BesselIndex r κ) n ℂ) (g : o → BesselIndex r κ) :
    (ωᴴ * J).submatrix id g = ((J * ω).submatrix g id)ᴴ := by
  rw [conjTranspose_submatrix, conjTranspose_mul, conjTranspose_splitGram_middleGram_one]

/-- **The products of the frame with `ω`.** If `y⁻¹ ω = (1 - J) f c`, then the products
`fᴴ J ω` of the frame `f` with the columns of `ω` are `-Qᴴ c`, where `Q = fᴴ (1 - J) y⁻¹ f`. -/
theorem submatrix_splitGram_mul_eq_neg {n : Type*} {y : G}
    {ω : Matrix (BesselIndex r κ) n ℂ} {c : Matrix (Fin (r + 1)) n ℂ}
    (hc : y⁻¹.val.val * ω = (1 - J) * ((1 : Matrix (BesselIndex r κ)
      (BesselIndex r κ) ℂ).submatrix id besselFrame * c)) :
    (J * ω).submatrix besselFrame id =
      -((((1 - J) * y⁻¹.val.val).submatrix besselFrame besselFrame)ᴴ * c) := by
  have h := conjTranspose_mul_splitGram_mul_submatrix_besselFrame hc 1
  rw [Matrix.mul_one, Matrix.mul_one, conjTranspose_mul_splitGram_submatrix] at h
  rw [← conjTranspose_conjTranspose ((J * ω).submatrix besselFrame id), h, conjTranspose_mul,
    conjTranspose_neg, conjTranspose_conjTranspose, Matrix.mul_neg]

/-- **The volume ratio modulo the shared vectors.** Let `γ, y` be isometries of `J`, let norm-one
pairs occur for `γ` from `j` and let `min r j ≤ i`. Let the columns of `ω` be vectors of
`y V₋ ∩ I^⊥` adapted to the subframe `e₀, …, e_{i-1}, z` (`IsBesselNegativeFrame`). Then the volume
ratio `besselFrameVolumeRatio γ y` is the modulus of the determinant of the products of `ω` with
`γ e₀, …, γ e_{i-1}, γ z`, divided by that of the products of `ω` with `e₀, …, e_{i-1}, z`. -/
theorem IsBesselNegativeFrame.besselFrameVolumeRatio_eq {hi : i ≤ r} {j : ℕ} {γ y : G}
    {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ} (hω : IsBesselNegativeFrame hi γ y ω)
    (hγ : BesselNormOnePairOccursFrom j γ.val.val) (hij : min r j ≤ i) :
    besselFrameVolumeRatio γ y =
      ‖((ωᴴ * J * γ.val.val).submatrix id (besselFrame ∘ besselSubframe hi)).det‖ /
        ‖((ωᴴ * J).submatrix id (besselFrame ∘ besselSubframe hi)).det‖ := by
  -- `Q g` holds the products of the frame `g f` with the basis `y (1 - J) f` of `y V₋`, and
  -- `N = (Q 1)⁻¹ Q γ` writes the projection of `γ f` in the basis given by the projection of `f`.
  -- The products of `ω` with any `g f` factor through `Q g`, and the shared vectors reduce
  -- `det N` to a determinant on the subframe.
  have hvol := isUnit_det_submatrix_one_sub_mul y
  rw [besselFrameVolumeRatio_eq_norm_det_div, besselFrameVolume_def]
  obtain ⟨hV, horth, hdet⟩ := hω
  obtain ⟨c, hc⟩ := exists_eq_one_sub_splitGram_mul_submatrix hV
  have h_key := conjTranspose_mul_splitGram_mul_submatrix_besselFrame hc
  generalize y⁻¹.val.val = Y at *
  generalize γ.val.val = Γ at *
  set e := besselSubframe hi
  let Q (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    ((1 - J) * Y * g).submatrix besselFrame besselFrame
  have hQ1 : IsUnit (Q 1).det := by simpa [Q] using hvol
  -- `A` holds the products of `ω` with the frame, `D` those with the subframe.
  set A := (ωᴴ * J).submatrix id besselFrame with hA_def
  have hA : A = -cᴴ * Q 1 := by simpa [Q] using h_key 1
  have hsub {m k : Type} [Fintype k] (X : Matrix m k ℂ) (M : Matrix k (Fin (r + 1)) ℂ) :
      (X * M).submatrix id e = X * M.submatrix id e := by
    rw [submatrix_mul _ _ id id e Function.bijective_id, submatrix_id_id]
  set D := A.submatrix id e with hD_def
  have hD : IsUnit D.det := by simpa [hD_def, hA_def, isUnit_iff_ne_zero] using hdet
  set N := (Q 1)⁻¹ * Q Γ
  have h_num : (ωᴴ * J * Γ).submatrix id (besselFrame ∘ e) = A * N.submatrix id e := by
    have h := congrArg (·.submatrix id e) (h_key Γ)
    simp only [submatrix_submatrix, Function.comp_id] at h
    rw [h, hA, hsub (-cᴴ) (Q Γ), Matrix.mul_assoc, ← hsub (Q 1) N,
      mul_nonsing_inv_cancel_left _ _ hQ1]
  have hq : (D⁻¹ * A).submatrix id e = 1 := by
    rw [hsub D⁻¹ A, ← hD_def, nonsing_inv_mul _ hD]
  -- `Q Γ x'` and `Q 1 x` are the products of `γ f x' = f x` with `y (1 - J) f`.
  have hN {x x' : Fin (r + 1) → ℂ}
      (hshare : besselFrameMatrix *ᵥ x = Γ.submatrix id besselFrame *ᵥ x') :
      N *ᵥ x' = x := by
    have hQ (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
        Q g = ((1 - J) * Y).submatrix besselFrame id * g.submatrix id besselFrame :=
      submatrix_mul _ _ _ id _ Function.bijective_id
    have hQx : Q Γ *ᵥ x' = Q 1 *ᵥ x := by
      rw [hQ, hQ, ← mulVec_mulVec, ← hshare, ← mul_besselFrameMatrix 1, Matrix.one_mul,
        mulVec_mulVec]
    simpa [N, nonsing_inv_mul _ hQ1] using congrArg ((Q 1)⁻¹ *ᵥ ·) hQx
  have h_det := norm_det_eq_norm_det_mul_submatrix (N := N) hq fun b hb ↦ by
    obtain ⟨x, x', hshare, hxlast, hnorm, hx'b, habove⟩ :=
      hγ.exists_mulVec_eq_of_notMem_range_besselSubframe hij hb
    exact ⟨x, x', hN (by simpa [besselFrameMatrix_eq_submatrix] using hshare),
      by rw [← mulVec_mulVec, horth x x' hxlast hshare, mulVec_zero],
      hnorm, hx'b, habove⟩
  have hD' : (ωᴴ * J).submatrix id (besselFrame ∘ e) = D := by
    rw [hD_def, hA_def, submatrix_submatrix, Function.comp_id]
  calc _ = ‖(Q Γ).det‖ / ‖(Q 1).det‖ := by simp [Q]
    _ = ‖N.det‖ := by simp [N, det_mul, det_nonsing_inv, div_eq_inv_mul]
    _ = _ := h_det
    _ = _ := by
      rw [h_num, hD']
      simp [Matrix.mul_assoc, det_nonsing_inv, div_eq_inv_mul]

end TauCeti
