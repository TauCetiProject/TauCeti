/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.CellRank
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Discriminant
public import TauCeti.LinearAlgebra.Span.LeadingPairs
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.RowPad

/-!
# Cell ranks of Bessel translates whose flags climb

Let `J` be the split form of `ϱ` hyperbolic planes and the middle block `diag(1_κ, -N)`, with
frame `f = (e₀, …, e_{ϱ-1}, z)`, and let `γ` preserve `J`. Say that the flags of `f` and `γ f`
*climb* if every pair of leading coefficients `(a, b)` of a common vector at an index also occurs at
the next index. Here this is a hypothesis. It holds as soon as, for every relation `f x = γ f y`
vanishing above an index and every linear form `m` killing the frames up to it, the coefficients
shifted up by one index pair equally with `m` and `m γ`
(`TauCeti.besselPairsClimb_of_forall_sum_mul_eq`, a statement over any field);
`TauCeti.besselPairsClimb_of_addChar` derives that from the agreement of a nontrivial additive
character at the simple-root sums of unipotent elements.

Under this hypothesis, and when `diag(1_κ, N)` is anisotropic:

* a pair occurring at an index occurs at every later index (`TauCeti.BesselPairsClimb.mono`);
* the leading coefficients `a, b` of a common vector have equal norms, `a * star a = b * star b`
  (`TauCeti.mul_star_eq_of_pairOccursInColumnsAt_besselFrame`), as the last frame vector `z` has
  norm `-N` in both frames;
* a nonzero common vector `f x = γ f y` has nonzero coordinates `x l` and `y l` in both frames at
  some index `l` from which norm-one pairs occur
  (`TauCeti.exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq`);
* if `j ≤ ϱ` is the least index from which norm-one pairs occur, the leading minor `δ_j(γ)` of the
  frame Gram matrix is nonzero (`TauCeti.frameMinor_ne_zero_of_isLeast`), through two facts that
  need no climbing: a vector `y` without `z`-coefficient whose first `j` rows of `Z y` vanish has
  `Z y = 0` (`TauCeti.frameGram_mulVec_eq_zero_of_besselNormOnePairOccursFrom`), and then `γ f y`
  lies in the span of `f`
  (`TauCeti.exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero`);
* if moreover the frame discriminant vanishes, `γ` has a cell rank
  (`TauCeti.exists_besselHasCellRank_of_besselFrameDiscriminant_eq_zero`).

## References

Adapted from `New.Filling.CharsAgree.mul_star_eq_of_pairOccursAt`,
`New.Filling.CharsAgree.mul_star_eq_of_isTopIndex`,
`New.Filling.CharsAgree.mul_star_ne_zero_of_isTopIndex`,
`New.Filling.CharsAgree.exists_coords_ne_zero_of_common_vector`,
`New.Filling.CharsAgree.leadingMinor_ne_zero` and `New.Filling.CharsAgree.exists_hasCellRank`
(`src/New/Spanning/Unfolding/Climbing.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. There the climbing step is derived from
the agreement of the characters of a rational element of the unitary group over a CM field; here it
is a hypothesis on a matrix preserving the split form.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : K} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K}

section Pairs

/-- A relation between the frame and its image under `γ`, read as families of vectors, is the
equation `f x = γ f y` of matrices. -/
theorem sum_smul_besselFrame_eq_iff (x y : Fin (ϱ + 1) → K) :
    (∑ i, x i • ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ i) =
        ∑ i, y i • (γ.submatrix id besselFrame)ᵀ i ↔
      besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) := by
  rw [mulVec_mulVec, besselFrameMatrix_eq_submatrix, mul_submatrix_one]
  simp only [mulVec_eq_sum, op_smul_eq_smul, Equiv.coe_refl, Equiv.refl_symm, Function.id_comp]

variable (γ) in
/-- The flags of the frame `f` and of its image `γ f` *climb* if every pair `(a, b)` of leading
coefficients of a common vector at an index `i` also occurs at the index `i + 1`. -/
def BesselPairsClimb : Prop :=
  ∀ (a b : K) (i : Fin ϱ),
    PairOccursInColumnsAt
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
        (γ.submatrix id besselFrame)ᵀ i.castSucc a b →
      PairOccursInColumnsAt
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
        (γ.submatrix id besselFrame)ᵀ i.succ a b

omit [Fintype κ] in
/-- Unfolding `TauCeti.BesselPairsClimb`. -/
theorem besselPairsClimb_iff : BesselPairsClimb γ ↔
    ∀ (a b : K) (i : Fin ϱ),
      PairOccursInColumnsAt
          ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
          (γ.submatrix id besselFrame)ᵀ i.castSucc a b →
        PairOccursInColumnsAt
          ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
          (γ.submatrix id besselFrame)ᵀ i.succ a b :=
  Iff.rfl

omit [Fintype κ] in
/-- If the flags of `f` and `γ f` climb, a pair occurring at `j` occurs at every `l ≥ j`
(`Fin.monotone_iff_le_succ`). -/
theorem BesselPairsClimb.mono (hclimb : BesselPairsClimb γ) {a b : K} {j l : Fin (ϱ + 1)}
    (hjl : j ≤ l)
    (h : PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ j a b) :
    PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ l a b :=
  (Fin.monotone_iff_le_succ (f := fun i ↦ PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ i a b)).2 (hclimb a b) hjl h

/-- A pair occurs at `j` exactly when `f x = γ f y` for coefficients `x`, `y` vanishing above
`j` with `x j = a` and `y j = b`. -/
theorem pairOccursInColumnsAt_besselFrame_iff {j : Fin (ϱ + 1)} {a b : K} :
    PairOccursInColumnsAt
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
        (γ.submatrix id besselFrame)ᵀ j a b ↔
      ∃ x y : Fin (ϱ + 1) → K,
      besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) ∧ x j = a ∧ y j = b ∧
        ∀ i, j < i → x i = 0 ∧ y i = 0 :=
  pairOccursInColumnsAt_iff_exists_sum_eq.trans <| exists₂_congr fun x y ↦
    and_congr (sum_smul_besselFrame_eq_iff x y) (by simp only [not_le])

/-- The flags of `f` and `γ f` climb as soon as, for every relation `f x = γ f y` vanishing above
`j` and every linear form `m` killing `f_i` and `γ f_i` for `i ≤ j`, the coefficients shifted up by
one index pair equally with `m`: `Σ_a x_a m(f_{a+1}) = Σ_a y_a (m γ)(f_{a+1})`. -/
theorem besselPairsClimb_of_forall_sum_mul_eq
    (h : ∀ (j : Fin ϱ) (x y : Fin (ϱ + 1) → K) (m : BesselIndex ϱ κ → K),
      besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) →
      (∀ i, j.castSucc < i → x i = 0) → (∀ i, j.castSucc < i → y i = 0) →
      (∀ i < j.succ, m (besselFrame i) = 0) → (∀ i < j.succ, (m ᵥ* γ) (besselFrame i) = 0) →
      ∑ a : Fin ϱ, x a.castSucc * m (besselFrame a.succ) =
        ∑ a : Fin ϱ, y a.castSucc * (m ᵥ* γ) (besselFrame a.succ)) :
    BesselPairsClimb γ := by
  intro a b j hj
  refine hj.succ_of_forall_dual_apply_shift_eq fun x y hxy hxy₀ ℓ hv hw ↦ ?_
  -- The linear form `ℓ` is `z ↦ m ⬝ᵥ z` for the row of its values on the standard basis.
  set m : BesselIndex ϱ κ → K := fun k ↦ ℓ fun k' ↦ if k = k' then 1 else 0
  have hℓ (z : BesselIndex ϱ κ → K) : ℓ z = m ⬝ᵥ z := by
    rw [LinearMap.pi_apply_eq_sum_univ ℓ z]
    simp only [dotProduct, smul_eq_mul, mul_comm, m]
  have hvm (i : Fin (ϱ + 1)) :
      ℓ (((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ i) =
        m (besselFrame i) := by
    simp [hℓ, dotProduct, Matrix.one_apply]
  have hwm (i : Fin (ϱ + 1)) : ℓ ((γ.submatrix id besselFrame)ᵀ i) = (m ᵥ* γ) (besselFrame i) := by
    simp [hℓ, vecMul, dotProduct]
  simp only [hvm, hwm]
  exact h j x y m ((sum_smul_besselFrame_eq_iff x y).1 hxy) (fun i hi ↦ (hxy₀ i hi).1)
    (fun i hi ↦ (hxy₀ i hi).2) (fun i hi ↦ hvm i ▸ hv i hi) fun i hi ↦ hwm i ▸ hw i hi

end Pairs

section Star

variable [StarRing K]

/-- If `f x = γ f y` for an isometry `γ` of `J` and `N ≠ 0`, the `z`-coefficients of the two
sides have equal norms: `z` has norm `-N` in both frames. -/
theorem mul_star_last_eq_of_besselFrameMatrix_mulVec_eq (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {x y : Fin (ϱ + 1) → K} (hxy : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y)) :
    x (Fin.last ϱ) * star (x (Fin.last ϱ)) = y (Fin.last ϱ) * star (y (Fin.last ϱ)) := by
  have hform (z : Fin (ϱ + 1) → K) := star_mulVec_dotProduct_splitGram_mulVec_besselFrame
    (κ := κ) (N := N) z
  simp only [← besselFrameMatrix_eq_submatrix] at hform
  have hx := hform x
  have hγy : star (γ *ᵥ (besselFrameMatrix *ᵥ y)) ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ
      (γ *ᵥ (besselFrameMatrix *ᵥ y)) =
        star (besselFrameMatrix (κ := κ) *ᵥ y) ⬝ᵥ splitGram ϱ (middleGram N) *ᵥ
          (besselFrameMatrix *ᵥ y) := by
    rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, hγ]
  rw [hxy, hγy, hform, neg_inj] at hx
  exact mul_left_cancel₀ hN (by linear_combination -hx)

/-- If the flags of `f` and `γ f` climb, a pair `(a, b)` occurring at some index has
`a * star a = b * star b`: it occurs at the last index, where the coefficients are those of `z`. -/
theorem mul_star_eq_of_pairOccursInColumnsAt_besselFrame (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ)
    {j : Fin (ϱ + 1)} {a b : K}
    (h : PairOccursInColumnsAt
      ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame)ᵀ
      (γ.submatrix id besselFrame)ᵀ j a b) :
    a * star a = b * star b := by
  obtain ⟨x, y, hxy, rfl, rfl, -⟩ :=
    pairOccursInColumnsAt_besselFrame_iff.1 (hclimb.mono (Fin.le_last j) h)
  exact mul_star_last_eq_of_besselFrameMatrix_mulVec_eq hN hγ hxy

/-- If the flags of `f` and `γ f` climb and `j` is the least index from which norm-one pairs
occur, a common vector `f x = γ f y` with `x ≠ 0` has nonzero coordinates `x l` and `y l` at some
index `l ≥ j`. -/
theorem exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq (hN : N ≠ 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ)
    {j : ℕ} (hj : IsLeast {i | BesselNormOnePairOccursFrom i γ} j) {x y : Fin (ϱ + 1) → K}
    (hxy : besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y)) (hx : x ≠ 0) :
    ∃ l : Fin (ϱ + 1), j ≤ l ∧ x l ≠ 0 ∧ y l ≠ 0 := by
  obtain ⟨l, hne, -, hl⟩ := exists_pairOccursInColumnsAt_of_sum_eq
    ((sum_smul_besselFrame_eq_iff x y).2 hxy) (.inl hx)
  have hnorm := mul_star_eq_of_pairOccursInColumnsAt_besselFrame hN hγ hclimb hl
  have hxl : x l ≠ 0 := fun h0 ↦ by
    obtain h | h := hne
    · exact h h0
    · exact h (by simpa [h0] using hnorm.symm)
  have hyl : y l ≠ 0 := fun h0 ↦ hxl (by simpa [h0] using hnorm)
  -- Scaled by `(y l)⁻¹`, the pair at `l` is `(ζ, 1)`; it occurs from `l` on and `ζ * star ζ = 1`.
  have hζ := hl.mul_left (y l)⁻¹
  rw [inv_mul_cancel₀ hyl] at hζ
  refine ⟨l, hj.2 (besselNormOnePairOccursFrom_iff.2 ⟨_, ?_, fun b hb ↦
    hclimb.mono (Fin.le_iff_val_le_val.2 hb) hζ⟩), hxl, hyl⟩
  simpa using mul_star_eq_of_pairOccursInColumnsAt_besselFrame hN hγ hclimb hζ

/-- The frame Gram matrix of `γ` is `fᴴ J (γ f)`, for the frame matrix `f`. -/
theorem frameGram_eq_conjTranspose_besselFrameMatrix_mul (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) :
    frameGram T γ =
      (besselFrameMatrix (κ := κ) (K := K))ᴴ * splitGram ϱ T *
        (γ * besselFrameMatrix (ϱ := ϱ) (κ := κ) (K := K)) := by
  rw [besselFrameMatrix_eq_submatrix, conjTranspose_submatrix, conjTranspose_one,
    ← Matrix.mul_assoc, mul_submatrix_one, Matrix.mul_assoc, one_submatrix_mul, submatrix_submatrix]
  ext a b
  simp

/-- Let `γ` preserve `J` and let norm-one pairs occur for `γ` from `j`. If `y` has no
`z`-coefficient and the rows of `Z y` below `j` vanish, `Z` the frame Gram matrix of `γ`, then
`Z y = 0`: the row `b ≥ j` is the pairing of `γ f y` with the shared vector at `b`, which is
`-(star x'_z * N * y_z) = 0`. -/
theorem frameGram_mulVec_eq_zero_of_besselNormOnePairOccursFrom
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N)) {j : ℕ}
    (hpairs : BesselNormOnePairOccursFrom j γ) {y : Fin (ϱ + 1) → K}
    (hlast : y (Fin.last ϱ) = 0)
    (hlow : ∀ a : Fin (ϱ + 1), (a : ℕ) < j → (frameGram (middleGram N) γ *ᵥ y) a = 0) :
    frameGram (middleGram N) γ *ᵥ y = 0 := by
  set Z := frameGram (middleGram N) γ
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
    obtain ⟨x, x', hxx', rfl, -, habove⟩ :=
      pairOccursInColumnsAt_besselFrame_iff.1 (hpair b (not_lt.1 hbj))
    have hpairing : star x ⬝ᵥ Z *ᵥ y = 0 := by
      rw [show Z = _ from frameGram_eq_conjTranspose_besselFrameMatrix_mul (middleGram N),
        star_dotProduct_conjTranspose_mul_mul_mulVec, ← mulVec_mulVec, hxx',
        ← star_dotProduct_conjTranspose_mul_mul_mulVec, hγ,
        ← star_dotProduct_conjTranspose_mul_mul_mulVec, besselFrameMatrix_selfGram]
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and, hlast]
    rw [dotProduct, Fintype.sum_eq_single b fun a hab ↦ ?_] at hpairing
    · exact (mul_eq_zero.1 hpairing).resolve_left
        (star_ne_zero.2 (left_ne_zero_of_mul_eq_one hc))
    · obtain hlt | hgt := hab.lt_or_gt
      · rw [ih a (by omega), mul_zero]
      · rw [Pi.star_apply, (habove a hgt).1, star_zero, zero_mul]

/-- Let `diag(1_κ, N)` be anisotropic with `N` self-adjoint and let `γ` preserve `J`. If `Z y = 0`
for the frame Gram matrix `Z` of `γ`, then `γ f y` is a combination `f x` of the frame: it has no
`e*`-coordinates, and by the norm identity no coordinates in `X₀`. -/
theorem exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero (hN : star N = N)
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    {y : Fin (ϱ + 1) → K} (hZ : frameGram (middleGram N) γ *ᵥ y = 0) :
    ∃ x, besselFrameMatrix *ᵥ x = γ *ᵥ (besselFrameMatrix *ᵥ y) := by
  have hZ' : frameGram (middleGram N) γ *ᵥ y = Pi.single (Fin.last ϱ) 0 := by
    rw [hZ, Pi.single_zero]
  have hnorm := mul_star_dotProduct_eq_of_frameGram_mulVec_eq_single hN hγ hZ'
  set w := γ *ᵥ (besselFrameMatrix *ᵥ y)
  -- `N (⟨w₀, w₀⟩ + N * star y_z * y_z) = 0`, so the anisotropy kills `w₀` (and `y_z`).
  set w₀ : κ → K := fun i ↦ w (.inr (.inl (.inl i)))
  have h : star w₀ ⬝ᵥ w₀ + N * (star (y (Fin.last ϱ)) * y (Fin.last ϱ)) = 0 :=
    isLeftRegular_of_anisotropic_middleGram_neg hpos (by linear_combination hnorm)
  have hv := hpos (Sum.elim w₀ fun _ ↦ y (Fin.last ϱ)) (by
    rw [← h]
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, mul_left_comm])
  exact ⟨w ∘ besselFrame, besselFrameMatrix_mulVec_comp_besselFrame
    (apply_eStar_eq_zero_of_frameGram_mulVec_eq_single (middleGram N) hZ')
    fun i ↦ by simpa using congr_fun hv (.inl i)⟩

/-- Let the flags of `f` and `γ f` climb, let `diag(1_κ, N)` be anisotropic with `N` self-adjoint,
and let `j ≤ ϱ` be the least index from which norm-one pairs occur. Then the leading minor
`δ_j(γ)` of the frame Gram matrix is nonzero. -/
theorem frameMinor_ne_zero_of_isLeast (hN : star N = N)
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ) {j : Fin (ϱ + 2)}
    (hj : IsLeast {i | BesselNormOnePairOccursFrom i γ} j) (hjϱ : (j : ℕ) ≤ ϱ) :
    frameMinor (middleGram N) γ j ≠ 0 := by
  have hreg := isLeftRegular_of_anisotropic_middleGram_neg hpos
  -- Otherwise some `y ≠ 0` vanishes from `j` on, and `(Z y) a = 0` for `a < j`.
  intro h0
  rw [frameMinor_def, ← det_rowPad_lt j.is_le] at h0
  obtain ⟨y, hy0, hy⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨hlow, hhigh⟩ := (rowPad_mulVec_eq_iff _ _ _).1 hy
  -- Then `Z y = 0`, so `γ f y = f x` is a common vector, nonzero as `γ` and `f` are injective.
  obtain ⟨x, hxy⟩ := exists_besselFrameMatrix_mulVec_eq_of_frameGram_mulVec_eq_zero hN hpos hγ
    (frameGram_mulVec_eq_zero_of_besselNormOnePairOccursFrom hγ hj.1
      (hhigh _ (by simpa using hjϱ)) fun a ha ↦ by simpa using hlow a ha)
  have hx : x ≠ 0 := fun h ↦ hy0 <| funext fun b ↦ by
    have hEy : besselFrameMatrix *ᵥ y = 0 :=
      mulVec_injective_of_conjTranspose_mul_splitGram_middleGram_mul_eq hreg hγ
        (by rw [mulVec_zero, ← hxy, h, mulVec_zero])
    rw [← besselFrameMatrix_mulVec_apply_besselFrame (κ := κ) y b, hEy, Pi.zero_apply,
      Pi.zero_apply]
  obtain ⟨l, hjl, -, hyl⟩ :=
    exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq hreg.ne_zero hγ hclimb hj hxy hx
  exact hyl (hhigh l (not_lt.2 hjl))

/-- **Existence of the cell rank.** Let the flags of the frame `f` and of `γ f` climb, let
`diag(1_κ, N)` be anisotropic with `N` self-adjoint, and let the frame discriminant of `γ` vanish.
Then `γ` has a cell rank: the least `j` from which norm-one pairs occur. -/
theorem exists_besselHasCellRank_of_besselFrameDiscriminant_eq_zero (hN : star N = N)
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γᴴ * splitGram ϱ (middleGram N) * γ = splitGram ϱ (middleGram N))
    (hclimb : BesselPairsClimb γ) (hdisc : besselFrameDiscriminant N γ = 0) :
    ∃ j : Fin (ϱ + 2), BesselHasCellRank N j γ := by
  classical
  have hN0 : N ≠ 0 := (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero
  -- Norm-one pairs occur from `ϱ + 1` on, as no index reaches it; take the least such index.
  have hex : ∃ i, BesselNormOnePairOccursFrom i γ :=
    ⟨ϱ + 1, besselNormOnePairOccursFrom_iff.2
      ⟨1, by simp, fun b hb ↦ absurd hb (not_le.2 b.isLt)⟩⟩
  have hj : IsLeast {i | BesselNormOnePairOccursFrom i γ} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hi ↦ Nat.find_min' hex hi⟩
  -- The two frames share a nonzero vector, so the least index is at most `ϱ`.
  obtain ⟨v, ⟨x, rfl⟩, ⟨y, hxy⟩, hv⟩ : ∃ v ∈ (besselFrameMatrix (ϱ := ϱ) (κ := κ)).mulVecLin.range,
      v ∈ (γ * besselFrameMatrix).mulVecLin.range ∧ v ≠ 0 := by
    have h := (besselFrameDiscriminant_eq_zero_iff_not_disjoint hN hpos hγ).1 hdisc
    rw [Submodule.disjoint_def] at h
    push Not at h
    exact h
  simp only [mulVecLin_apply, ← mulVec_mulVec] at hxy hv
  have hx : x ≠ 0 := fun h ↦ hv (by rw [h, mulVec_zero])
  obtain ⟨l, hjl, -⟩ :=
    exists_le_and_ne_zero_of_besselFrameMatrix_mulVec_eq hN0 hγ hclimb hj hxy.symm hx
  have hjϱ : Nat.find hex ≤ ϱ := hjl.trans (Nat.lt_succ_iff.1 l.isLt)
  refine ⟨⟨Nat.find hex, by omega⟩, ⟨hj.1, ?_, ?_⟩⟩
  · exact frameMinor_ne_zero_of_isLeast hN hpos hγ hclimb hj hjϱ
  · exact iff_of_false (by simpa using hjϱ) (not_not.2 hdisc)

end Star

end TauCeti
