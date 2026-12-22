/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The block of the frame products at a subframe

Let `J` be the split form of `r` hyperbolic planes, a positive part `X₀` and one vector `z` of
norm `-1`, with frame `f = (e₀, …, e_{r-1}, z)`, and let `Z = fᴴ J γ f` be the matrix of the
products of the frame with its image under `γ`. If norm-one pairs occur for `γ` from `j`, the
spans of `f` and `γ f` share vectors with prescribed coefficients in `γ f` at the indices from `j`
on (`TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_of_le`). For `j = i ≤ r` one of them
is a combination `γ f' c` of the image of the subframe `f' = (e₀, …, e_{i-1}, z)` with `c = 1` at
`z`, and its coefficient at `z` in `f` has norm `1`. Expanding along it, the block of `Z` at the
subframe has the modulus of the leading principal minor of order `j` of `Z`.

## Main results

* `TauCeti.besselSubframe_injective`, `TauCeti.besselSubframe_self`: the subframe indices are
  distinct, and at `i = r` they are all the indices of the frame.
* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_eq_of_le`: shared vectors with prescribed
  coefficients from `j` on.
* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_besselSubframe_eq`: the shared vector
  through the image of the subframe.
* `TauCeti.norm_det_submatrix_besselSubframe_frameGram`: the determinant of the block of `Z` at
  the subframe `e₀, …, e_{i-1}, z`, `i = min r j`, has the modulus of the leading principal minor
  of order `j` of `Z`.

Adapted from `New.Filling.exists_frameImage_eq_of_pairOccursAt`
(`src/New/Spanning/Unfolding/Link.lean`) and from
`New.RealPlace.exists_common_vector_of_normOnePairOccursFrom` and
`New.RealPlace.norm_det_subframeBlock` (`src/New/Spanning/RemainingTerms/OneRealPlace.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean.
-/

public section

open Matrix

namespace TauCeti

section Pairs

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

/-- If norm-one pairs occur for `γ` from `j`, then for every `v` a combination `x` of the frame
`f` equals a combination `x'` of `γ f` whose coefficients agree with `v` at the indices from `j`
on. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_eq_of_le {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} (hγ : BesselNormOnePairOccursFrom j γ)
    (v : Fin (ϱ + 1) → R) :
    ∃ x x' : Fin (ϱ + 1) → R,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧ ∀ a : Fin (ϱ + 1), j ≤ a → x' a = v a := by
  -- Descending induction on `k`: the coefficients at the indices `a ≥ k` are corrected one by one,
  -- as the shared vector at `k` has `x' k = 1` and no coefficients above `k`.
  suffices h : ∀ k : Fin (ϱ + 2), ∃ x x' : Fin (ϱ + 1) → R,
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
        γ.submatrix id besselFrame *ᵥ x' ∧
      ∀ a : Fin (ϱ + 1), k ≤ a.castSucc → j ≤ a → x' a = v a by
    obtain ⟨x, x', hxx', h⟩ := h 0
    exact ⟨x, x', hxx', fun a ha ↦ h a (Fin.zero_le _) ha⟩
  intro k
  induction k using Fin.reverseInduction with
  | last => exact ⟨0, 0, by simp, fun a ha ↦ absurd ha (not_le.2 a.castSucc_lt_last)⟩
  | cast k ih =>
    obtain ⟨x, x', hxx', h⟩ := ih
    by_cases hk : j ≤ k
    · obtain ⟨X, X', hXX', -, hX'k, habove⟩ := hγ.exists_mulVec_eq hk
      refine ⟨x + (v k - x' k) • X, x' + (v k - x' k) • X',
        by simp only [mulVec_add, mulVec_smul, hxx', hXX'], fun a hka ha ↦ ?_⟩
      obtain rfl | hlt := eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.1 hka)
      · simp [hX'k]
      · simp [h a (Fin.succ_le_castSucc_iff.2 hlt) ha, (habove a hlt).2]
    · refine ⟨x, x', hxx', fun a hka ha ↦ h a (Fin.succ_le_castSucc_iff.2 ?_) ha⟩
      refine lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.1 hka) ?_
      rintro rfl
      exact hk ha

end Pairs

variable {r i : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J
local notation "F" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) id
  (besselFrame (ϱ := r) (κ := κ))

/-- The indices of the subframe `e₀, …, e_{i-1}, z` in the frame are distinct. -/
theorem besselSubframe_injective (hi : i ≤ r) : Function.Injective (besselSubframe hi) := by
  intro l l' h
  induction l using Fin.lastCases with
  | last =>
    induction l' using Fin.lastCases with
    | last => rfl
    | cast l' =>
      have := l'.isLt
      simp [Fin.ext_iff] at h
      omega
  | cast l =>
    induction l' using Fin.lastCases with
    | last =>
      have := l.isLt
      simp [Fin.ext_iff] at h
      omega
    | cast l' => simpa [Fin.ext_iff] using h

/-- The value of the form of `J` at a combination `f x` of the frame is `-|x_z|²`. -/
private theorem star_mulVec_dotProduct_splitGram_mulVec (x : Fin (r + 1) → ℂ) :
    star (F *ᵥ x) ⬝ᵥ J *ᵥ F *ᵥ x = -(star (x (Fin.last r)) * x (Fin.last r)) := by
  have h := besselFrame_selfGram (R := ℂ) (ϱ := r) (κ := κ) (N := 1)
  simp only [Equiv.coe_refl] at h
  rw [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, h, single_mulVec]
  simp [dotProduct, Function.update_apply]

/-- If norm-one pairs occur for `γ` from `i ≤ r`, the spans of the frame `f` and of the image
`γ f' c` of the subframe `f' = (e₀, …, e_{i-1}, z)` share a vector `f x = γ f' c` with `c = 1` at
`z` and `|x_z| = 1`. The block of `Z = fᴴ J γ f` at the subframe takes `c` to
`(0, …, 0, -x_z)`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_besselSubframe_eq {γ : G} (hi : i ≤ r)
    (hγ : BesselNormOnePairOccursFrom i γ.val.val) :
    ∃ (x : Fin (r + 1) → ℂ) (c : Fin (i + 1) → ℂ), ‖x (Fin.last r)‖ = 1 ∧ c (Fin.last i) = 1 ∧
      γ.val.val.submatrix id (besselFrame ∘ besselSubframe hi) *ᵥ c = F *ᵥ x ∧
      (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
        (besselSubframe hi) *ᵥ c = Pi.single (Fin.last i) (-x (Fin.last r)) := by
  obtain ⟨x, x', hxx', hx'⟩ := hγ.exists_mulVec_eq_of_le (Pi.single (Fin.last r) 1)
  have hx'z : x' (Fin.last r) = 1 := by simpa using hx' (Fin.last r) (by simpa using hi)
  -- `x'` is supported on the subframe, so it is the extension of `c = x' ∘ besselSubframe hi`.
  set c : Fin (i + 1) → ℂ := x' ∘ besselSubframe hi
  have hc : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).submatrix id (besselSubframe hi) *ᵥ c =
      x' := by
    ext b
    by_cases hb : b ∈ Set.range (besselSubframe hi)
    · obtain ⟨l, rfl⟩ := hb
      simp [mulVec, dotProduct, Matrix.one_apply, (besselSubframe_injective hi).eq_iff, c]
    · obtain ⟨hle, hne⟩ := not_or.1 ((mem_range_besselSubframe_iff hi).not.1 hb)
      have hb0 : x' b = 0 := by
        rw [hx' b (not_lt.1 hle), Pi.single_eq_of_ne hne]
      have hsum : ∀ l, (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) b (besselSubframe hi l) = 0 :=
        fun l ↦ Matrix.one_apply_ne fun h ↦ hb ⟨l, h.symm⟩
      rw [hb0]
      rw [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_left (hsum l) _
  have hγc : γ.val.val.submatrix id (besselFrame ∘ besselSubframe hi) *ᵥ c =
      γ.val.val.submatrix id besselFrame *ᵥ x' := by
    rw [← hc, mulVec_mulVec]
    congr 1
    ext a l
    simp [Matrix.mul_apply, Matrix.one_apply]
  -- `|x_z| = |x'_z| = 1`, as `γ` preserves the form.
  have hγF : γ.val.val.submatrix id besselFrame = γ.val.val * F := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hnorm : star (x (Fin.last r)) * x (Fin.last r) = 1 := by
    have h := star_mulVec_dotProduct_splitGram_mulVec (r := r) (κ := κ) x
    have hγJ : (γ.val.val)ᴴ * J * γ.val.val = J := by
      simpa [Matrix.mul_assoc] using unitaryGroupOf.conjTranspose_mul_mul_mul_cancel γ
        (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
    rw [hxx', hγF, ← mulVec_mulVec, ← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, hγJ,
      star_mulVec_dotProduct_splitGram_mulVec, hx'z] at h
    simpa using h.symm
  -- The products of the frame with `γ f x' = f x` are `(0, …, 0, -x_z)`.
  have hZ : frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val *ᵥ x' =
      Pi.single (Fin.last r) (-x (Fin.last r)) := by
    have h := frameColumns_gram (ϱ := r) (middleGram (κ := κ) (1 : ℂ)) γ.val.val
    have hs := besselFrame_selfGram (R := ℂ) (ϱ := r) (κ := κ) (N := 1)
    simp only [Equiv.coe_refl] at h hs
    rw [← h, ← mulVec_mulVec, ← hγF, ← hxx', mulVec_mulVec, hs, single_mulVec, neg_one_mul]
    -- `Pi.single` is `Function.update 0` by definition.
    rfl
  have hZE : frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val *
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).submatrix id (besselSubframe hi) =
      (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) := by
    simpa using mul_submatrix_one (Equiv.refl _) (besselSubframe hi)
      (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val)
  refine ⟨x, c, ?_, by simpa [c] using hx'z, hγc.trans hxx'.symm, ?_⟩
  · have h2 : ((‖x (Fin.last r)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
      exact hnorm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)
  · ext l
    have h1 := congrFun hZ (besselSubframe hi l)
    rw [← hc, mulVec_mulVec, hZE] at h1
    -- The rows of the block are the rows of `Z.submatrix id (besselSubframe hi)` at the subframe.
    refine h1.trans ?_
    induction l using Fin.lastCases with
    | last => simp
    | cast l =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne, besselSubframe_castSucc,
        Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne]

/-- The subframe at `i = r` is the whole frame. -/
theorem besselSubframe_self : besselSubframe (le_refl r) = id := by
  ext l
  induction l using Fin.lastCases with
  | last => simp
  | cast l => simp

/-- **The block of the frame products at the subframe.** Let norm-one pairs occur for `γ` from
`j ≤ r + 1` and let `i = min r j`. The block of `Z = fᴴ J γ f` at the subframe
`e₀, …, e_{i-1}, z` has the modulus of the leading principal minor of order `j` of `Z`. -/
theorem norm_det_submatrix_besselSubframe_frameGram {γ : G} {j : ℕ}
    (hγ : BesselNormOnePairOccursFrom j γ.val.val) (hj : j ≤ r + 1) (hi : i ≤ r)
    (hij : i = min r j) :
    ‖((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
      (besselSubframe hi)).det‖ =
      ‖((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (Fin.castLE hj)
        (Fin.castLE hj)).det‖ := by
  set Z := frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val
  obtain h_low | h_top := le_or_gt j r
  · obtain rfl : i = j := hij.trans (min_eq_right h_low)
    obtain ⟨x, c, hx, hc, -, hBc⟩ := hγ.exists_mulVec_besselSubframe_eq hi
    set B := Z.submatrix (besselSubframe hi) (besselSubframe hi)
    -- By Cramer's rule, as `c = 1` at the last index, replacing the last column of `B` by `B c`
    -- leaves the determinant unchanged.
    have h_update : (B.updateCol (Fin.last i) (Pi.single (Fin.last i) (-x (Fin.last r)))).det =
        B.det := by
      rw [← cramer_apply, ← hBc, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
        smul_mulVec, one_mulVec, Pi.smul_apply, hc, smul_eq_mul, mul_one]
    have h_minor : (B.updateCol (Fin.last i) (Pi.single (Fin.last i) (-x (Fin.last r)))).submatrix
        Fin.castSucc Fin.castSucc = Z.submatrix (Fin.castLE hj) (Fin.castLE hj) := by
      ext a b
      simp [B]
    rw [← h_update, det_succ_column _ (Fin.last i), Fin.sum_univ_castSucc]
    simp [h_minor, hx]
  · obtain rfl : r = i := (hij.trans (min_eq_left h_top.le)).symm
    obtain rfl : j = r + 1 := le_antisymm hj h_top
    have h_id : Fin.castLE hj = id := funext fun _ ↦ Fin.ext rfl
    rw [besselSubframe_self, h_id]

end TauCeti
