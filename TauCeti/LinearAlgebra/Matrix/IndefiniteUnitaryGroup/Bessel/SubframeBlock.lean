/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.LinearAlgebra.Matrix.CornerMinor

/-!
# The block of the frame products at a subframe

Let `J` be the split form of `r` hyperbolic planes, a positive part `X₀` and one vector `z` of
norm `-1`, with frame `f = (e₀, …, e_{r-1}, z)`, and let `Z = fᴴ J γ f` be the matrix of the
products of the frame with its image under `γ`. If norm-one pairs occur for `γ` from `i ≤ r`, the
spans of `f` and of the image `γ f'` of the subframe `f' = (e₀, …, e_{i-1}, z)` share a vector
`f x = γ f' c` with `c = 1` at `z`, and its coefficient `x_z` has norm `1`. Expanding along it, if
norm-one pairs occur for `γ` from `j ≤ r + 1`, the determinant of the block of `Z` at the subframe
`(e₀, …, e_{i-1}, z)`, `i = min r j`, has the modulus of the leading principal minor
`Matrix.frameMinor` of order `j` of `Z`.

## Main results

* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_besselSubframe_eq`: the shared vector
  through the image of the subframe.
* `TauCeti.norm_det_submatrix_besselSubframe_frameGram_eq_norm_frameMinor`: the determinant of the
  block of `Z` at the subframe has the modulus of the leading principal minor of order `j` of `Z`.

Adapted from `New.RealPlace.exists_common_vector_of_normOnePairOccursFrom` and
`New.RealPlace.norm_det_subframeBlock` (`src/New/Spanning/RemainingTerms/OneRealPlace.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean.
-/

public section

open Matrix

namespace TauCeti

variable {r i : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J
local notation "F" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) id
  (besselFrame (ϱ := r) (κ := κ))

/-- If a combination `f x` of the frame is the image `γ (f x')` of a combination of the frame,
then `|x_z| = |x'_z|`, as `γ` preserves the form. -/
private theorem star_mul_self_last_eq_of_mulVec_eq {γ : G} {x x' : Fin (r + 1) → ℂ}
    (h : F *ᵥ x = γ.val.val *ᵥ F *ᵥ x') :
    star (x (Fin.last r)) * x (Fin.last r) = star (x' (Fin.last r)) * x' (Fin.last r) := by
  have hform (w : Fin (r + 1) → ℂ) :
      star (F *ᵥ w) ⬝ᵥ J *ᵥ F *ᵥ w = -(star (w (Fin.last r)) * w (Fin.last r)) := by
    simpa using star_mulVec_dotProduct_splitGram_mulVec_besselFrame (R := ℂ) (κ := κ) (N := 1) w
  have h1 := hform x
  rw [h, mem_unitaryGroupOf_iff_forall_dotProduct.mp γ.property, hform] at h1
  exact neg_inj.1 h1.symm

/-- If norm-one pairs occur for `γ` from `i ≤ r`, the spans of the frame `f` and of the image
`γ f'` of the subframe `f' = (e₀, …, e_{i-1}, z)` share a vector `f x = γ f' c` with `c = 1` at
`z` and `|x_z| = 1`. The block of `Z = fᴴ J γ f` at the subframe takes `c` to
`(0, …, 0, -x_z)`. -/
theorem BesselNormOnePairOccursFrom.exists_mulVec_besselSubframe_eq {γ : G} (hi : i ≤ r)
    (hγ : BesselNormOnePairOccursFrom i γ.val.val) :
    ∃ (x : Fin (r + 1) → ℂ) (c : Fin (i + 1) → ℂ), ‖x (Fin.last r)‖ = 1 ∧ c (Fin.last i) = 1 ∧
      γ.val.val.submatrix id (besselFrame ∘ besselSubframe hi) *ᵥ c = F *ᵥ x ∧
      (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
        (besselSubframe hi) *ᵥ c = Pi.single (Fin.last i) (-x (Fin.last r)) := by
  obtain ⟨x, x', hxx', hx'⟩ := hγ.exists_mulVec_eq_and_apply_eq (Pi.single (Fin.last r) 1)
  have hx'z : x' (Fin.last r) = 1 := by simpa using hx' (Fin.last r) (by simpa using hi)
  -- `x'` vanishes off the subframe, so it is the extension by zero of `c = x' ∘ besselSubframe hi`.
  set c : Fin (i + 1) → ℂ := x' ∘ besselSubframe hi
  have hc : (besselSubframe hi).extend c 0 = x' := by
    ext b
    by_cases hb : b ∈ Set.range (besselSubframe hi)
    · obtain ⟨l, rfl⟩ := hb
      exact (besselSubframe_injective hi).extend_apply _ _ _
    · obtain ⟨hle, hne⟩ := not_or.1 ((mem_range_besselSubframe_iff hi).not.1 hb)
      rw [Function.extend_apply' _ _ _ hb, hx' b (not_lt.1 hle), Pi.single_eq_of_ne hne,
        Pi.zero_apply]
  have hγF : γ.val.val.submatrix id besselFrame = γ.val.val * F := by
    simpa using (mul_submatrix_one (Equiv.refl _) besselFrame γ.val.val).symm
  have hγx : F *ᵥ x = γ.val.val *ᵥ F *ᵥ x' := by rw [hxx', hγF, mulVec_mulVec]
  -- The products of the frame with `γ f x' = f x` are `(0, …, 0, -x_z)`.
  have hZ : frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val *ᵥ x' =
      Pi.single (Fin.last r) (-x (Fin.last r)) := by
    have h := frameColumns_gram (ϱ := r) (middleGram (κ := κ) (1 : ℂ)) γ.val.val
    have hs := besselFrame_selfGram (R := ℂ) (ϱ := r) (κ := κ) (N := 1)
    simp only [Equiv.coe_refl] at h hs
    rw [← h, ← mulVec_mulVec, ← mulVec_mulVec (M := γ.val.val), ← hγx, mulVec_mulVec, hs,
      single_mulVec_eq]
    ext b
    rcases eq_or_ne b (Fin.last r) with rfl | hb <;> simp [*]
  refine ⟨x, c, ?_, by simpa [c] using hx'z, ?_, ?_⟩
  · have h2 : ((‖x (Fin.last r)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def,
        star_mul_self_last_eq_of_mulVec_eq hγx, hx'z, star_one, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)
  · rw [hxx', ← hc, mulVec_extend_zero (besselSubframe_injective hi), submatrix_submatrix,
      Function.comp_id]
  · ext l
    have h1 := congrFun hZ (besselSubframe hi l)
    rw [← hc, mulVec_extend_zero (besselSubframe_injective hi)] at h1
    -- The rows of the block are the rows of `Z.submatrix id (besselSubframe hi)` at the subframe.
    refine h1.trans ?_
    induction l using Fin.lastCases with
    | last => simp
    | cast l =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne, besselSubframe_castSucc,
        Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne]

/-- **The block of the frame products at the subframe.** Let norm-one pairs occur for `γ` from
`j ≤ r + 1` and let `i = min r j`. The determinant of the block of `Z = fᴴ J γ f` at the subframe
`e₀, …, e_{i-1}, z` has the modulus of the leading principal minor `δ_j(γ)` of order `j` of
`Z`. -/
theorem norm_det_submatrix_besselSubframe_frameGram_eq_norm_frameMinor {γ : G} {j : ℕ}
    (hγ : BesselNormOnePairOccursFrom j γ.val.val) (hj : j ≤ r + 1) (hi : i ≤ r)
    (hij : i = min r j) :
    ‖((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
      (besselSubframe hi)).det‖ =
      ‖frameMinor (middleGram (κ := κ) (1 : ℂ)) γ.val.val ⟨j, Nat.lt_succ_of_le hj⟩‖ := by
  rw [frameMinor_def]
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
        smul_mulVec, one_mulVec]
      simp [hc]
    have h_minor : (B.updateCol (Fin.last i) (Pi.single (Fin.last i) (-x (Fin.last r)))).submatrix
        Fin.castSucc Fin.castSucc = Z.submatrix (Fin.castLE hj) (Fin.castLE hj) := by
      ext a b
      simp [B]
    rw [← h_update, det_eq_mul_det_submatrix_castSucc_of_col _ fun a ha ↦ by
      simp [Pi.single_eq_of_ne ha], h_minor]
    simp [hx]
  · obtain rfl : r = i := (hij.trans (min_eq_left h_top.le)).symm
    obtain rfl : j = r + 1 := le_antisymm hj h_top
    have h_id : Fin.castLE hj = id := funext fun _ ↦ Fin.ext rfl
    rw [besselSubframe_self, h_id]

end TauCeti
