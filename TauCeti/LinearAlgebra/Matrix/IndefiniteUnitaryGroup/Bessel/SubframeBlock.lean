/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors
import TauCeti.LinearAlgebra.Matrix.CornerMinor

/-!
# The block of the frame products at a subframe

Let `J` be the split form of `r` hyperbolic planes, a positive part `X₀` and one vector `z` of
norm `-1`, with frame `f = (e₀, …, e_{r-1}, z)`, and let `Z = fᴴ J γ f` be the matrix of the
products of the frame with its image under `γ`. If norm-one pairs occur for `γ` from `i ≤ r`, the
spans of `f` and of the image `γ f'` of the subframe `f' = (e₀, …, e_{i-1}, z)` share a vector
`f x = γ f' c` with `c = 1` at `z`, and its coefficient `x_z` has norm `1`. Expanding along it, if
norm-one pairs occur for `γ` from `j ≤ r + 1`, the determinant of the block of `Z` at the subframe
`(e₀, …, e_{i-1}, z)`, `i = min r j`, has the modulus of the leading principal minor of order `j`
of `Z`.

## Main results

* `TauCeti.BesselNormOnePairOccursFrom.exists_mulVec_besselSubframe_eq`: the shared vector
  through the image of the subframe.
* `TauCeti.norm_det_submatrix_besselSubframe_frameGram`: the determinant of the block of `Z` at
  the subframe has the modulus of the leading principal minor of order `j` of `Z`.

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

/-- A vector that vanishes off the subframe indices is the extension of its restriction to them. -/
private theorem one_submatrix_mulVec_comp_besselSubframe (hi : i ≤ r) {x' : Fin (r + 1) → ℂ}
    (hx' : ∀ b ∉ Set.range (besselSubframe hi), x' b = 0) :
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).submatrix id (besselSubframe hi) *ᵥ
      (x' ∘ besselSubframe hi) = x' := by
  ext b
  by_cases hb : b ∈ Set.range (besselSubframe hi)
  · obtain ⟨l, rfl⟩ := hb
    simp [mulVec, dotProduct, Matrix.one_apply, (besselSubframe_injective hi).eq_iff]
  · rw [hx' b hb, mulVec, dotProduct]
    exact Finset.sum_eq_zero fun l _ ↦
      mul_eq_zero_of_left (Matrix.one_apply_ne fun h ↦ hb ⟨l, h.symm⟩) _

/-- If a combination `f x` of the frame is a combination `γ f x'` of its image under `γ`, then
`|x_z| = |x'_z|`, as `γ` preserves the form. -/
private theorem star_mul_self_last_eq_of_mulVec_eq {γ : G} {x x' : Fin (r + 1) → ℂ}
    (h : F *ᵥ x = γ.val.val.submatrix id besselFrame *ᵥ x') :
    star (x (Fin.last r)) * x (Fin.last r) = star (x' (Fin.last r)) * x' (Fin.last r) := by
  have hform (w : Fin (r + 1) → ℂ) :
      star (F *ᵥ w) ⬝ᵥ J *ᵥ F *ᵥ w = -(star (w (Fin.last r)) * w (Fin.last r)) := by
    simpa using star_mulVec_dotProduct_splitGram_mulVec_besselFrame (R := ℂ) (κ := κ) (N := 1) w
  have hγF : γ.val.val.submatrix id besselFrame = γ.val.val * F := by
    simpa using (mul_submatrix_one (Equiv.refl _) besselFrame γ.val.val).symm
  have h1 := hform x
  rw [h, hγF, ← mulVec_mulVec, mem_unitaryGroupOf_iff_forall_dotProduct.mp γ.property,
    hform] at h1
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
  -- `x'` vanishes off the subframe, so it is the extension of `c = x' ∘ besselSubframe hi`.
  set c : Fin (i + 1) → ℂ := x' ∘ besselSubframe hi
  have hc := one_submatrix_mulVec_comp_besselSubframe hi (x' := x') fun b hb ↦ by
    obtain ⟨hle, hne⟩ := not_or.1 ((mem_range_besselSubframe_iff hi).not.1 hb)
    rw [hx' b (not_lt.1 hle), Pi.single_eq_of_ne hne]
  have hEγ : γ.val.val.submatrix id besselFrame *
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).submatrix id (besselSubframe hi) =
        γ.val.val.submatrix id (besselFrame ∘ besselSubframe hi) := by
    simpa using mul_submatrix_one (Equiv.refl _) (besselSubframe hi)
      (γ.val.val.submatrix id besselFrame)
  have hEZ : frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val *
      (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).submatrix id (besselSubframe hi) =
        (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) := by
    simpa using mul_submatrix_one (Equiv.refl _) (besselSubframe hi)
      (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val)
  have hγF : γ.val.val.submatrix id besselFrame = γ.val.val * F := by
    simpa using (mul_submatrix_one (Equiv.refl _) besselFrame γ.val.val).symm
  -- The products of the frame with `γ f x' = f x` are `(0, …, 0, -x_z)`.
  have hZ : frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val *ᵥ x' =
      Pi.single (Fin.last r) (-x (Fin.last r)) := by
    have h := frameColumns_gram (ϱ := r) (middleGram (κ := κ) (1 : ℂ)) γ.val.val
    have hs := besselFrame_selfGram (R := ℂ) (ϱ := r) (κ := κ) (N := 1)
    simp only [Equiv.coe_refl] at h hs
    rw [← h, ← mulVec_mulVec, ← hγF, ← hxx', mulVec_mulVec, hs, single_mulVec, neg_one_mul]
    -- `Pi.single` is `Function.update 0` by definition.
    rfl
  refine ⟨x, c, ?_, by simpa [c] using hx'z, ?_, ?_⟩
  · have h2 : ((‖x (Fin.last r)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def,
        star_mul_self_last_eq_of_mulVec_eq hxx', hx'z, star_one, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)
  · rw [hxx', ← hc, mulVec_mulVec, hEγ]
  · ext l
    have h1 := congrFun hZ (besselSubframe hi l)
    rw [← hc, mulVec_mulVec, hEZ] at h1
    -- The rows of the block are the rows of `Z.submatrix id (besselSubframe hi)` at the subframe.
    refine h1.trans ?_
    induction l using Fin.lastCases with
    | last => simp
    | cast l =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne, besselSubframe_castSucc,
        Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne]

/-- **The block of the frame products at the subframe.** Let norm-one pairs occur for `γ` from
`j ≤ r + 1` and let `i = min r j`. The determinant of the block of `Z = fᴴ J γ f` at the subframe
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
    rw [← h_update, det_eq_mul_det_submatrix_castSucc_of_col _ fun a ha ↦ by
      simp [Pi.single_eq_of_ne ha], h_minor]
    simp [hx]
  · obtain rfl : r = i := (hij.trans (min_eq_left h_top.le)).symm
    obtain rfl : j = r + 1 := le_antisymm hj h_top
    have h_id : Fin.castLE hj = id := funext fun _ ↦ Fin.ext rfl
    rw [besselSubframe_self, h_id]

end TauCeti
