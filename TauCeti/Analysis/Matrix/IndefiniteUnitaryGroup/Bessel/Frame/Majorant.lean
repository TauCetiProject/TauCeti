/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Triangular
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SubframeBlock
public import TauCeti.Analysis.Matrix.HuaIntegral.Rectangular
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.NearTerm
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Inverse

/-!
# An integrable majorant of the weight of Schur's test at one real place

Let `J` be the split form of `r` hyperbolic planes, a positive part `X₀ = ℂ^κ` and one vector `z`
of norm `-1`, with frame `f = (e₀, …, e_{r-1}, z)`. For `γ, y` in its unitary group, the ratio
`ν_γ(y)` of the volumes of the projections of `γ f` and `f` to `y V₋` is bounded below through a
triangular frame `(ω, L)` at `y` (`Bessel/Frame/Triangular.lean`). This file bounds the last
column of `L`, and assembles the bound into an integrable majorant of `ν_γ(y) ^ (-(k + i))` along
the affine moves of the `X₀`-parts of the image of the subframe, with Hua's integral.

## Main results

* `TauCeti.IsBesselTriangularFrame.submatrix_splitGram_mul_sub_eq_zero`: the products of the frame
  with the columns of `γ f' B⁻¹ L - ω` vanish.
* `TauCeti.IsBesselTriangularFrame.sq_norm_apply_last_eq`: at the lower levels,
  `|L_zz|² = 1 + |v|²`, `v` the `X₀`-part of the last column of `γ f' B⁻¹ L - ω`.
* `TauCeti.IsBesselTriangularFrame.norm_apply_last_le_of_mem_besselU`: at the top level,
  `|L_zz| ≤ |(u y)⁻¹ z|` for `u` in the unipotent Bessel group.
* `TauCeti.IsBesselTriangularFrame.sq_norm_apply_last_le`: at all levels,
  `|L_zz|² ≤ θ ^ (2 (j - i)) |1 + |v|²|` when `|(u y)⁻¹ z| ≤ θ`.
* `TauCeti.one_add_mul_conjTranspose_submatrix_besselSubframe_eq`: along the affine moves,
  `1 + D Dᴴ` is `1 + v vᴴ` plus the Gram matrix of an affine family in the move.
* `TauCeti.exists_majorant_besselFrameVolumeRatio_inv_pow`: the integrable majorant.

Adapted from `New.RealPlace.IsTriangularBasis.norm_last_le`,
`New.RealPlace.IsTriangularBasis.norm_last_sq_eq_one_add_dotProduct_differenceX₀`,
`New.RealPlace.IsTriangularBasis.norm_last_sq_le`, `New.RealPlace.differenceX₀_eq_add` and
`New.RealPlace.exists_majorant_volumeRatio_inv_pow`
(`src/New/Spanning/RemainingTerms/OneRealPlace.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean. Here the Bessel length is replaced by the length of `(u y)⁻¹ z` for one `u` in
the unipotent Bessel group, the quantity that the bound for the last column uses.
-/

public section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace TauCeti

variable {r i : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J
local notation "F" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) id
  (besselFrame (ϱ := r) (κ := κ))

/-- **The frame products of the difference vanish.** Let `B` be the block of `Z = fᴴ J γ f` at the
subframe `f' = (e₀, …, e_{i-1}, z)`, and let `(ω, L)` be a triangular frame at `y` whose products
with `f` are the columns of `Z` at the subframe times `B⁻¹`. Then the products of the frame `f`
with the columns of `γ f' B⁻¹ L - ω` vanish. -/
theorem IsBesselTriangularFrame.submatrix_splitGram_mul_sub_eq_zero {hi : i ≤ r} {γ y : G}
    {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}
    (h : IsBesselTriangularFrame y
      ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) *
        ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
          (besselSubframe hi))⁻¹) ω L) :
    let B := (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
      (besselSubframe hi)
    (J * (γ.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi) * (B⁻¹ * L) - ω)).submatrix besselFrame id = 0 := by
  intro B
  set Z := frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val
  set V : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ :=
    γ.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi)
  -- The products of the frame with `V = γ f'` are the columns of `Z` at the subframe.
  have hVZ : (J * V).submatrix besselFrame id = Z.submatrix id (besselSubframe hi) := by
    have hE := mul_submatrix_one (Equiv.refl _) (besselFrame ∘ besselSubframe hi)
      (J * γ.val.val)
    simp only [Equiv.coe_refl] at hE
    simp only [V, ← Matrix.mul_assoc, hE]
    ext a l
    simp [Z]
  have hB : IsUnit B.det := isUnit_det_of_mul_nonsing_inv_mulVec_injective h.mulVec_injective
  refine submatrix_mul_sub_eq_zero_of_submatrix_mul_eq h.products_eq ?_ hB
  rw [hVZ, Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.mul_one]

/-- **The last column at the lower levels.** Let norm-one pairs occur for `γ` from `i ≤ r`, let
`B` be the block of `Z = fᴴ J γ f` at the subframe `f' = (e₀, …, e_{i-1}, z)`, let `(ω, L)` be a
triangular frame at `y` whose products with `f` are the columns of `Z` at the subframe times `B⁻¹`,
and let `v` be the part in `X₀` of the last column of `γ f' B⁻¹ L - ω`. Then
`|L_zz|² = 1 + |v|²`. -/
theorem IsBesselTriangularFrame.sq_norm_apply_last_eq {hi : i ≤ r} {γ y : G}
    {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}
    (h : IsBesselTriangularFrame y
      ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) *
        ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
          (besselSubframe hi))⁻¹) ω L)
    (hγ : BesselNormOnePairOccursFrom i γ.val.val) :
    let B := (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
      (besselSubframe hi)
    let D := (γ.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi) * (B⁻¹ * L) - ω).submatrix
        (fun k : κ ↦ Sum.inr (Sum.inl (Sum.inl k))) id
    ((‖L (Fin.last i) (Fin.last i)‖ ^ 2 : ℝ) : ℂ) =
      1 + star (D.col (Fin.last i)) ⬝ᵥ D.col (Fin.last i) := by
  intro B D
  set V : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ :=
    γ.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi)
  set M := V * (B⁻¹ * L) - ω with hM_def
  -- `B` is invertible, as the products of a triangular frame have independent columns.
  have hB : IsUnit B.det := isUnit_det_of_mul_nonsing_inv_mulVec_injective h.mulVec_injective
  -- The frame products of `M` vanish.
  have hM : (J * M).submatrix besselFrame id = 0 := h.submatrix_splitGram_mul_sub_eq_zero
  -- Work with the last columns `a = ω e`, `a' = ω' e` and `d = a' - a`, and the form `q` of `J`.
  set e : Fin (i + 1) → ℂ := Pi.single (Fin.last i) 1
  set a := ω *ᵥ e
  set a' := V *ᵥ (B⁻¹ *ᵥ (L *ᵥ e))
  set d := M *ᵥ e
  have hd : d = a' - a := by
    simp only [d, a, a', hM_def, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  -- The last column of `L` is `L_zz e`.
  have hLe : L *ᵥ e = Pi.single (Fin.last i) (L (Fin.last i) (Fin.last i)) := by
    ext l
    rw [mulVec_single_one]
    induction l using Fin.lastCases with
    | last => simp
    | cast l =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last l).ne]
      exact h.isLowerTriangular (OrderDual.toDual_lt_toDual.2 (Fin.castSucc_lt_last l))
  -- `a'` is a multiple of the shared vector `f x = γ f' c`.
  obtain ⟨x, c, hx, -, hVc, hBc⟩ := hγ.exists_mulVec_besselSubframe_eq hi
  have hx0 : x (Fin.last r) ≠ 0 := fun h0 ↦ by simp [h0] at hx
  set t : ℂ := -L (Fin.last i) (Fin.last i) / x (Fin.last r)
  have hBt : B⁻¹ *ᵥ (L *ᵥ e) = t • c := by
    have h1 : B *ᵥ (t • c) = L *ᵥ e := by
      rw [mulVec_smul, hBc, hLe, ← Pi.single_smul, smul_eq_mul]
      congr 1
      simp only [t]
      field_simp
    rw [← h1, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
  have hV : V = γ.val.val.submatrix id (besselFrame ∘ besselSubframe hi) := by
    simpa using mul_submatrix_one (Equiv.refl _) (besselFrame ∘ besselSubframe hi) γ.val.val
  have ha' : a' = t • (F *ᵥ x) := by
    simp only [a', hBt, mulVec_smul, hV, hVc]
  -- The frame products of `d` vanish, so `q (f x, d) = 0`.
  have hFd : star (F *ᵥ x) ⬝ᵥ J *ᵥ d = 0 := by
    rw [Matrix.star_mulVec_dotProduct]
    have h0 : Fᴴ *ᵥ (J *ᵥ d) = 0 := by
      ext b
      have hb := congrFun₂ hM b (Fin.last i)
      simp only [submatrix_apply, id_eq, Matrix.zero_apply] at hb
      have hF : (Fᴴ *ᵥ (J *ᵥ d)) b = (J *ᵥ d) (besselFrame b) := by
        simp [mulVec, dotProduct, Matrix.one_apply]
      -- `d` is `M *ᵥ e` by its definition.
      rw [hF, show d = M *ᵥ e from rfl, mulVec_mulVec, mulVec_single_one]
      exact hb
    rw [h0, dotProduct_zero]
  have hq₁ : star a' ⬝ᵥ J *ᵥ d = 0 := by
    rw [ha', star_smul, smul_dotProduct, hFd, smul_zero]
  have hq₂ : star d ⬝ᵥ J *ᵥ a' = 0 := by
    have hJ : IsHermitian J := isHermitian_hyperbolicGram (isHermitian_middleGram (star_one ℂ))
    rw [← hJ.star_dotProduct_mulVec_comm, hq₁, star_zero]
  -- `q (a', a') = -|L_zz|²`.
  have hxz : star (x (Fin.last r)) * x (Fin.last r) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hx]
    simp
  have hq₃ : star a' ⬝ᵥ J *ᵥ a' =
      -(star (L (Fin.last i) (Fin.last i)) * L (Fin.last i) (Fin.last i)) := by
    have ht : star t * t =
        star (L (Fin.last i) (Fin.last i)) * L (Fin.last i) (Fin.last i) := by
      simp only [t, star_div₀, star_neg, neg_div, neg_mul_neg, div_mul_div_comm, hxz, div_one]
    have hform : star (F *ᵥ x) ⬝ᵥ J *ᵥ F *ᵥ x = -(star (x (Fin.last r)) * x (Fin.last r)) := by
      simpa using star_mulVec_dotProduct_splitGram_mulVec_besselFrame (R := ℂ) (κ := κ) (N := 1) x
    rw [ha', star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, hform, hxz, smul_eq_mul,
      smul_eq_mul, ← ht]
    ring
  -- `q (a, a) = -1` and `q (d, d) = |v|²`.
  have hq₄ : star a ⬝ᵥ J *ᵥ a = -1 := by
    have h1 := Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec ω J ω e e
    rw [h.gram_eq_neg_one] at h1
    refine h1.symm.trans ?_
    simp [e]
  have hq₅ : star d ⬝ᵥ J *ᵥ d = star (D.col (Fin.last i)) ⬝ᵥ D.col (Fin.last i) := by
    have h1 := Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec M J M e e
    rw [conjTranspose_mul_splitGram_mul_of_besselFrame_orthogonal M hM,
      Matrix.star_dotProduct_conjTranspose_mul_mulVec] at h1
    refine h1.symm.trans ?_
    rw [mulVec_single_one]
  -- Expand `q (a, a)` with `a = a' - d`.
  have hexp : star a ⬝ᵥ J *ᵥ a = star a' ⬝ᵥ J *ᵥ a' - star a' ⬝ᵥ J *ᵥ d -
      star d ⬝ᵥ J *ᵥ a' + star d ⬝ᵥ J *ᵥ d := by
    rw [show a = a' - d by rw [hd]; abel]
    simp only [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  rw [hq₄, hq₃, hq₁, hq₂, hq₅] at hexp
  have hL : ((‖L (Fin.last i) (Fin.last i)‖ ^ 2 : ℝ) : ℂ) =
      star (L (Fin.last i) (Fin.last i)) * L (Fin.last i) (Fin.last i) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hL]
  linear_combination hexp

/-- **The last column at the top level.** Let `(ω, L)` be a triangular frame at `y` whose products
with the frame `f` are the columns of `L`, and let `u` be in the unipotent Bessel group. Then
`|L_zz|` is at most the length of `(u y)⁻¹ z`. -/
theorem IsBesselTriangularFrame.norm_apply_last_le_of_mem_besselU {y u : G}
    {ω : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (h : IsBesselTriangularFrame y 1 ω L) (hu : u ∈ besselU r (middleGram (κ := κ) (1 : ℂ))) :
    ‖L (Fin.last r) (Fin.last r)‖ ≤
      ‖WithLp.toLp 2 (((u * y)⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
        (besselFrame (Fin.last r)))‖ := by
  -- `w = u⁻¹ z` is `z` plus a combination of the `e_a`, whose products with `ω_z` vanish.
  set w : BesselIndex r κ → ℂ :=
    (u⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col (besselFrame (Fin.last r))
  have hw : ((u * y)⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
      (besselFrame (Fin.last r)) = y⁻¹.val.val *ᵥ w := by
    rw [_root_.mul_inv_rev]
    ext k
    simp [w, Matrix.mul_apply, mulVec, dotProduct]
  have hu' := (TauCeti.mem_besselU_iff_forall_le _ _).1 (inv_mem hu)
  have hprod (b : Fin (r + 1)) (l : Fin (r + 1)) : (J * ω) (besselFrame b) l = L b l := by
    simpa using congrFun₂ h.products_eq b l
  have hwz : w (besselFrame (Fin.last r)) = 1 := (hu' _ _ le_rfl).trans (one_apply_eq _)
  have hw0 (k : BesselIndex r κ) (hk : k ≠ besselFrame (Fin.last r))
      (hlev : r ≤ splitLevel k) : w k = 0 :=
    (hu' _ _ (by simpa using hlev)).trans (one_apply_ne hk)
  have hsum : star w ⬝ᵥ (J * ω).col (Fin.last r) = L (Fin.last r) (Fin.last r) := by
    rw [dotProduct, Finset.sum_eq_single (besselFrame (Fin.last r))]
    · rw [Pi.star_apply, hwz, star_one, one_mul, col_apply, hprod]
    · intro k _ hk
      rcases k with a | k | a
      · have h0 : (J * ω) (Sum.inl a) (Fin.last r) = 0 := by
          rw [← besselFrame_castSucc, hprod]
          exact h.isLowerTriangular (OrderDual.toDual_lt_toDual.2 (Fin.castSucc_lt_last a))
        rw [col_apply, h0, mul_zero]
      · rw [Pi.star_apply, hw0 _ hk (by simp), star_zero, zero_mul]
      · rw [Pi.star_apply, hw0 _ hk (by simp; omega), star_zero, zero_mul]
    · simp
  rw [hw, ← hsum]
  exact h.norm_star_dotProduct_col_le w (Fin.last r)

/-- **The last column.** Let norm-one pairs occur for `γ` from `j`, `i = min r j`, let `B` be the
block of `Z = fᴴ J γ f` at the subframe `f' = (e₀, …, e_{i-1}, z)`, let `(ω, L)` be a triangular
frame at `y` whose products with `f` are the columns of `Z` at the subframe times `B⁻¹`, and let
`v` be the part in `X₀` of the last column of `γ f' B⁻¹ L - ω`. If `u` is in the unipotent Bessel
group and `|(u y)⁻¹ z| ≤ θ`, then `|L_zz|² ≤ θ ^ (2 (j - i)) |1 + |v|²|`. -/
theorem IsBesselTriangularFrame.sq_norm_apply_last_le {hi : i ≤ r} {j : ℕ} {γ y u : G} {θ : ℝ}
    {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}
    (h : IsBesselTriangularFrame y
      ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) *
        ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
          (besselSubframe hi))⁻¹) ω L)
    (hγ : BesselNormOnePairOccursFrom j γ.val.val) (hij : i = min r j)
    (hu : u ∈ besselU r (middleGram (κ := κ) (1 : ℂ)))
    (hθ : ‖WithLp.toLp 2 (((u * y)⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
      (besselFrame (Fin.last r)))‖ ≤ θ) :
    let B := (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
      (besselSubframe hi)
    let D := (γ.val.val * (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi) * (B⁻¹ * L) - ω).submatrix
        (fun k : κ ↦ Sum.inr (Sum.inl (Sum.inl k))) id
    ‖L (Fin.last i) (Fin.last i)‖ ^ 2 ≤
      θ ^ (2 * (j - i)) * ‖1 + star (D.col (Fin.last i)) ⬝ᵥ D.col (Fin.last i)‖ := by
  intro B D
  obtain h_low | h_top := le_or_gt j r
  · have hji : i = j := hij.trans (min_eq_right h_low)
    have hA := h.sq_norm_apply_last_eq (by rw [hji]; exact hγ)
    rw [show j - i = 0 by omega, mul_zero, pow_zero, one_mul, ← hA, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · obtain rfl : i = r := hij.trans (min_eq_left h_top.le)
    -- `θ ≥ 1`, as the column `(u y)⁻¹ z` has form `-1`, and `|1 + |v|²| ≥ 1`.
    have hθ1 : 1 ≤ θ := (one_le_norm_col_besselFrame_last (u * y)⁻¹).trans hθ
    have hv1 : 1 ≤ ‖1 + star (D.col (Fin.last i)) ⬝ᵥ D.col (Fin.last i)‖ := by
      have h0 := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (D.col (Fin.last i)))).1
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.one_re]
      linarith
    -- At the top level the subframe is the whole frame, so the products are `1`.
    have hB : IsUnit B.det := isUnit_det_of_mul_nonsing_inv_mulVec_injective h.mulVec_injective
    have hZ : (frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).det ≠ 0 := by
      simpa [B] using hB.ne_zero
    have h' : IsBesselTriangularFrame y 1 ω L := by
      simpa [mul_nonsing_inv _ hZ.isUnit] using h
    calc ‖L (Fin.last i) (Fin.last i)‖ ^ 2 ≤ θ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((h'.norm_apply_last_le_of_mem_besselU hu).trans hθ) 2
      _ ≤ θ ^ (2 * (j - i)) := pow_le_pow_right₀ hθ1 (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hv1

/-- **The `X₀`-parts move affinely.** Let `B` be invertible and `L` lower triangular, and for `g`
in the group let `D_g` be the part in `X₀` of `g f' B⁻¹ L - ω`, `f' = (e₀, …, e_{i-1}, z)`. If the
part in `X₀` of `γ f'` is that of `γ₀ f'` plus `Aᴴ` times the first `i` rows of `B`, then
`1 + D_γ D_γᴴ = (1 + v vᴴ) + (L₁ᴴ A + C)ᴴ (L₁ᴴ A + C)`, with `v` the last column of `D_{γ₀}`, `C`
the conjugate transpose of its first `i` columns and `L₁` the leading block of `L`. -/
theorem one_add_mul_conjTranspose_submatrix_besselSubframe_eq (hi : i ≤ r) {γ γ₀ : G}
    {B L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ} (ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ)
    (hB : IsUnit B.det) (hL : L.IsLowerTriangular) (A : Fin i → κ → ℂ) :
    let x₀ : κ → BesselIndex r κ := fun k ↦ Sum.inr (Sum.inl (Sum.inl k))
    let F' := (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
      (besselFrame ∘ besselSubframe hi)
    let D₀ := (γ₀.val.val * F' * (B⁻¹ * L) - ω).submatrix x₀ id
    let M := (L.submatrix Fin.castSucc Fin.castSucc)ᴴ * of A + (D₀.submatrix id Fin.castSucc)ᴴ
    (γ.val.val * F').submatrix x₀ id = (γ₀.val.val * F').submatrix x₀ id +
        (of A)ᴴ * B.submatrix Fin.castSucc id →
      1 + (γ.val.val * F' * (B⁻¹ * L) - ω).submatrix x₀ id *
          ((γ.val.val * F' * (B⁻¹ * L) - ω).submatrix x₀ id)ᴴ =
        1 + vecMulVec (D₀.col (Fin.last i)) (star (D₀.col (Fin.last i))) + Mᴴ * M := by
  intro x₀ F' D₀ M hshift
  have hpart (g : G) : (g.val.val * F' * (B⁻¹ * L) - ω).submatrix x₀ id =
      (g.val.val * F').submatrix x₀ id * (B⁻¹ * L) - ω.submatrix x₀ id := by
    ext a b
    simp [x₀, Matrix.mul_apply]
  -- The first `i` rows of `B (B⁻¹ L)` are those of `L`.
  have hBL : B.submatrix Fin.castSucc id * (B⁻¹ * L) = L.submatrix Fin.castSucc id := by
    have h1 := submatrix_mul B (B⁻¹ * L) Fin.castSucc id id Function.bijective_id
    rw [submatrix_id_id, mul_nonsing_inv_cancel_left _ _ hB] at h1
    exact h1.symm
  have hD : (γ.val.val * F' * (B⁻¹ * L) - ω).submatrix x₀ id =
      D₀ + (of A)ᴴ * L.submatrix Fin.castSucc id := by
    rw [hpart, hshift, Matrix.add_mul, Matrix.mul_assoc (of A)ᴴ, hBL, show D₀ = _ from hpart γ₀]
    abel
  -- `D Dᴴ` splits off the last column of `D`, which is that of `D₀`, as `L` is lower triangular.
  have hcols (N : Matrix κ (Fin (i + 1)) ℂ) : N * Nᴴ =
      N.submatrix id Fin.castSucc * (N.submatrix id Fin.castSucc)ᴴ +
        vecMulVec (N.col (Fin.last i)) (star (N.col (Fin.last i))) := by
    ext a b
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, vecMulVec_apply]
  have hlast (a : Fin i) : L a.castSucc (Fin.last i) = 0 :=
    hL (OrderDual.toDual_lt_toDual.2 (Fin.castSucc_lt_last a))
  have hD' : (D₀ + (of A)ᴴ * L.submatrix Fin.castSucc id).submatrix id Fin.castSucc = Mᴴ := by
    ext a b
    simp [M, Matrix.mul_apply, add_comm, mul_comm]
  have hDv : (D₀ + (of A)ᴴ * L.submatrix Fin.castSucc id).col (Fin.last i) =
      D₀.col (Fin.last i) := by
    ext a
    simp [Matrix.mul_apply, hlast]
  rw [hD, hcols, hD', hDv, conjTranspose_conjTranspose]
  abel

/-- **The integral of the majorant.** Let `Gm` be positive definite, `k = card κ` be `0` or at
least `7`, and let `L` have invertible leading block `L₁` and `det L = det L₁ · L_zz`. If
`|det L| ≤ ρ ^ (i + 1)` and `|L_zz|² ≤ η |det Gm|`, then the integral over `A` of
`(2 ^ (i + 1) |det L|² / b) ^ (k + i) |det (Gm + (L₁ᴴ A + C)ᴴ (L₁ᴴ A + C))| ^ (-(k + i))` is at most
`(2 ρ²) ^ ((i + 1) i) (2 ^ (i + 1) η) ^ k / b ^ (k + i)`, by Hua's integral. -/
private theorem lintegral_ofReal_mul_norm_det_inv_pow_le {i : ℕ}
    (hk : Fintype.card κ = 0 ∨ 7 ≤ Fintype.card κ) {Gm : Matrix κ κ ℂ} (hG : Gm.PosDef)
    {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}
    (hdetL : L.det = (L.submatrix Fin.castSucc Fin.castSucc).det * L (Fin.last i) (Fin.last i))
    (hL₁ : (L.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) (C : Matrix (Fin i) κ ℂ)
    {b ρ η : ℝ} (hb : 0 < b) (hη : 0 ≤ η) (hdL : ‖L.det‖ ≤ ρ ^ (i + 1))
    (h_last : ‖L (Fin.last i) (Fin.last i)‖ ^ 2 ≤ η * ‖Gm.det‖) :
    ∫⁻ A : Fin i → κ → ℂ, ENNReal.ofReal ((2 ^ (i + 1) * ‖L.det‖ ^ 2 / b) ^ (Fintype.card κ + i) *
      ‖(Gm + ((L.submatrix Fin.castSucc Fin.castSucc)ᴴ * of A + C)ᴴ *
        ((L.submatrix Fin.castSucc Fin.castSucc)ᴴ * of A + C)).det‖⁻¹ ^ (Fintype.card κ + i)) ≤
      ENNReal.ofReal ((2 * ρ ^ 2) ^ ((i + 1) * i) * (2 ^ (i + 1) * η) ^ Fintype.card κ /
        b ^ (Fintype.card κ + i)) := by
  set k := Fintype.card κ
  set L₁ := L.submatrix Fin.castSucc Fin.castSucc
  set C₀ : ℝ := (2 ^ (i + 1) * ‖L.det‖ ^ 2 / b) ^ (k + i)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hBh : (L₁ᴴᴴ * L₁ᴴ).PosDef := by
    refine PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ?_)
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact (isUnit_iff_ne_zero.2 hL₁).star
  have hHua :=
    hG.lintegral_norm_det_add_conjTranspose_mul_inv_pow_le_rectangular_of_card_eq_zero_or_seven_le
      hBh C (r := k) le_rfl hk
  simp only [Fintype.card_fin] at hHua
  have hcont : Continuous fun A : Fin i → κ → ℂ ↦
      (Gm + (L₁ᴴ * of A + C)ᴴ * (L₁ᴴ * of A + C)).det := by fun_prop
  have hmeas := (hcont.measurable.norm.inv.pow_const (k + i)).ennreal_ofReal
  have hLL : ‖(L₁ᴴᴴ * L₁ᴴ).det‖ = ‖L₁.det‖ ^ 2 := by
    rw [conjTranspose_conjTranspose, det_mul, det_conjTranspose, norm_mul, norm_star, sq]
  have hdetL' : ‖L.det‖ = ‖L₁.det‖ * ‖L (Fin.last i) (Fin.last i)‖ := by rw [hdetL, norm_mul]
  have h_ratio : ‖L (Fin.last i) (Fin.last i)‖ ^ 2 / ‖Gm.det‖ ≤ η :=
    div_le_of_le_mul₀ (norm_nonneg _) hη h_last
  calc ∫⁻ A : Fin i → κ → ℂ, ENNReal.ofReal (C₀ *
        ‖(Gm + (L₁ᴴ * of A + C)ᴴ * (L₁ᴴ * of A + C)).det‖⁻¹ ^ (k + i))
      = ENNReal.ofReal C₀ * ∫⁻ A : Fin i → κ → ℂ, ENNReal.ofReal
          (‖(Gm + (L₁ᴴ * of A + C)ᴴ * (L₁ᴴ * of A + C)).det‖⁻¹ ^ (k + i)) := by
        simp_rw [ENNReal.ofReal_mul hC₀]
        exact lintegral_const_mul _ hmeas
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal
          (‖(L₁ᴴᴴ * L₁ᴴ).det‖⁻¹ ^ k * ‖Gm.det‖⁻¹ ^ k) := by gcongr
    _ = ENNReal.ofReal (C₀ * (‖(L₁ᴴᴴ * L₁ᴴ).det‖⁻¹ ^ k * ‖Gm.det‖⁻¹ ^ k)) :=
        (ENNReal.ofReal_mul hC₀).symm
    _ ≤ ENNReal.ofReal ((2 * ρ ^ 2) ^ ((i + 1) * i) * (2 ^ (i + 1) * η) ^ k / b ^ (k + i)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc C₀ * (‖(L₁ᴴᴴ * L₁ᴴ).det‖⁻¹ ^ k * ‖Gm.det‖⁻¹ ^ k)
            = (2 ^ (i + 1) * ‖L.det‖ ^ 2) ^ i *
                (2 ^ (i + 1) * (‖L (Fin.last i) (Fin.last i)‖ ^ 2 / ‖Gm.det‖)) ^ k /
                  b ^ (k + i) := by
              rw [hLL]
              simp only [C₀, hdetL', div_pow, inv_pow, mul_pow]
              field_simp
              ring
          _ ≤ (2 ^ (i + 1) * (ρ ^ (i + 1)) ^ 2) ^ i * (2 ^ (i + 1) * η) ^ k / b ^ (k + i) := by
              gcongr
          _ = _ := by ring

/-- **An integrable majorant of the weight of Schur's test at one real place.** Let `y` have all
`|y⁻¹ f_a| ≤ ρ`, let `u` be in the unipotent Bessel group with `|(u y)⁻¹ z| ≤ θ`, and let
`k = card κ` be `0` or at least `7`. Let norm-one pairs occur for `γ₀` from `j`, `i = min r j`, let
`Z = fᴴ J γ₀ f`, and let the block `B` of `Z` at the subframe `f' = (e₀, …, e_{i-1}, z)` be
invertible. There is a measurable `φ ≥ 0` on `(ℂ^κ)^i` with
`∫ φ ≤ (2 ρ²) ^ ((i + 1) i) · (2 ^ (i + 1) θ ^ (2 (j - i))) ^ k / |det B| ^ (k + i)` such that
`ν_γ(y) ^ (-(k + i)) ≤ φ A` for every `γ` with norm-one pairs from `j` and `fᴴ J γ f = Z` whose
image `γ f'` of the subframe has `X₀`-part that of `γ₀ f'` plus `Aᴴ` times the first `i` rows of
`B`. -/
theorem exists_majorant_besselFrameVolumeRatio_inv_pow {j : ℕ} (hi : i ≤ r) (hij : i = min r j)
    (hk : Fintype.card κ = 0 ∨ 7 ≤ Fintype.card κ) {y u : G} {ρ θ : ℝ}
    (hρ : ∀ a, ‖WithLp.toLp 2 ((y⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
      (besselFrame a))‖ ≤ ρ)
    (hu : u ∈ besselU r (middleGram (κ := κ) (1 : ℂ)))
    (hθ : ‖WithLp.toLp 2 (((u * y)⁻¹.val.val : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).col
      (besselFrame (Fin.last r)))‖ ≤ θ)
    {γ₀ : G} (hγ₀ : BesselNormOnePairOccursFrom j γ₀.val.val)
    (hδ : ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ₀.val.val).submatrix (besselSubframe hi)
      (besselSubframe hi)).det ≠ 0) :
    let Z := frameGram (middleGram (κ := κ) (1 : ℂ)) γ₀.val.val
    let B := Z.submatrix (besselSubframe hi) (besselSubframe hi)
    let X : G → Matrix κ (Fin (i + 1)) ℂ := fun γ ↦ (γ.val.val *
      (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id
        (besselFrame ∘ besselSubframe hi)).submatrix (fun k : κ ↦ Sum.inr (Sum.inl (Sum.inl k))) id
    ∃ φ : (Fin i → κ → ℂ) → ENNReal, Measurable φ ∧
      ∫⁻ A, φ A ≤ ENNReal.ofReal ((2 * ρ ^ 2) ^ ((i + 1) * i) *
        (2 ^ (i + 1) * θ ^ (2 * (j - i))) ^ Fintype.card κ / ‖B.det‖ ^ (Fintype.card κ + i)) ∧
      ∀ (γ : G) (A : Fin i → κ → ℂ), frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val = Z →
        BesselNormOnePairOccursFrom j γ.val.val →
        X γ = X γ₀ + (of A)ᴴ * B.submatrix Fin.castSucc id →
        ENNReal.ofReal ((besselFrameVolumeRatio γ y)⁻¹ ^ (Fintype.card κ + i)) ≤ φ A := by
  intro Z B X
  set k := Fintype.card κ
  set P := Z.submatrix id (besselSubframe hi) * B⁻¹
  -- The rows of `P` at the subframe form the identity, so `P` has independent columns.
  have hP1 : P.submatrix (besselSubframe hi) id = 1 :=
    submatrix_mul_nonsing_inv_submatrix (x := Z.submatrix id (besselSubframe hi)) hδ.isUnit
  obtain ⟨ω, L, h⟩ := exists_isBesselTriangularFrame y (mulVec_injective_of_submatrix_eq_one hP1)
  -- The leading block `L₁` of `L`, with `det L = det L₁ · L_zz`.
  set L₁ : Matrix (Fin i) (Fin i) ℂ := L.submatrix Fin.castSucc Fin.castSucc
  have hLlow (a b : Fin (i + 1)) (hab : a < b) : L a b = 0 :=
    h.isLowerTriangular (OrderDual.toDual_lt_toDual.2 hab)
  have hdetL : L.det = L₁.det * L (Fin.last i) (Fin.last i) := by
    rw [det_eq_mul_det_submatrix_castSucc_of_col L fun a ha ↦
      hLlow _ _ (lt_of_le_of_ne (Fin.le_last a) ha), mul_comm]
  have hL₁ : L₁.det ≠ 0 := by
    have hL := h.det_ne_zero
    rw [hdetL] at hL
    exact left_ne_zero_of_mul hL
  -- The data of the majorant: the `X₀`-parts `D₀` for `γ₀`, their last column `v`, `G = 1 + v vᴴ`
  -- and the affine family `A ↦ L₁ᴴ A + C`.
  set D₀ : Matrix κ (Fin (i + 1)) ℂ := (γ₀.val.val * (1 : Matrix (BesselIndex r κ)
    (BesselIndex r κ) ℂ).submatrix id (besselFrame ∘ besselSubframe hi) * (B⁻¹ * L) - ω).submatrix
      (fun k : κ ↦ Sum.inr (Sum.inl (Sum.inl k))) id
  set v : κ → ℂ := D₀.col (Fin.last i)
  set C : Matrix (Fin i) κ ℂ := (D₀.submatrix id Fin.castSucc)ᴴ
  set Gm : Matrix κ κ ℂ := 1 + vecMulVec v (star v)
  set C₀ : ℝ := (2 ^ (i + 1) * ‖L.det‖ ^ 2 / ‖B.det‖) ^ (k + i)
  have hG : Gm.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star v)
  have hdG : Gm.det = 1 + star v ⬝ᵥ v := by
    rw [show Gm = 1 + replicateCol Unit v * replicateRow Unit (star v) by
      rw [← vecMulVec_eq]]
    exact det_one_add_replicateCol_mul_replicateRow _ _
  have h_last : ‖L (Fin.last i) (Fin.last i)‖ ^ 2 ≤ θ ^ (2 * (j - i)) * ‖Gm.det‖ := by
    rw [hdG]
    exact h.sq_norm_apply_last_le hγ₀ hij hu hθ
  have hcont : Continuous fun A : Fin i → κ → ℂ ↦
      (Gm + (L₁ᴴ * of A + C)ᴴ * (L₁ᴴ * of A + C)).det := by fun_prop
  refine ⟨fun A ↦ ENNReal.ofReal (C₀ *
    ‖(Gm + (L₁ᴴ * of A + C)ᴴ * (L₁ᴴ * of A + C)).det‖⁻¹ ^ (k + i)), ?_, ?_, ?_⟩
  · exact ((hcont.measurable.norm.inv.pow_const _).const_mul _).ennreal_ofReal
  · -- Hua's integral, then the bounds for `det L` and for the last column.
    exact lintegral_ofReal_mul_norm_det_inv_pow_le hk hG hdetL hL₁ C (norm_pos_iff.2 hδ)
      ((even_two_mul _).pow_nonneg θ) (by simpa using h.norm_det_le hP1 fun _ ↦ hρ _) h_last
  · intro γ A hZγ hγ hshift
    have hγ' : IsBesselTriangularFrame y
        ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix id (besselSubframe hi) *
          ((frameGram (middleGram (κ := κ) (1 : ℂ)) γ.val.val).submatrix (besselSubframe hi)
            (besselSubframe hi))⁻¹) ω L := by
      rw [hZγ]
      exact h
    have hvol := hγ'.norm_det_mul_le_besselFrameVolumeRatio hγ hij.symm.le
    dsimp only at hvol
    rw [hZγ] at hvol
    have h_split := one_add_mul_conjTranspose_submatrix_besselSubframe_eq hi ω hδ.isUnit
      h.isLowerTriangular A hshift
    rw [h_split] at hvol
    have hν := besselFrameVolumeRatio_pos γ y
    have hpos : 0 < ‖(Gm + (L₁ᴴ * of A + C)ᴴ * (L₁ᴴ * of A + C)).det‖ := norm_pos_iff.2
      (hG.add_posSemidef (posSemidef_conjTranspose_mul_self _)).det_pos.ne'
    have h_inv : (besselFrameVolumeRatio γ y)⁻¹ ≤ 2 ^ (i + 1) * ‖L.det‖ ^ 2 / ‖B.det‖ *
        ‖(Gm + (L₁ᴴ * of A + C)ᴴ * (L₁ᴴ * of A + C)).det‖⁻¹ := by
      rw [← div_eq_mul_inv, div_div, inv_eq_one_div, div_le_div_iff₀ hν (by positivity), one_mul]
      exact hvol
    refine ENNReal.ofReal_le_ofReal ?_
    -- `C₀` is this power by its definition.
    rw [show C₀ = (2 ^ (i + 1) * ‖L.det‖ ^ 2 / ‖B.det‖) ^ (k + i) from rfl, ← mul_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hν.le) h_inv _

end TauCeti
