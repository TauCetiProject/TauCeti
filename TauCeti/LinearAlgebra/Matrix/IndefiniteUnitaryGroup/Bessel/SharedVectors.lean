/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FrameVolume
public import TauCeti.LinearAlgebra.Span.LeadingPairs
import TauCeti.LinearAlgebra.Matrix.Determinant.SharedColumns

/-!
# The volume ratio of two Bessel frames modulo their shared vectors

Let `J` be the split form of `r` hyperbolic planes, a positive part `X₀` indexed by `κ` and one
vector `z` of norm `-1`, with frame `f = (e₀, …, e_{r-1}, z)`, and let `V₋` be the `-1`
eigenspace of `J`. For `γ, y` in the unitary group of `J`, `besselFrameVolumeRatio γ y` is the
ratio `ν_γ(y)` of the volumes of the projections of `γ f` and `f` to `y V₋`.

If the flags of `f` and `γ f` share vectors from index `j` on, with leading coefficients of norm
one (`TauCeti.BesselNormOnePairOccursFrom`), then `ν_γ(y)` can be computed on the subframe
`e₀, …, e_{i-1}, z`, `i = min r j`, in any family `ω` of vectors of `y V₋ ∩ I^⊥`, `I = A ∩ γ A`,
`A` the span of the `e_a`, that pairs perfectly with the subframe
(`TauCeti.IsBesselNegativeBasis.besselFrameVolumeRatio_eq`).

## Main definitions and results

* `TauCeti.BesselNormOnePairOccursFrom`: norm-one pairs occur for `γ` from index `j`.
* `TauCeti.besselSubframe`: the indices of the subframe `e₀, …, e_{i-1}, z` in the frame.
* `TauCeti.IsBesselNegativeBasis`: the columns of `ω` lie in `y V₋`, are orthogonal to `A ∩ γ A`
  and pair perfectly with the subframe.
* `TauCeti.IsBesselNegativeBasis.besselFrameVolumeRatio_eq`: the volume ratio modulo the shared
  vectors.

Adapted from `New.PairOccursAt` and `New.NormOnePairOccursFrom`
(`src/New/Spanning/Unfolding/Terms.lean`) and from `New.RealPlace.subframeIndex`,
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

end Pairs

section Subframe

variable {ϱ i : ℕ}

/-- The indices of the subframe `e₀, …, e_{i-1}, z` among those of the frame
`e₀, …, e_{ϱ-1}, z`. -/
def besselSubframe (hi : i ≤ ϱ) : Fin (i + 1) → Fin (ϱ + 1) :=
  Fin.snoc (fun l ↦ (Fin.castLE hi l).castSucc) (Fin.last ϱ)

/-- The subframe index of `l.castSucc` is the index of `e_l` in the frame. -/
@[simp] lemma besselSubframe_castSucc (hi : i ≤ ϱ) (l : Fin i) :
    besselSubframe hi l.castSucc = (Fin.castLE hi l).castSucc := by
  simp [besselSubframe]

/-- The last subframe index is the index of `z` in the frame. -/
@[simp] lemma besselSubframe_last (hi : i ≤ ϱ) : besselSubframe hi (Fin.last i) = Fin.last ϱ := by
  simp [besselSubframe]

/-- An index of the frame outside the subframe `e₀, …, e_{i-1}, z` is that of a vector `e_b` with
`i ≤ b < ϱ`. -/
lemma le_and_ne_last_of_notMem_range_besselSubframe {hi : i ≤ ϱ} {b : Fin (ϱ + 1)}
    (hb : b ∉ Set.range (besselSubframe hi)) : i ≤ b ∧ b ≠ Fin.last ϱ :=
  ⟨not_lt.1 fun h ↦ hb ⟨(⟨b, h⟩ : Fin i).castSucc,
      (besselSubframe_castSucc hi _).trans (by ext; simp)⟩,
    fun h ↦ hb ⟨Fin.last i, (besselSubframe_last hi).trans h.symm⟩⟩

end Subframe

variable {r i : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))
local notation "G" => unitaryGroupOf J

/-- The columns of `ω` are vectors of `y V₋ ∩ I^⊥` adapted to the subframe `e₀, …, e_{i-1}, z`,
where `V₋` is the `-1` eigenspace of `J`, `I = A ∩ γ A` and `A` is the span of the `e_a`: they lie
in `y V₋`, they are orthogonal for `J` to every vector of `A` that is the image under `γ` of a
combination of the frame, and their products with the subframe form an invertible matrix. The last
condition makes the columns linearly independent. The predicate does not require them to span
`y V₋ ∩ I^⊥`: they are meant as a basis of it when norm-one pairs occur for `γ` from `j` and
`i = min r j`, as in `IsBesselNegativeBasis.besselFrameVolumeRatio_eq`, but that theorem uses only
the three conditions. -/
structure IsBesselNegativeBasis (hi : i ≤ r) (γ y : G)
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
  · have hk := h (.inr (.inl (.inl k))) l
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at hk
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, self_eq_neg.1 hk]
  · cases u
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc,
      one_add_one_eq_two, mul_div_cancel₀]
  · have hb := h (.inl b) l
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at hb
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_castSucc, hb]

/-- **The volume ratio modulo the shared vectors.** Let `γ, y` be isometries of `J`, let norm-one
pairs occur for `γ` from `j` and put `i = min r j`. Let the columns of `ω` be vectors of
`y V₋ ∩ I^⊥` adapted to the subframe `e₀, …, e_{i-1}, z` (`IsBesselNegativeBasis`). Then the volume
ratio `besselFrameVolumeRatio γ y` is the modulus of the determinant of the products of `ω` with
`γ e₀, …, γ e_{i-1}, γ z`, divided by that of the products of `ω` with `e₀, …, e_{i-1}, z`. -/
theorem IsBesselNegativeBasis.besselFrameVolumeRatio_eq {hi : i ≤ r} {j : ℕ} {γ y : G}
    {ω : Matrix (BesselIndex r κ) (Fin (i + 1)) ℂ} (hω : IsBesselNegativeBasis hi γ y ω)
    (hγ : BesselNormOnePairOccursFrom j γ.val.val) (hij : i = min r j) :
    besselFrameVolumeRatio γ y =
      ‖((ωᴴ * J * γ.val.val).submatrix id (besselFrame ∘ besselSubframe hi)).det‖ /
        ‖((ωᴴ * J).submatrix id (besselFrame ∘ besselSubframe hi)).det‖ := by
  -- `Q g` holds the products of the frame `g f` with the basis `y (1 - J) f` of `y V₋`, and
  -- `N = (Q 1)⁻¹ Q γ` writes the projection of `γ f` in the basis given by the projection of `f`.
  -- The products of `ω` with any `g f` factor through `Q g`, and the shared vectors reduce
  -- `det N` to a determinant on the subframe.
  have hJ : (splitGram r (middleGram (κ := κ) (1 : ℂ))).IsHermitian :=
    isHermitian_splitGram (isHermitian_middleGram (star_one ℂ))
  have hyJ : (y.val.val)ᴴ * J = J * y⁻¹.val.val := by
    rw [← star_eq_conjTranspose]
    exact (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf y.property).symm
  have hyY : y.val.val * y⁻¹.val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, OneMemClass.coe_one, Units.val_one]
  have hvol := besselFrameVolume_pos y
  rw [besselFrameVolume_def, norm_pos_iff] at hvol
  rw [besselFrameVolumeRatio_eq_norm_det_div, besselFrameVolume_def]
  obtain ⟨hV, horth, hdet⟩ := hω
  obtain ⟨c, hc⟩ := exists_eq_one_sub_splitGram_mul_submatrix hV
  obtain ⟨c₀, hc₀, hpair⟩ := hγ
  generalize y⁻¹.val.val = Y at *
  generalize y.val.val = Y' at *
  generalize γ.val.val = Γ at *
  set F : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
    (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix id besselFrame with hF
  have hFmul (A : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ) :
      Fᴴ * A = A.submatrix besselFrame id := by
    rw [hF, conjTranspose_submatrix, conjTranspose_one]
    exact one_submatrix_mul besselFrame (Equiv.refl _) A
  set e := besselSubframe hi
  let Q (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    ((1 - J) * Y * g).submatrix besselFrame besselFrame
  have hQ1 : IsUnit (Q 1).det := by simpa [Q] using hvol.isUnit
  -- The products of `ω` with `g f`.
  have h_key (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
      (ωᴴ * J * g).submatrix id besselFrame = -cᴴ * Q g := by
    have hJu : (Y * ω)ᴴ * J = -(Y * ω)ᴴ := by
      simpa [conjTranspose_mul, hJ.eq] using congrArg conjTranspose hV
    have hω_eq : ω = Y' * (Y * ω) := by rw [← Matrix.mul_assoc, hyY, Matrix.one_mul]
    calc (ωᴴ * J * g).submatrix id besselFrame
        = (-(Y * ω)ᴴ * Y * g).submatrix id besselFrame := by
          conv_lhs => rw [hω_eq, conjTranspose_mul, Matrix.mul_assoc _ Y'ᴴ, hyJ,
            ← Matrix.mul_assoc, hJu]
      _ = -cᴴ * (Fᴴ * ((1 - J) * Y * g).submatrix id besselFrame) := by
          rw [hc, conjTranspose_mul, conjTranspose_mul, (isHermitian_one.sub hJ).eq,
            show -(cᴴ * Fᴴ * (1 - J)) * Y * g = -cᴴ * Fᴴ * ((1 - J) * Y * g) by
              simp only [Matrix.mul_assoc, Matrix.neg_mul],
            submatrix_mul _ _ id id besselFrame Function.bijective_id, submatrix_id_id,
            Matrix.mul_assoc]
      _ = -cᴴ * Q g := by rw [hFmul, submatrix_submatrix, Function.comp_id, Function.id_comp]
  -- `A` holds the products of `ω` with the frame, `D` those with the subframe.
  set A := (ωᴴ * J).submatrix id besselFrame with hA_def
  have hA : A = -cᴴ * Q 1 := by simpa using h_key 1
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
  have h_det := norm_det_eq_norm_det_mul_submatrix (N := N) hq fun b hb ↦ by
    obtain ⟨hle, hne⟩ := le_and_ne_last_of_notMem_range_besselSubframe hb
    have hjb : j ≤ b := by have := Fin.val_lt_last hne; omega
    obtain ⟨x, x', hsum, hxb, hx'b, habove⟩ :=
      pairOccursInColumnsAt_iff_exists_sum_eq.1 (hpair b hjb)
    have hshare : F *ᵥ x = Γ.submatrix id besselFrame *ᵥ x' := by
      simpa [mulVec_eq_sum] using hsum
    have hxlast : x (Fin.last r) = 0 := (habove _ (not_le.2 (Fin.lt_last_iff_ne_last.2 hne))).1
    refine ⟨x, x', ?_, ?_, ?_, by simp [hx'b], fun a ha ↦ habove a (not_le.2 ha)⟩
    · -- `Q Γ x'` and `Q 1 x` are the products of `γ f x' = f x` with `y (1 - J) f`.
      have hQ (g : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ) :
          Q g = ((1 - J) * Y).submatrix besselFrame id * g.submatrix id besselFrame :=
        submatrix_mul _ _ _ id _ Function.bijective_id
      calc N *ᵥ x' = (Q 1)⁻¹ *ᵥ (((1 - J) * Y).submatrix besselFrame id *ᵥ (F *ᵥ x)) := by
            rw [← mulVec_mulVec, hQ Γ, ← mulVec_mulVec, hshare]
        _ = x := by
            rw [mulVec_mulVec x, hF, ← hQ 1, mulVec_mulVec, nonsing_inv_mul _ hQ1, one_mulVec]
    · rw [← mulVec_mulVec, horth x x' hxlast hshare, mulVec_zero]
    · rw [hxb, hx'b, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c₀) two_ne_zero).1
        (by simpa [sq] using congrArg norm hc₀)
  have hD' : (ωᴴ * J).submatrix id (besselFrame ∘ e) = D := by
    rw [hD_def, hA_def, submatrix_submatrix, Function.comp_id]
  calc _ = ‖(Q Γ).det‖ / ‖(Q 1).det‖ := by simp [Q]
    _ = ‖N.det‖ := by simp [N, det_mul, det_nonsing_inv, div_eq_inv_mul]
    _ = _ := h_det
    _ = _ := by
      rw [h_num, hD', Matrix.mul_assoc, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', norm_mul,
        norm_inv, div_eq_inv_mul]

end TauCeti
