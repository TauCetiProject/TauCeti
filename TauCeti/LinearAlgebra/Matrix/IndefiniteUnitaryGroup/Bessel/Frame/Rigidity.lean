/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Rigidity of a column of a Bessel frame

For the split form with middle block `diag(1, -N)`, with `N ≠ 0` and a star-preserving embedding
of the coefficient ring in `ℂ`, a frame column with unchanged frame pairings and self-pairing can
differ from the original only in the first isotropic block. The frame pairings determine the dual
and `z` coordinates, and the self-pairing then forces the positive middle coordinates to vanish.

More simply, for any `N` that is not a zero divisor, two frames with the same frame pairings and
the same coordinates in `X₀` agree off the first isotropic block
(`Matrix.apply_inr_besselFrame_eq_of_frameGram_eq`).

The rigidity step is `New.Filling.frameImage_inr_eq_of_frameProducts_eq` in
`grh/src/New/Spanning/Unfolding/Packing.lean` of [lsernau/grh-lean][packing].

[packing]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/Unfolding/Packing.lean

`Matrix.apply_inr_besselFrame_eq_of_frameGram_eq` is adapted from
`New.Filling.apply_inr_besselFrame_eq` in `src/New/Spanning/RemainingTerms/FrameParts.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

open TauCeti
open scoped ComplexOrder

namespace Matrix

/-- Only the dual and `z` coordinates contribute to pairing a column on the left with the
standard frame, even when `N` is not self-adjoint. -/
private theorem conjTranspose_mul_splitGram_apply_besselFrame_eq_zero
    {R κ ν : Type*} [NonAssocSemiring R] [Neg R] [StarAddMonoid R] [Fintype κ] [DecidableEq κ]
    {n : ℕ} {N : R} (d : Matrix (BesselIndex n κ) ν R) (j : ν)
    (hdual : ∀ b : Fin n, d (.inr (.inr b)) j = 0) (hz : d (BesselIndex.z n κ) j = 0)
    (b : Fin (n + 1)) : (dᴴ * splitGram n (middleGram (κ := κ) N)) j (besselFrame b) = 0 := by
  induction b using Fin.lastCases with
  | last => simp [Matrix.mul_apply, Fintype.sum_sum_type, BesselIndex.z, hz]
  | cast b =>
    rw [besselFrame_castSucc, mul_apply_eq_vecMul, vecMul_splitGram_apply_inl]
    simp [hdual]

/-- Over a ring admitting a star-preserving embedding in `ℂ`, a frame column with the same
pairings with the frame and the same self-pairing as the identity column agrees with it outside
the first isotropic block. The coefficient `N` in the middle block `diag(1, -N)` must be nonzero
to detect the `z` coordinate. -/
theorem apply_inr_besselFrame_eq_one_of_frameGram_col_eq_frameGram_one
    {R κ : Type*} [Ring R] [Star R] [Fintype κ] [DecidableEq κ] {n : ℕ} {N : R}
    (g : Matrix (BesselIndex n κ) (BesselIndex n κ) R) (hN : N ≠ 0)
    (σ : R →+* ℂ) (hσ : Function.Injective σ) (hstar : ∀ x, σ (star x) = star (σ x))
    (a : Fin (n + 1))
    (hg : (star g * splitGram n (middleGram (κ := κ) N) * g) (besselFrame a) (besselFrame a) =
      splitGram n (middleGram (κ := κ) N) (besselFrame a) (besselFrame a))
    (h : ∀ b, frameGram (middleGram N) g b a = frameGram (middleGram (κ := κ) N) 1 b a)
    (i : (κ ⊕ Unit) ⊕ Fin n) :
    g (.inr i) (besselFrame a) = (1 : Matrix (BesselIndex n κ) (BesselIndex n κ) R)
      (.inr i) (besselFrame a) := by
  have : IsDomain R := hσ.isDomain σ
  let : StarRing R := hσ.starRing σ hstar σ.map_add σ.map_mul
  let J := splitGram n (middleGram (κ := κ) N)
  let j := besselFrame (κ := κ) a
  let d := g - 1
  -- Frame pairings fix the dual coordinates and the z coordinate.
  have hdual (b : Fin n) : d (.inr (.inr b)) j = 0 := by
    simpa only [frameGram_apply_castSucc, d, j, Matrix.sub_apply, sub_eq_zero] using h b.castSucc
  have hz : d (BesselIndex.z n κ) j = 0 := by
    have he := h (Fin.last n)
    rw [frameGram_middleGram_apply_last, frameGram_middleGram_apply_last, neg_inj] at he
    exact sub_eq_zero.mpr (mul_left_cancel₀ hN he)
  have hpair (b : Fin (n + 1)) : (J * d) (besselFrame b) j = 0 := by
    simpa only [frameGram_apply, J, j, d, Matrix.mul_sub, Matrix.sub_apply, sub_eq_zero] using h b
  -- The cross terms with the identity column vanish, so the difference has zero self-pairing.
  have hleft : (dᴴ * J) j j = 0 :=
    conjTranspose_mul_splitGram_apply_besselFrame_eq_zero d j hdual hz a
  have hself : (dᴴ * J * d) j j = 0 := by
    have hgg : (gᴴ * J * g) j j = J j j := by simpa only [J, j, star_eq_conjTranspose] using hg
    have hJg : (J * g) j j = J j j := by
      simpa only [j, d, Matrix.mul_sub, mul_one, Matrix.sub_apply, sub_eq_zero] using hpair a
    calc
      (dᴴ * J * d) j j = (dᴴ * J * (g - 1)) j j := rfl
      _ = (dᴴ * J * g) j j := by rw [Matrix.mul_sub, Matrix.sub_apply, mul_one, hleft, sub_zero]
      _ = 0 := by
        simp only [d, conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, one_mul,
          Matrix.sub_apply, hgg, hJg, sub_self]
  -- Over ℂ the zero self-pairing forces the positive middle coordinates to vanish.
  have hv (b : Fin (n + 1)) : (J *ᵥ d.col j) (besselFrame b) = 0 := by
    simpa only [← col_mul_eq_mulVec_col, col_apply] using hpair b
  let w : κ → R := fun k ↦ d (.inr (.inl (.inl k))) j
  have hnorm : star w ⬝ᵥ w = 0 := by
    rw [conjTranspose_mul_mul_apply,
      star_dotProduct_splitGram_mulVec_of_besselFrame_orthogonal (d.col j) hv] at hself
    simpa only [col_apply, w] using hself
  have hmap : star (σ ∘ w) ⬝ᵥ (σ ∘ w) = 0 := by
    have he : σ ∘ star w = star (σ ∘ w) := funext fun k ↦ hstar (w k)
    simpa only [σ.map_dotProduct, map_zero, he] using congrArg σ hnorm
  have hw (k : κ) : w k = 0 :=
    hσ ((congrFun (dotProduct_star_self_eq_zero.mp hmap) k).trans (map_zero σ).symm)
  suffices hi : d (.inr i) j = 0 by simpa only [d, j, Matrix.sub_apply, sub_eq_zero] using hi
  rcases i with (k | ⟨⟩) | b
  · exact hw k
  · exact hz
  · exact hdual b

/-- **Frames with the same products and the same part in `X₀` agree off the isotropic block.**
For the split form of `diag(1_κ, -N)` with `N` not a zero divisor, let `γ` and `γ'` have the same
products of the frame with its image, and the same coordinates in `X₀`. Then the frames `γ f` and
`γ' f` have the same coordinates at `z` and at `e*₀, …, e*_{ϱ-1}`, read off the last row and the
first `ϱ` rows of the products. -/
theorem apply_inr_besselFrame_eq_of_frameGram_eq {R κ : Type*} [Ring R] [Fintype κ]
    [DecidableEq κ] {ϱ : ℕ} {N : R} (hN : IsLeftRegular N)
    {γ γ' : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hZ : frameGram (middleGram N) γ' = frameGram (middleGram N) γ)
    (h_part : γ'.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame =
      γ.submatrix (fun i : κ ↦ .inr (.inl (.inl i))) besselFrame)
    (i : (κ ⊕ Unit) ⊕ Fin ϱ) (a : Fin (ϱ + 1)) :
    γ' (.inr i) (besselFrame a) = γ (.inr i) (besselFrame a) := by
  rcases i with (i | ⟨⟩) | i
  · exact congrFun₂ h_part i a
  · have h := congrFun₂ hZ (Fin.last ϱ) a
    rw [frameGram_middleGram_apply_last, frameGram_middleGram_apply_last, neg_inj] at h
    exact hN h
  · simpa only [frameGram_apply_castSucc] using congrFun₂ hZ i.castSucc a

end Matrix
