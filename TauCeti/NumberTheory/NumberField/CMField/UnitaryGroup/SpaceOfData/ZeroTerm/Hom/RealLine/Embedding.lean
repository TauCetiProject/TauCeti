/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix

/-!
# The line in the mixed models of the real terms

Let `A` split `S′` over `S` and `X` split `T′` over `T`, both with the same isotropic index set `p`.
The real terms `λ^ℝ₊(α)` and `λ^ℝ₋(α)` are values of mixed models at the real coordinates of
`x_{T′}⁻¹ k_X α` and of `α lCoord_A x_{S′}`, followed by `0`. For the scalar matrix `α` whose real
coordinate at the infinite place `w` is `a_w`, this file defines these two points as functions of
`a ∈ ∏_w ℂ`, for use in the integrals over the line. Each point depends on one splitting only, so
the statements are for one splitting `D` of `S′` over `S`, and the coordinates that are `0` are
indexed by an arbitrary type.

At `w` the coordinates are `a_w` times the entries of `k`, or of `lCoord`. If the splitting is
base-adapted, every column of `k` and every row of `lCoord` is a unit vector at `w`. So
`‖a‖ ≤ √N ‖y‖` for the sup norms, where `y` is the point and `N` is the length of the vector. The
factor `√N` cannot be replaced by `1`: the unit vector is also isotropic for the signs, so each of
its entries has modulus at most `1 / √2`.

## Main definitions

* `TauCeti.IsotropicSplitting.realLineEmbedding`,
  `TauCeti.IsotropicSplitting.realDualLineEmbedding`: the line in the mixed models of `λ^ℝ₊` and
  `λ^ℝ₋`.

## Main results

* `TauCeti.IsotropicSplitting.continuous_realLineEmbedding`,
  `TauCeti.IsotropicSplitting.continuous_realDualLineEmbedding`: both are continuous.
* `TauCeti.IsotropicSplitting.norm_le_sqrt_card_mul_norm_realLineEmbedding`,
  `TauCeti.IsotropicSplitting.norm_le_sqrt_card_mul_norm_realDualLineEmbedding`: the norm of `a` is
  at most a constant times that of its image.

## References

These are the points of the line in `lineTermReal` of
`src/Lib/SiegelWeil/Tower/RealConeIntegral.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The norm bounds correspond to a step of
`exists_fockMoment_lineTermReal_le` there, where `a` is a coordinate of the point and the constant
is `1`.
-/

public section
noncomputable section

open Matrix NumberField

namespace TauCeti

/-- If `∑ i, |f i|² = |b|²` and every `|f i|` is at most `B`, then `|b| ≤ √N B` for `N` the number
of indices. -/
private theorem norm_le_sqrt_card_mul_of_sum_sq_eq {ι : Type*} [Fintype ι] {f : ι → ℂ} {b : ℂ}
    {B : ℝ} (hB : 0 ≤ B) (h_sum : ∑ i, ‖f i‖ ^ 2 = ‖b‖ ^ 2) (h_le : ∀ i, ‖f i‖ ≤ B) :
    ‖b‖ ≤ √(Fintype.card ι) * B := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg b) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← h_sum, ← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_le i) 2

namespace IsotropicSplitting

open FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}

section UnitFrames

variable {D : IsotropicSplitting S'.gram S.gram p}

/-- For a base-adapted splitting the columns of `k` are orthonormal at the infinite places. -/
theorem IsBaseAdapted.conjTranspose_infiniteSplitting_k_mul_self (hD : IsBaseAdapted S' S D) :
    D.infiniteSplitting.kᴴ * D.infiniteSplitting.k = 1 := by
  have h := (isBaseAdapted_iff.1 hD).conjTranspose_mul_self
  rw [adelicFrames_fst_eq_fromCols_infiniteSplitting] at h
  ext i j
  simpa only [Matrix.mul_apply, conjTranspose_apply, fromCols_apply_inl, fromCols_apply_inr,
    Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] using
    congrFun₂ h (.inl (.inr i)) (.inl (.inr j))

/-- For a base-adapted splitting the rows of `lCoord` are orthonormal at the infinite places. -/
theorem IsBaseAdapted.infiniteSplitting_lCoord_mul_conjTranspose_self
    (hD : IsBaseAdapted S' S D) :
    D.infiniteSplitting.lCoord * D.infiniteSplitting.lCoordᴴ = 1 := by
  have h_sq : diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) *
      diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext1 i
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [lCoord_def, conjTranspose_mul, D.infiniteSplitting.isHermitian.eq,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), h_sq,
    Matrix.one_mul, hD.conjTranspose_infiniteSplitting_k_mul_self]

end UnitFrames

variable (D : IsotropicSplitting S'.gram S.gram p) {Φ : CMType E} (W : WeilData Φ)

/-- The **line in the mixed model of `λ^ℝ₊`**: the real coordinates of `x_{S′}⁻¹ k α`, for the
scalar matrix `α` whose real coordinate at `w` is `a_w`, followed by `0` on any further
coordinates `q`. -/
def realLineEmbedding (a : InfinitePlace E → ℂ) :
    (InfinitePlace E × n' × p) ⊕ q → ℂ :=
  Sum.elim (W.realCoord.symm (vec (D.infiniteSplitting.k *
    scalar p (W.realCoord (fun x : InfinitePlace E × Unit ↦ a x.1) ()))ᵀ)) 0

/-- The **line in the mixed model of `λ^ℝ₋`**: the real coordinates of `α lCoord x_{S′}`, for the
scalar matrix `α` whose real coordinate at `w` is `a_w`, followed by `0` on any further
coordinates `q`. -/
def realDualLineEmbedding (a : InfinitePlace E → ℂ) :
    (InfinitePlace E × p × n') ⊕ q → ℂ :=
  Sum.elim (W.realCoord.symm (vec (scalar p
    (W.realCoord (fun x : InfinitePlace E × Unit ↦ a x.1) ()) *
      D.infiniteSplitting.lCoord)ᵀ)) 0

/-- The line in the mixed model of `λ^ℝ₊` in terms of the real coordinates. -/
theorem realLineEmbedding_def (a : InfinitePlace E → ℂ) :
    (D.realLineEmbedding W a : (InfinitePlace E × n' × p) ⊕ q → ℂ) =
      Sum.elim (W.realCoord.symm (vec (D.infiniteSplitting.k *
        scalar p (W.realCoord (fun x : InfinitePlace E × Unit ↦ a x.1) ()))ᵀ)) 0 := (rfl)

/-- The line in the mixed model of `λ^ℝ₋` in terms of the real coordinates. -/
theorem realDualLineEmbedding_def (a : InfinitePlace E → ℂ) :
    (D.realDualLineEmbedding W a : (InfinitePlace E × p × n') ⊕ q → ℂ) =
      Sum.elim (W.realCoord.symm (vec (scalar p
        (W.realCoord (fun x : InfinitePlace E × Unit ↦ a x.1) ()) *
          D.infiniteSplitting.lCoord)ᵀ)) 0 := (rfl)

/-- The first coordinates of the line in the mixed model of `λ^ℝ₊` are the entries of `k` at `w`
times `a_w`. -/
@[simp]
theorem realLineEmbedding_inl (a : InfinitePlace E → ℂ) (w : InfinitePlace E) (i : n') (j : p) :
    (D.realLineEmbedding W a : _ ⊕ q → ℂ) (.inl (w, i, j)) =
      Φ.infiniteAdeleToComplex w (D.infiniteSplitting.k i j) * a w := by
  rw [realLineEmbedding_def, Sum.elim_inl, WeilData.realCoord_symm_apply, vec, transpose_apply,
    scalar_apply, mul_diagonal, ← CMType.infiniteAdeleToComplex_apply, map_mul,
    CMType.infiniteAdeleToComplex_apply (a := W.realCoord _ _),
    WeilData.completionEmbedding_realCoord_apply, mul_left_comm,
    inv_mul_cancel_left₀ (W.ofReal_realScale_ne_zero w)]

/-- The last coordinates of the line in the mixed model of `λ^ℝ₊` vanish. -/
@[simp]
theorem realLineEmbedding_inr (a : InfinitePlace E → ℂ) (x : q) :
    (D.realLineEmbedding W a : (InfinitePlace E × n' × p) ⊕ _ → ℂ) (.inr x) = 0 := by
  rw [realLineEmbedding_def, Sum.elim_inr, Pi.zero_apply]

/-- The first coordinates of the line in the mixed model of `λ^ℝ₋` are the entries of `lCoord` at
`w` times `a_w`. -/
@[simp]
theorem realDualLineEmbedding_inl (a : InfinitePlace E → ℂ) (w : InfinitePlace E) (j : p)
    (i : n') :
    (D.realDualLineEmbedding W a : _ ⊕ q → ℂ) (.inl (w, j, i)) =
      Φ.infiniteAdeleToComplex w (D.infiniteSplitting.lCoord j i) * a w := by
  rw [realDualLineEmbedding_def, Sum.elim_inl, WeilData.realCoord_symm_apply, vec, transpose_apply,
    scalar_apply, diagonal_mul, ← CMType.infiniteAdeleToComplex_apply, map_mul,
    CMType.infiniteAdeleToComplex_apply (a := W.realCoord _ _),
    WeilData.completionEmbedding_realCoord_apply, mul_assoc,
    inv_mul_cancel_left₀ (W.ofReal_realScale_ne_zero w), mul_comm]

/-- The last coordinates of the line in the mixed model of `λ^ℝ₋` vanish. -/
@[simp]
theorem realDualLineEmbedding_inr (a : InfinitePlace E → ℂ) (x : q) :
    (D.realDualLineEmbedding W a : (InfinitePlace E × p × n') ⊕ _ → ℂ) (.inr x) = 0 := by
  rw [realDualLineEmbedding_def, Sum.elim_inr, Pi.zero_apply]

/-- The line in the mixed model of `λ^ℝ₊` depends continuously on `a`. -/
@[fun_prop]
theorem continuous_realLineEmbedding :
    Continuous (D.realLineEmbedding W :
      _ → (InfinitePlace E × n' × p) ⊕ q → ℂ) := by
  refine continuous_pi fun x ↦ ?_
  obtain ⟨w, i, j⟩ | x := x
  · simp only [realLineEmbedding_inl]
    fun_prop
  · simp only [realLineEmbedding_inr]
    fun_prop

/-- The line in the mixed model of `λ^ℝ₋` depends continuously on `a`. -/
@[fun_prop]
theorem continuous_realDualLineEmbedding :
    Continuous (D.realDualLineEmbedding W :
      _ → (InfinitePlace E × p × n') ⊕ q → ℂ) := by
  refine continuous_pi fun x ↦ ?_
  obtain ⟨w, j, i⟩ | x := x
  · simp only [realDualLineEmbedding_inl]
    fun_prop
  · simp only [realDualLineEmbedding_inr]
    fun_prop

variable {D}

/-- For a base-adapted splitting, the coordinates of the line in the mixed model of `λ^ℝ₊` at a
place `w` and a column `j` have square sum `|a_w|²`. -/
theorem sum_norm_sq_realLineEmbedding (hD : IsBaseAdapted S' S D) (a : InfinitePlace E → ℂ)
    (w : InfinitePlace E) (j : p) :
    ∑ i, ‖(D.realLineEmbedding W a : _ ⊕ q → ℂ) (.inl (w, i, j))‖ ^ 2 =
      ‖a w‖ ^ 2 := by
  have h_unit : ∑ i, ‖Φ.infiniteAdeleToComplex w (D.infiniteSplitting.k i j)‖ ^ 2 = 1 := by
    have h := congrArg (Φ.infiniteAdeleToComplex w)
      (congrFun₂ hD.conjTranspose_infiniteSplitting_k_mul_self j j)
    simp only [Matrix.mul_apply, conjTranspose_apply, map_sum, map_mul, one_apply_eq, map_one,
      Φ.infiniteAdeleToComplex_star, RCLike.star_def, Complex.conj_mul'] at h
    exact_mod_cast h
  simp only [realLineEmbedding_inl, norm_mul, mul_pow, ← Finset.sum_mul, h_unit, one_mul]

/-- For a base-adapted splitting, the coordinates of the line in the mixed model of `λ^ℝ₋` at a
place `w` and a row `j` have square sum `|a_w|²`. -/
theorem sum_norm_sq_realDualLineEmbedding (hD : IsBaseAdapted S' S D) (a : InfinitePlace E → ℂ)
    (w : InfinitePlace E) (j : p) :
    ∑ i, ‖(D.realDualLineEmbedding W a : _ ⊕ q → ℂ)
      (.inl (w, j, i))‖ ^ 2 = ‖a w‖ ^ 2 := by
  have h_unit : ∑ i, ‖Φ.infiniteAdeleToComplex w (D.infiniteSplitting.lCoord j i)‖ ^ 2 = 1 := by
    have h := congrArg (Φ.infiniteAdeleToComplex w)
      (congrFun₂ hD.infiniteSplitting_lCoord_mul_conjTranspose_self j j)
    simp only [Matrix.mul_apply, conjTranspose_apply, map_sum, map_mul, one_apply_eq, map_one,
      Φ.infiniteAdeleToComplex_star, RCLike.star_def, Complex.mul_conj'] at h
    exact_mod_cast h
  simp only [realDualLineEmbedding_inl, norm_mul, mul_pow, ← Finset.sum_mul, h_unit, one_mul]

variable [Nonempty p] [Fintype q]

/-- For a base-adapted splitting with `p` nonempty, the sup norm of `a` is at most `√#n′` times that
of its image in the mixed model of `λ^ℝ₊`. -/
theorem norm_le_sqrt_card_mul_norm_realLineEmbedding (hD : IsBaseAdapted S' S D)
    (a : InfinitePlace E → ℂ) :
    ‖a‖ ≤ √(Fintype.card n') *
      ‖(D.realLineEmbedding W a : _ ⊕ q → ℂ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  obtain ⟨j⟩ := ‹Nonempty p›
  exact norm_le_sqrt_card_mul_of_sum_sq_eq (norm_nonneg _)
    (sum_norm_sq_realLineEmbedding (q := q) W hD a w j) fun i ↦ norm_le_pi_norm _ _

/-- For a base-adapted splitting with `p` nonempty, the sup norm of `a` is at most `√#n′` times that
of its image in the mixed model of `λ^ℝ₋`. -/
theorem norm_le_sqrt_card_mul_norm_realDualLineEmbedding (hD : IsBaseAdapted S' S D)
    (a : InfinitePlace E → ℂ) :
    ‖a‖ ≤ √(Fintype.card n') *
      ‖(D.realDualLineEmbedding W a : _ ⊕ q → ℂ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  obtain ⟨j⟩ := ‹Nonempty p›
  exact norm_le_sqrt_card_mul_of_sum_sq_eq (norm_nonneg _)
    (sum_norm_sq_realDualLineEmbedding (q := q) W hD a w j) fun i ↦ norm_le_pi_norm _ _

end IsotropicSplitting

end TauCeti
