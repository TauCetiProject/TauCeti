/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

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
  at most a constant times that of its image;
  `TauCeti.IsotropicSplitting.enorm_le_sqrt_card_mul_enorm_realLineEmbedding` and
  `TauCeti.IsotropicSplitting.enorm_le_sqrt_card_mul_enorm_realDualLineEmbedding` are the same
  bounds for extended norms.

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

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

/-- An entry `z = x c` of a matrix over `E_∞`, for `c` with real coordinates `a`, has the real
coordinate `Φ_w(x) a_w` at `w`. -/
private theorem realCoord_symm_vec_transpose_apply {b d : Type*} (W : WeilData Φ)
    (a : InfinitePlace E → ℂ) {Z : Matrix b d (InfiniteAdeleRing E)} {x : InfiniteAdeleRing E}
    (w : InfinitePlace E) {i : b} {j : d}
    (hZ : Z i j = x * W.realCoord (fun y : InfinitePlace E × Unit ↦ a y.1) ()) :
    W.realCoord.symm (vec Zᵀ) (w, i, j) = Φ.infiniteAdeleToComplex w x * a w := by
  have h_ne := W.ofReal_realScale_ne_zero w
  have h_line : Φ.infiniteAdeleToComplex w
      (W.realCoord (fun y : InfinitePlace E × Unit ↦ a y.1) ()) = W.realScale w * a w := by
    simp [CMType.infiniteAdeleToComplex_apply]
  have h_entry : W.realCoord.symm (vec Zᵀ) (w, i, j) =
      (W.realScale w : ℂ)⁻¹ * Φ.infiniteAdeleToComplex w (Z i j) := by
    simp [vec, CMType.infiniteAdeleToComplex_apply]
  rw [h_entry, hZ, map_mul, h_line]
  field_simp

/-- If a matrix `M` over `E_∞` has orthonormal columns, then every column of `M_w` is a unit
vector. -/
private theorem sum_norm_sq_infiniteAdeleToComplex_eq_one {b d : Type*} [Fintype b]
    [DecidableEq d] {M : Matrix b d (InfiniteAdeleRing E)} (hM : Mᴴ * M = 1)
    (w : InfinitePlace E) (j : d) : ∑ i, ‖Φ.infiniteAdeleToComplex w (M i j)‖ ^ 2 = 1 := by
  have h := congrArg (Φ.infiniteAdeleToComplex w) (congrFun₂ hM j j)
  simp only [Matrix.mul_apply, conjTranspose_apply, map_sum, map_mul, one_apply_eq, map_one,
    Φ.infiniteAdeleToComplex_star, RCLike.star_def, Complex.conj_mul'] at h
  exact_mod_cast h

namespace IsotropicSplitting

open FramedHermitianSpace

variable {n n' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}

variable (D : IsotropicSplitting S'.gram S.gram p) (W : WeilData Φ)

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
  rw [realLineEmbedding_def, Sum.elim_inl]
  exact realCoord_symm_vec_transpose_apply W a w (by rw [scalar_apply, mul_diagonal])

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
  rw [realDualLineEmbedding_def, Sum.elim_inl]
  exact realCoord_symm_vec_transpose_apply W a w (by rw [scalar_apply, diagonal_mul, mul_comm])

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
  simp only [realLineEmbedding_inl, norm_mul, mul_pow, ← Finset.sum_mul, one_mul,
    sum_norm_sq_infiniteAdeleToComplex_eq_one hD.conjTranspose_infiniteSplitting_k_mul_self w j]

/-- For a base-adapted splitting, the coordinates of the line in the mixed model of `λ^ℝ₋` at a
place `w` and a row `j` have square sum `|a_w|²`. -/
theorem sum_norm_sq_realDualLineEmbedding (hD : IsBaseAdapted S' S D) (a : InfinitePlace E → ℂ)
    (w : InfinitePlace E) (j : p) :
    ∑ i, ‖(D.realDualLineEmbedding W a : _ ⊕ q → ℂ)
      (.inl (w, j, i))‖ ^ 2 = ‖a w‖ ^ 2 := by
  have h_unit : ∑ i, ‖Φ.infiniteAdeleToComplex w (D.infiniteSplitting.lCoord j i)‖ ^ 2 = 1 := by
    simpa [Φ.infiniteAdeleToComplex_star] using
      sum_norm_sq_infiniteAdeleToComplex_eq_one (Φ := Φ) (M := D.infiniteSplitting.lCoordᴴ)
        (by rw [conjTranspose_conjTranspose,
          hD.infiniteSplitting_lCoord_mul_conjTranspose_self]) w j
  simp only [realDualLineEmbedding_inl, norm_mul, mul_pow, ← Finset.sum_mul, h_unit, one_mul]

variable [Nonempty p] [Fintype q]

/-- For a base-adapted splitting with `p` nonempty, the sup norm of `a` is at most `√#n′` times that
of its image in the mixed model of `λ^ℝ₊`. -/
theorem norm_le_sqrt_card_mul_norm_realLineEmbedding (hD : IsBaseAdapted S' S D)
    (a : InfinitePlace E → ℂ) :
    ‖a‖ ≤ √(Fintype.card n') *
      ‖(D.realLineEmbedding W a : _ ⊕ q → ℂ)‖ := by
  obtain ⟨j⟩ := ‹Nonempty p›
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (a w)), ← sum_norm_sq_realLineEmbedding (q := q) W hD a w j]
  exact (EuclideanSpace.norm_eq _).symm.trans_le (PiLp.norm_le_sqrt_card_mul_of_forall_norm_le
    (x := WithLp.toLp 2 fun i ↦ (D.realLineEmbedding W a : _ ⊕ q → ℂ) (.inl (w, i, j)))
    fun i ↦ norm_le_pi_norm (D.realLineEmbedding W a : _ ⊕ q → ℂ) (.inl (w, i, j)))

/-- For a base-adapted splitting with `p` nonempty, the sup norm of `a` is at most `√#n′` times that
of its image in the mixed model of `λ^ℝ₋`. -/
theorem norm_le_sqrt_card_mul_norm_realDualLineEmbedding (hD : IsBaseAdapted S' S D)
    (a : InfinitePlace E → ℂ) :
    ‖a‖ ≤ √(Fintype.card n') *
      ‖(D.realDualLineEmbedding W a : _ ⊕ q → ℂ)‖ := by
  obtain ⟨j⟩ := ‹Nonempty p›
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (a w)), ← sum_norm_sq_realDualLineEmbedding (q := q) W hD a w j]
  exact (EuclideanSpace.norm_eq _).symm.trans_le (PiLp.norm_le_sqrt_card_mul_of_forall_norm_le
    (x := WithLp.toLp 2 fun i ↦ (D.realDualLineEmbedding W a : _ ⊕ q → ℂ) (.inl (w, j, i)))
    fun i ↦ norm_le_pi_norm (D.realDualLineEmbedding W a : _ ⊕ q → ℂ) (.inl (w, j, i)))

/-- The bound `norm_le_sqrt_card_mul_norm_realLineEmbedding` for extended norms. -/
theorem enorm_le_sqrt_card_mul_enorm_realLineEmbedding (hD : IsBaseAdapted S' S D)
    (a : InfinitePlace E → ℂ) :
    ‖a‖ₑ ≤ NNReal.sqrt (Fintype.card n') * ‖(D.realLineEmbedding W a : _ ⊕ q → ℂ)‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_sqrt, coe_nnNorm, coe_nnNorm,
    NNReal.coe_natCast]
  exact norm_le_sqrt_card_mul_norm_realLineEmbedding W hD a

/-- The bound `norm_le_sqrt_card_mul_norm_realDualLineEmbedding` for extended norms. -/
theorem enorm_le_sqrt_card_mul_enorm_realDualLineEmbedding (hD : IsBaseAdapted S' S D)
    (a : InfinitePlace E → ℂ) :
    ‖a‖ₑ ≤ NNReal.sqrt (Fintype.card n') * ‖(D.realDualLineEmbedding W a : _ ⊕ q → ℂ)‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_sqrt, coe_nnNorm, coe_nnNorm,
    NNReal.coe_natCast]
  exact norm_le_sqrt_card_mul_norm_realDualLineEmbedding W hD a

end IsotropicSplitting

end TauCeti
