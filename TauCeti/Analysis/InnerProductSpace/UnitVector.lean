/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Ray
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.StrictCauchySchwarz

/-!
# Coefficients against a unit vector

For a unit vector `ξ` in an inner product space over `ℝ` or `ℂ`, the coefficient `⟪ξ, x⟫` lies
within `‖x - ξ‖` of `1 = ⟪ξ, ξ⟫`. For instance, a matrix coefficient `g ↦ ⟪ξ, ρ g ξ⟫` of a unitary
representation is close to `1` wherever `ρ g` moves `ξ` little. For real unit vectors with
`⟪ξ, x⟫ ≥ 0`, the distance `‖x - ξ‖` is at most `√2` times the sine `‖x - ⟪ξ, x⟫ ξ‖` of the
angle between them.

In a real inner product space the coefficient `⟪f, x⟫` against a vector `f` of the closed unit
ball is at most `‖x‖`, with equality at `f = ‖x‖⁻¹ • x`, so `‖x‖` is the supremum of these
coefficients.

Over `ℝ`, splitting `d` into its component `⟪d, e⟫ e` along a vector `e` of norm at most `1` and
the remainder `d - ⟪d, e⟫ e` does not increase length: `⟪d, e⟫² + ‖d - ⟪d, e⟫ e‖² ≤ ‖d‖²`, with
equality, by Pythagoras, when `e` is a unit vector.

## Main results

* `TauCeti.norm_inner_sub_one_le`: `‖⟪ξ, x⟫ - 1‖ ≤ ‖x - ξ‖` for a unit vector `ξ`.
* `TauCeti.norm_inner_le_of_norm_le_one`: `‖⟪e, x⟫‖ ≤ ‖x‖` for `‖e‖ ≤ 1`.
* `TauCeti.inner_sub_inner_smul_self_eq_zero`: `⟪ξ, x - ⟪ξ, x⟫ ξ⟫ = 0` for a unit vector `ξ`.
* `TauCeti.real_inner_sub_inner_smul_eq_zero`: for a complex unit vector `v`, the remainder
  `w - ⟪v, w⟫ v` is orthogonal to `v` and `i v` for the real inner product.
* `TauCeti.one_sub_inner_ne_zero`: `1 - ⟪b, w⟫ ≠ 0` for `‖b‖ ≤ 1` and `‖w‖ < 1`.
* `TauCeti.one_sub_inner_ne_zero_of_ne`: `1 - ⟪b, w⟫ ≠ 0` for distinct vectors `b`, `w` of the
  closed unit ball.
* `TauCeti.norm_sub_le_sqrt_two_mul_norm_sub_inner_smul`: for real unit vectors with
  `⟪ξ, x⟫ ≥ 0`, the chord `‖x - ξ‖` is at most `√2` times the sine `‖x - ⟪ξ, x⟫ ξ‖`.
* `TauCeti.real_inner_eq_norm_iff_sameRay_of_norm_eq_one`: for a real unit vector `u`,
  `⟪u, x⟫ = ‖x‖` exactly when `u` and `x` lie on the same ray.
* `TauCeti.real_inner_inv_norm_smul_self`: `⟪‖x‖⁻¹ • x, x⟫ = ‖x‖`.
* `TauCeti.abs_real_inner_inv_norm_smul_le`: `|⟪‖x‖⁻¹ • x, y⟫| ≤ ‖y‖`.
* `TauCeti.norm_eq_iSup_real_inner`: `‖x‖ = ⨆ ‖f‖ ≤ 1, ⟪f, x⟫`, and in `ℝ≥0∞`
  `TauCeti.enorm_eq_iSup_enorm_real_inner`: `‖x‖ₑ = ⨆ ‖f‖ ≤ 1, ‖⟪f, x⟫‖ₑ`.
* `TauCeti.norm_sub_inner_smul_sq`: `‖x - ⟪e, x⟫ e‖² = ‖x‖² - ‖⟪e, x⟫‖²` for `‖e‖ = 1`, over `ℝ`
  or `ℂ`.
* `TauCeti.norm_add_sq_eq_norm_one_add_inner_sq_add`:
  `‖e + w‖² = ‖1 + ⟪e, w⟫‖² + (‖w‖² - ‖⟪e, w⟫‖²)` for `‖e‖ = 1`, over `ℝ` or `ℂ`.
* `TauCeti.inner_sq_add_norm_sub_sq_eq_norm_sq`: `⟪d, e⟫² + ‖d - ⟪d, e⟫ e‖² = ‖d‖²` for `‖e‖ = 1`.
* `TauCeti.inner_sq_add_norm_sub_sq_le`: `⟪d, e⟫² + ‖d - ⟪d, e⟫ e‖² ≤ ‖d‖²` for `‖e‖ ≤ 1`.
* `TauCeti.abs_real_inner_sub_one_le_sq_div_two_of_norm_sub_le`,
  `TauCeti.norm_sub_inner_smul_le_of_norm_sub_le`: bounds on the components of a vector
  close to a unit vector.
* `TauCeti.norm_sub_inner_smul_le`: in particular `‖d - ⟪d, e⟫ e‖ ≤ ‖d‖` for `‖e‖ ≤ 1`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a unit vector `ξ`, the coefficient `⟪ξ, x⟫` lies within `‖x - ξ‖` of `1`. -/
theorem norm_inner_sub_one_le {ξ : E} (hξ : ‖ξ‖ = 1) (x : E) : ‖⟪ξ, x⟫_𝕜 - 1‖ ≤ ‖x - ξ‖ := by
  rw [← inner_self_eq_one_of_norm_eq_one hξ, ← inner_sub_right]
  simpa [hξ] using norm_inner_le_norm (𝕜 := 𝕜) ξ (x - ξ)

/-- The coefficient of `x` against a vector `e` of the closed unit ball is at most `‖x‖`. -/
theorem norm_inner_le_of_norm_le_one {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {e : F} (he : ‖e‖ ≤ 1) (x : F) : ‖⟪e, x⟫_𝕜‖ ≤ ‖x‖ :=
  (norm_inner_le_norm e x).trans (mul_le_of_le_one_left (norm_nonneg x) he)

/-- For a unit vector `ξ`, the remainder `x - ⟪ξ, x⟫ ξ` of `x` is orthogonal to `ξ`. -/
theorem inner_sub_inner_smul_self_eq_zero {ξ : E} (hξ : ‖ξ‖ = 1) (x : E) :
    ⟪ξ, x - ⟪ξ, x⟫_𝕜 • ξ⟫_𝕜 = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hξ, mul_one, sub_self]

/-- For a complex unit vector `v`, the remainder `w - ⟪v, w⟫ v` is orthogonal to `v` and to `i v`
for the real inner product. -/
theorem real_inner_sub_inner_smul_eq_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [InnerProductSpace ℝ Y] {v : Y} (hv : ‖v‖ = 1) (w : Y) :
    ⟪v, w - ⟪v, w⟫_ℂ • v⟫_ℝ = 0 ∧ ⟪Complex.I • v, w - ⟪v, w⟫_ℂ • v⟫_ℝ = 0 := by
  have h : ⟪v, w - ⟪v, w⟫_ℂ • v⟫_ℂ = 0 := inner_sub_inner_smul_self_eq_zero hv w
  rw [inner_real_eq_re_inner ℂ, inner_real_eq_re_inner ℂ, inner_smul_left, h, mul_zero, map_zero,
    and_self]

variable (𝕜) in
/-- The coefficient of a point of the open unit ball against a vector of the closed unit ball is
not `1`: `1 - ⟪b, w⟫ ≠ 0` for `‖b‖ ≤ 1` and `‖w‖ < 1`. -/
theorem one_sub_inner_ne_zero {b w : E} (hb : ‖b‖ ≤ 1) (hw : ‖w‖ < 1) : 1 - ⟪b, w⟫_𝕜 ≠ 0 := by
  intro h
  have h1 : ‖⟪b, w⟫_𝕜‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  have := norm_inner_le_norm (𝕜 := 𝕜) b w
  nlinarith [norm_nonneg b, norm_nonneg w]

variable (𝕜) in
/-- Distinct vectors of the closed unit ball have inner product different from `1`. -/
theorem one_sub_inner_ne_zero_of_ne {b w : E} (hb : ‖b‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hne : b ≠ w) :
    1 - ⟪b, w⟫_𝕜 ≠ 0 := by
  rcases hw.lt_or_eq with hw | hw
  · exact one_sub_inner_ne_zero 𝕜 hb hw
  rcases hb.lt_or_eq with hb | hb
  · rw [← inner_conj_symm, ← map_one (starRingEnd 𝕜), ← map_sub, map_ne_zero]
    exact one_sub_inner_ne_zero 𝕜 hw.le hb
  · exact fun h ↦ hne ((inner_eq_one_iff_of_norm_eq_one hb hw).1 (sub_eq_zero.1 h).symm)

/-- For real unit vectors `ξ` and `x` with `⟪ξ, x⟫ ≥ 0`, the chord `‖x - ξ‖` is at most `√2`
times the sine `‖x - ⟪ξ, x⟫ ξ‖` of their angle: with `ρ = ⟪ξ, x⟫ ∈ [0, 1]`,
`‖x - ξ‖² = 2 (1 - ρ) ≤ 2 (1 - ρ²) = 2 ‖x - ρ ξ‖²`. -/
theorem norm_sub_le_sqrt_two_mul_norm_sub_inner_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ξ x : F} (hξ : ‖ξ‖ = 1) (hx : ‖x‖ = 1) (h : 0 ≤ ⟪ξ, x⟫_ℝ) :
    ‖x - ξ‖ ≤ √2 * ‖x - ⟪ξ, x⟫_ℝ • ξ‖ := by
  have hρ : ⟪ξ, x⟫_ℝ ≤ 1 := by simpa [hξ, hx] using real_inner_le_norm ξ x
  have h₁ : ‖x - ξ‖ ^ 2 = 2 - 2 * ⟪ξ, x⟫_ℝ := by
    rw [norm_sub_sq_real, hx, hξ, real_inner_comm]
    ring
  have h₂ : ‖x - ⟪ξ, x⟫_ℝ • ξ‖ ^ 2 = 1 - ⟪ξ, x⟫_ℝ ^ 2 := by
    simp only [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hx, hξ, real_inner_comm x ξ]
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, h₁, h₂]
  nlinarith

/-- The coefficient of `x` against a real unit vector `u` is `‖x‖` exactly when `x` is a nonnegative
multiple of `u`. -/
theorem real_inner_eq_norm_iff_sameRay_of_norm_eq_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u x : F} (hu : ‖u‖ = 1) : ⟪u, x⟫_ℝ = ‖x‖ ↔ SameRay ℝ u x := by
  rw [← real_inner_eq_norm_mul_iff_sameRay, hu, one_mul]

section Real

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The coefficient of `x` against its normalization `‖x‖⁻¹ • x` is `‖x‖`; both sides are `0`
for `x = 0`. -/
@[simp]
theorem real_inner_inv_norm_smul_self (x : F) : ⟪‖x‖⁻¹ • x, x⟫_ℝ = ‖x‖ := by
  simp [real_inner_smul_left, pow_two, ← mul_assoc]

/-- The component of `y` along the direction `‖x‖⁻¹ • x` is at most `‖y‖` in absolute value. For
`x = 0` it is `0`. -/
theorem abs_real_inner_inv_norm_smul_le (x y : F) : |⟪‖x‖⁻¹ • x, y⟫_ℝ| ≤ ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans <| mul_le_of_le_one_left (norm_nonneg y) <|
    mem_closedBall_zero_iff.1 (inv_norm_smul_mem_unitClosedBall x)

/-- **The norm as a supremum of coefficients.** In a real inner product space, `‖x‖` is the
supremum of `⟪f, x⟫` over the closed unit ball, attained at `‖x‖⁻¹ • x`. -/
theorem norm_eq_iSup_real_inner (x : F) : ‖x‖ = ⨆ f : {f : F // ‖f‖ ≤ 1}, ⟪f.val, x⟫_ℝ := by
  have hle (f : {f : F // ‖f‖ ≤ 1}) : ⟪f.val, x⟫_ℝ ≤ ‖x‖ :=
    (real_inner_le_norm f.val x).trans (mul_le_of_le_one_left (norm_nonneg x) f.property)
  have hball : ‖‖x‖⁻¹ • x‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
  have : Nonempty {f : F // ‖f‖ ≤ 1} := ⟨⟨_, hball⟩⟩
  refine le_antisymm ?_ (ciSup_le hle)
  exact (real_inner_inv_norm_smul_self x).symm.le.trans
    (le_ciSup (f := fun f : {f : F // ‖f‖ ≤ 1} ↦ ⟪f.val, x⟫_ℝ) ⟨‖x‖, Set.forall_mem_range.2 hle⟩
      ⟨_, hball⟩)

/-- **The norm as a supremum of coefficients**, in `ℝ≥0∞`. In a real inner product space,
`‖x‖ₑ` is the supremum of `‖⟪f, x⟫‖ₑ` over the closed unit ball, attained at `‖x‖⁻¹ • x`. -/
theorem enorm_eq_iSup_enorm_real_inner (x : F) :
    ‖x‖ₑ = ⨆ (f : F) (_ : ‖f‖ ≤ 1), ‖⟪f, x⟫_ℝ‖ₑ := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ ?_)
  · have hball : ‖‖x‖⁻¹ • x‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
    refine le_iSup₂_of_le (‖x‖⁻¹ • x) hball ?_
    rw [real_inner_inv_norm_smul_self, eNorm_norm]
  · rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((norm_inner_le_norm f x).trans (mul_le_of_le_one_left (norm_nonneg x) hf))

end Real

/-- **Pythagoras along a unit vector**, over `ℝ` or `ℂ`: removing from `x` its component along a
unit vector `e` lowers the squared norm by `‖⟪e, x⟫‖²`. -/
theorem norm_sub_inner_smul_sq {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {e : F} (he : ‖e‖ = 1) (x : F) :
    ‖x - ⟪e, x⟫_𝕜 • e‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪e, x⟫_𝕜‖ ^ 2 := by
  have h : ⟪x, ⟪e, x⟫_𝕜 • e⟫_𝕜 = ((‖⟪e, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_smul_right, ← inner_conj_symm x e, RCLike.mul_conj, RCLike.ofReal_pow]
  rw [norm_sub_sq (𝕜 := 𝕜), h, norm_smul, he, RCLike.ofReal_re]
  ring

/-- **Pythagoras for a translate of a unit vector**, over `ℝ` or `ℂ`: the component of `e + w` along
the unit vector `e` is `1 + ⟪e, w⟫`, and the squared norm of the remainder is
`‖w‖² - ‖⟪e, w⟫‖²`. -/
theorem norm_add_sq_eq_norm_one_add_inner_sq_add {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {e : F} (he : ‖e‖ = 1) (w : F) :
    ‖e + w‖ ^ 2 = ‖1 + ⟪e, w⟫_𝕜‖ ^ 2 + (‖w‖ ^ 2 - ‖⟪e, w⟫_𝕜‖ ^ 2) := by
  rw [@norm_add_sq 𝕜, @norm_add_sq 𝕜 𝕜, he]
  simp

/-- **Pythagoras along a unit vector.** For `‖e‖ = 1`, the component `⟪d, e⟫` of `d` along `e`
and the remainder `d - ⟪d, e⟫ e` satisfy `⟪d, e⟫² + ‖d - ⟪d, e⟫ e‖² = ‖d‖²`. -/
theorem inner_sq_add_norm_sub_sq_eq_norm_sq {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (d : F) {e : F} (he : ‖e‖ = 1) :
    ⟪d, e⟫_ℝ ^ 2 + ‖d - ⟪d, e⟫_ℝ • e‖ ^ 2 = ‖d‖ ^ 2 := by
  rw [real_inner_comm, norm_sub_inner_smul_sq (𝕜 := ℝ) he, Real.norm_eq_abs, sq_abs]
  ring

/-- For `‖e‖ ≤ 1`, the component `⟪d, e⟫` of `d` along `e` and the remainder `d - ⟪d, e⟫ e`
together have length at most `‖d‖`. -/
theorem inner_sq_add_norm_sub_sq_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : F) {e : F} (he : ‖e‖ ≤ 1) : ⟪d, e⟫_ℝ ^ 2 + ‖d - ⟪d, e⟫_ℝ • e‖ ^ 2 ≤ ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have : ‖e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg e) he
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ⟪d, e⟫_ℝ)]

/-- For `‖e‖ ≤ 1`, the remainder `d - ⟪d, e⟫ e` of `d` after removing its component along `e` has
norm at most `‖d‖`. -/
theorem norm_sub_inner_smul_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : F) {e : F} (he : ‖e‖ ≤ 1) : ‖d - ⟪d, e⟫_ℝ • e‖ ≤ ‖d‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [inner_sq_add_norm_sub_sq_le d he, sq_nonneg ⟪d, e⟫_ℝ])

/-- For real unit vectors `e` and `w` with `‖w - e‖ ≤ δ`, the component `⟪e, w⟫` differs from `1`
by at most `δ² / 2`. -/
theorem abs_real_inner_sub_one_le_sq_div_two_of_norm_sub_le {F : Type*}
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] {e w : F} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    {δ : ℝ} (h : ‖w - e‖ ≤ δ) : |⟪e, w⟫_ℝ - 1| ≤ δ ^ 2 / 2 := by
  have hphase : 1 - ⟪e, w⟫_ℝ = ‖w - e‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real, hw, he, real_inner_comm w e]
    ring
  have hsq : ‖w - e‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [abs_sub_comm, hphase, abs_of_nonneg (by positivity)]
  linarith

/-- If `e` is a unit vector and `‖w - e‖ ≤ δ`, the component of `w` orthogonal to `e`
has norm at most `δ`. -/
theorem norm_sub_inner_smul_le_of_norm_sub_le {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {e w : F} (he : ‖e‖ = 1) {δ : ℝ} (h : ‖w - e‖ ≤ δ) :
    ‖w - ⟪e, w⟫_𝕜 • e‖ ≤ δ := by
  have hee : ⟪e, e⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  have heq : (w - e) - ⟪e, w - e⟫_𝕜 • e = w - ⟪e, w⟫_𝕜 • e := by
    rw [inner_sub_right, hee]
    module
  have hle : ‖(w - e) - ⟪e, w - e⟫_𝕜 • e‖ ≤ ‖w - e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_inner_smul_sq he]
    exact sub_le_self _ (sq_nonneg _)
  rw [← heq]
  exact hle.trans h

end TauCeti
