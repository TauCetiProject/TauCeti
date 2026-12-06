/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Gram determinants of pairs

The Gram determinant of two vectors, with inner products valued in a commutative ring, is
`<u, u> * <v, v> - <u, v> * <v, u>`.  Over the reals this is
`<u, u> * <v, v> - <u, v> ^ 2`, the squared area of the parallelogram spanned by the pair and the
denominator in the definition of sectional curvature.

The results here specialize Mathlib's general Gram-matrix API to a pair, exposing the explicit
formula without introducing a second notion of Gram determinant, and record invariance of the
`2 × 2` Gram matrix of a pair under linear isometries (`LinearIsometry.gram_pair`).  The real Gram
determinant `‖u‖² ‖v‖² - ⟪u, v⟫²` of a pair is also differentiated as a function of the pair
(`TauCeti.hasStrictFDerivAt_sq_sub_inner_sq`); in mechanics it is the squared angular momentum
`ℓ² = ‖q‖² ‖p‖² - ⟪q, p⟫²` of a phase-space point `(q, p)`.  Replacing the pair by
`(a q + b p, c q + d p)` multiplies it by `(a d - b c)²`
(`TauCeti.sq_sub_inner_sq_smul_add_smul`), so changes with `a d - b c = ±1` preserve it.
A bilinear form `B = c ⟪·, ·⟫` has `(B(u, u) B(v, v) - B(u, v)²) / det Gram(u, v) = c²` on
linearly independent pairs
(`TauCeti.apply_self_mul_apply_self_sub_sq_div_det_gram_of_eq_mul_inner`).

Over any `RCLike` scalar field `𝕜`, the real part of `(Matrix.gram 𝕜 ![u, v]).det` is
`‖u‖² ‖v‖² - ‖⟪u, v⟫_𝕜‖²` (`Matrix.re_det_gram_fin_two`), which is nonnegative and vanishes iff
Cauchy–Schwarz is saturated (adapted from `naype888-cloud/nava-robertson-schrodinger`,
`D1_CauchyGramInequality`).
-/

public section

open scoped InnerProductSpace Matrix

namespace LinearIsometry

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] (l : E →ₗᵢ[𝕜] F)

/-- A linear isometry preserves the `2 × 2` Gram matrix of a pair. -/
@[simp]
theorem gram_pair (u v : E) : Matrix.gram 𝕜 ![l u, l v] = Matrix.gram 𝕜 ![u, v] := by
  have hcomp : (![l u, l v] : Fin 2 → F) = l ∘ ![u, v] :=
    funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [hcomp, l.gram_comp]

end LinearIsometry

namespace Matrix

/-- The Gram determinant of a pair, for inner products valued in a commutative ring. -/
theorem det_gram_fin_two {𝕜 E : Type*} [CommRing 𝕜] [Inner 𝕜 E] (u v : E) :
    (gram 𝕜 ![u, v]).det =
      inner 𝕜 u u * inner 𝕜 v v - inner 𝕜 u v * inner 𝕜 v u := by
  simp [det_fin_two]

/-- The Gram determinant of a pair in a real inner-product space is its squared parallelogram
area. -/
theorem real_det_gram_fin_two {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    (gram ℝ ![u, v]).det = inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 := by
  rw [det_gram_fin_two, real_inner_comm v u, pow_two]

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Gram determinant of a pair in a real or complex inner-product space equals
`‖u‖² ‖v‖² - ‖⟪u, v⟫_𝕜‖²` coerced into `𝕜`. -/
theorem rclike_det_gram_fin_two (u v : E) :
    (gram 𝕜 ![u, v]).det = ((‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [det_gram_fin_two, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← inner_conj_symm v u, mul_comm (⟪u, v⟫_𝕜), RCLike.conj_mul]
  push_cast
  ring

/-- The real part of the Gram determinant of a pair in a real or complex inner-product space is
`‖u‖² ‖v‖² - ‖⟪u, v⟫_𝕜‖²`. -/
theorem re_det_gram_fin_two (u v : E) :
    RCLike.re (gram 𝕜 ![u, v]).det = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u, v⟫_𝕜‖ ^ 2 := by
  rw [rclike_det_gram_fin_two, RCLike.ofReal_re]

/-- The real part of the `2 × 2` Gram determinant of `(u, v)` equals
`‖u‖² ‖v‖² - ((re ⟪u, v⟫_𝕜)² + (im ⟪u, v⟫_𝕜)²)`. -/
theorem re_det_gram_fin_two_eq_norm_sq_sub (u v : E) :
    RCLike.re (gram 𝕜 ![u, v]).det =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - (RCLike.re ⟪u, v⟫_𝕜 ^ 2 + RCLike.im ⟪u, v⟫_𝕜 ^ 2) := by
  rw [re_det_gram_fin_two, RCLike.norm_sq_eq_def]
  ring

/-- Cauchy–Schwarz is saturated iff the real part of the pair Gram determinant vanishes. -/
theorem re_det_gram_fin_two_eq_zero_iff (u v : E) :
    RCLike.re (gram 𝕜 ![u, v]).det = 0 ↔ ‖⟪u, v⟫_𝕜‖ = ‖u‖ * ‖v‖ := by
  rw [re_det_gram_fin_two, sub_eq_zero, ← mul_pow, eq_comm,
    sq_eq_sq₀ (norm_nonneg _) (by positivity)]

end RCLike

end Matrix

namespace TauCeti

section Normed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The partial gradients of the real Gram determinant `G(q, p) = ‖q‖² ‖p‖² - ⟪q, p⟫²` of a pair
are `∇_q G = 2 ‖p‖² q - 2 ⟪q, p⟫ p` and `∇_p G = 2 ‖q‖² p - 2 ⟪q, p⟫ q`, as a strict derivative. -/
theorem hasStrictFDerivAt_sq_sub_inner_sq (x : V × V) :
    HasStrictFDerivAt (fun y : V × V ↦ ‖y.1‖ ^ 2 * ‖y.2‖ ^ 2 - ⟪y.1, y.2⟫_ℝ ^ 2)
      ((innerSL ℝ ((2 * ‖x.2‖ ^ 2) • x.1 - (2 * ⟪x.1, x.2⟫_ℝ) • x.2)).coprod
        (innerSL ℝ ((2 * ‖x.1‖ ^ 2) • x.2 - (2 * ⟪x.1, x.2⟫_ℝ) • x.1))) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x.1).comp x (hasStrictFDerivAt_fst (p := x))
  have h2 := (hasStrictFDerivAt_norm_sq x.2).comp x (hasStrictFDerivAt_snd (p := x))
  have h12 := (hasStrictFDerivAt_fst (p := x)).inner ℝ (hasStrictFDerivAt_snd (p := x))
  refine ((h1.mul h2).sub (h12.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [real_inner_comm]
  ring

/-- If a bilinear form is `c` times the inner product, then
`(B(u, u) B(v, v) - B(u, v)²) / det Gram(u, v) = c²` on linearly independent vectors. -/
theorem apply_self_mul_apply_self_sub_sq_div_det_gram_of_eq_mul_inner
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {c : ℝ}
    (hB : ∀ u w, B u w = c * ⟪u, w⟫_ℝ) {u v : V} (huv : LinearIndependent ℝ ![u, v]) :
    (B u u * B v v - B u v ^ 2) / (Matrix.gram ℝ ![u, v]).det = c ^ 2 := by
  have hdet := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).2 huv
  rw [Matrix.real_det_gram_fin_two] at hdet ⊢
  rw [hB, hB, hB, div_eq_iff hdet]
  ring

end Normed

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Replacing a pair `(q, p)` by `(a q + b p, c q + d p)` multiplies its real Gram determinant
`‖q‖² ‖p‖² - ⟪q, p⟫²` by the square of the determinant `a d - b c` of the change of basis. -/
theorem sq_sub_inner_sq_smul_add_smul (a b c d : ℝ) (q p : V) :
    ‖a • q + b • p‖ ^ 2 * ‖c • q + d • p‖ ^ 2 - ⟪a • q + b • p, c • q + d • p⟫_ℝ ^ 2 =
      (a * d - b * c) ^ 2 * (‖q‖ ^ 2 * ‖p‖ ^ 2 - ⟪q, p⟫_ℝ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm q p]
  ring

end Seminormed

end TauCeti

namespace InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Robertson–Schrödinger uncertainty.** For any two vectors `x`, `y` in a real or complex
inner-product space, `(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² ≤ ‖x‖² ‖y‖²`. -/
theorem sq_re_inner_add_sq_im_inner_le (x y : H) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 + RCLike.im ⟪x, y⟫_𝕜 ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := (Matrix.posSemidef_gram 𝕜 ![x, y]).re_det_nonneg
  rw [Matrix.re_det_gram_fin_two_eq_norm_sq_sub] at h
  linarith

/-- Saturation of the Robertson–Schrödinger inequality:
`(re ⟪x, y⟫_𝕜)² + (im ⟪x, y⟫_𝕜)² = ‖x‖² ‖y‖²` iff `‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖`. -/
theorem sq_re_inner_add_sq_im_inner_eq_iff (x y : H) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 + RCLike.im ⟪x, y⟫_𝕜 ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 ↔
      ‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖ := by
  rw [← Matrix.re_det_gram_fin_two_eq_zero_iff (𝕜 := 𝕜),
    Matrix.re_det_gram_fin_two_eq_norm_sq_sub, sub_eq_zero, eq_comm]

end InnerProductSpace
