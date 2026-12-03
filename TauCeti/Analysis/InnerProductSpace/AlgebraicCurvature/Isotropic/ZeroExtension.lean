/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.Basic
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# PIC2 as nonnegative complex sectional curvature and as PIC of the zero extension

Let `r` be an algebraic curvature tensor on a real inner product space `V` of dimension at least
four. The real four-frame condition `TauCeti.FourTensor.IsPIC2FourFrame r` asks
`pic2Expression r f l m ≥ 0` for orthonormal four-frames `f` and `l, m ∈ [-1, 1]`. This file proves
that it agrees with two other formulations of PIC2:

* **nonnegative complex sectional curvature**: `r_ℂ(ζ, η, conj ζ, conj η) ≥ 0` for all `ζ, η` in
  the complexification of `V`, that is `isotropicExpression r f ≥ 0` for every four-tuple `f` of
  vectors, orthonormal or not;
* **nonnegative isotropic curvature of the zero extension** of `r` to `V × U`, the pullback of `r`
  along the projection `WithLp.fstL 2 ℝ V U`, for any `U` of dimension at least two (for instance
  `U = ℝ²`).

The substantial implication is from PIC2 to nonnegative complex sectional curvature. Under a change
of basis of the complex plane `P` spanned by `ζ` and `η`, `r_ℂ(ζ, η, conj ζ, conj η)` is multiplied
by `|a d - b c|²` (`TauCeti.FourTensor.IsAlgebraicCurvature.isotropicExpression_smul_add_smul`), so
it suffices to find a basis `x + i y`, `u + i v` of `P` with `x, y, u, v` pairwise orthogonal,
`‖y‖ ≤ ‖x‖` and `‖v‖ ≤ ‖u‖`; there the expression is a positive multiple of a PIC2 expression with
parameters `‖v‖ / ‖u‖` and `‖y‖ / ‖x‖`. The first vector maximizes
`(‖x‖² - ‖y‖²) / (‖x‖² + ‖y‖²)`, the real part of the complex bilinear square of `x + i y` over its
Hermitian square, on `P`. The first variation at this maximum makes every vector of `P` that is
Hermitian-orthogonal to it orthogonal to it in real terms, and a phase normalizes the second
vector.

The reaction `Q` commutes with zero extension
(`TauCeti.FourTensor.reactionTensor_compContinuousLinearMap_fstL`), so invariance of nonnegative
isotropic curvature under the ODE `R' = Q(R)` on `V × U` gives invariance of PIC2 on `V`.

## Main results

* `TauCeti.FourTensor.IsPIC2FourFrame.isotropicExpression_nonneg`: PIC2 implies nonnegative
  complex sectional curvature, in dimension at least four.
* `TauCeti.FourTensor.isPIC2FourFrame_iff_forall_isotropicExpression_nonneg`: the equivalence.
* `TauCeti.FourTensor.IsPIC2FourFrame.compContinuousLinearMap`: PIC2 is preserved by pullback
  along continuous linear maps.
* `TauCeti.FourTensor.isPICFourFrame_compContinuousLinearMap_fstL_iff`: PIC2 is nonnegative
  isotropic curvature of the zero extension.
* `TauCeti.FourTensor.isReactionInvariant_isPIC2FourFrame_of_isReactionInvariant_isPICFourFrame`:
  PIC preservation by the reaction ODE gives PIC2 preservation.

## References

* S. Brendle and R. Schoen, *Manifolds with 1/4-pinched curvature are space forms*,
  J. Amer. Math. Soc. 22 (2009), 287–307, Section 3 and Proposition 21.
-/

public section

open Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace TauCeti.FourTensor

section NormalForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On a frame `(a e₀, b e₁, c e₂, d e₃)` the isotropic expression is the PIC2 expression of the
frame `e` with parameters `d / c` and `b / a`, scaled by `(a c)²`. -/
private theorem isotropicExpression_smul_vec {r : FourTensor V} (e₀ e₁ e₂ e₃ : V) {a c : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (b d : ℝ) :
    isotropicExpression r ![a • e₀, b • e₁, c • e₂, d • e₃] =
      (a * c) ^ 2 * pic2Expression r ![e₀, e₁, e₂, e₃] (d / c) (b / a) := by
  simp only [isotropicExpression_apply, pic2Expression_def, Matrix.cons_val, apply_smul_first,
    apply_smul_second, apply_smul_third, apply_smul_fourth]
  field_simp

private theorem isotropicExpression_vec_zero_zero_left (r : FourTensor V) (u v : V) :
    isotropicExpression r ![0, 0, u, v] = 0 := by
  have h0 (a b c : V) : r ![0, a, b, c] = 0 := r.map_coord_zero 0 rfl
  simp [isotropicExpression_apply, h0]

private theorem isotropicExpression_vec_zero_zero_right (r : FourTensor V) (x y : V) :
    isotropicExpression r ![x, y, 0, 0] = 0 := by
  have h1 (a b c : V) : r ![a, 0, b, c] = 0 := r.map_coord_zero 1 rfl
  have h2 (a b c : V) : r ![a, b, 0, c] = 0 := r.map_coord_zero 2 rfl
  simp [isotropicExpression_apply, h1, h2]

/-- A unit vector `e` with `y = ‖y‖ e` orthogonal to three given vectors, in dimension at least
four, when `y` itself is orthogonal to them. -/
private theorem exists_unit_smul_eq_of_inner_eq_zero (hn : 4 ≤ Module.finrank ℝ V)
    {y a b c : V} (ha : ⟪a, y⟫_ℝ = 0) (hb : ⟪b, y⟫_ℝ = 0) (hc : ⟪c, y⟫_ℝ = 0) :
    ∃ e : V, ‖e‖ = 1 ∧ y = ‖y‖ • e ∧ ⟪a, e⟫_ℝ = 0 ∧ ⟪b, e⟫_ℝ = 0 ∧ ⟪c, e⟫_ℝ = 0 := by
  classical
  rcases eq_or_ne y 0 with rfl | hy
  · obtain ⟨e, he, horth⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank
      (𝕜 := ℝ) {a, b, c} ((Finset.card_le_three).trans_lt (by omega))
    exact ⟨e, he, by simp, horth a (by simp), horth b (by simp), horth c (by simp)⟩
  · refine ⟨‖y‖⁻¹ • y, norm_smul_inv_norm hy, (smul_inv_smul₀ (norm_ne_zero_iff.2 hy) y).symm,
      ?_, ?_, ?_⟩ <;> simp [inner_smul_right, ha, hb, hc]

/-- **PIC2 on orthogonal frames.** If `r` satisfies PIC2 and `x, y, u, v` are pairwise orthogonal
with `‖y‖ ≤ ‖x‖` and `‖v‖ ≤ ‖u‖`, the isotropic expression of `(x, y, u, v)` is nonnegative: it is
a positive multiple of a PIC2 expression with parameters `‖v‖ / ‖u‖` and `‖y‖ / ‖x‖` in `[0, 1]`. -/
private theorem IsPIC2FourFrame.isotropicExpression_nonneg_of_inner_eq_zero {r : FourTensor V}
    (h : IsPIC2FourFrame r) (hn : 4 ≤ Module.finrank ℝ V) {x y u v : V} (hxy : ⟪x, y⟫_ℝ = 0)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0) (hyu : ⟪y, u⟫_ℝ = 0)
    (hyv : ⟪y, v⟫_ℝ = 0) (hyx : ‖y‖ ≤ ‖x‖) (hvu : ‖v‖ ≤ ‖u‖) :
    0 ≤ isotropicExpression r ![x, y, u, v] := by
  rcases eq_or_ne x 0 with rfl | hx
  · obtain rfl : y = 0 := norm_le_zero_iff.1 (hyx.trans_eq norm_zero)
    simp [isotropicExpression_vec_zero_zero_left]
  rcases eq_or_ne u 0 with rfl | hu
  · obtain rfl : v = 0 := norm_le_zero_iff.1 (hvu.trans_eq norm_zero)
    simp [isotropicExpression_vec_zero_zero_right]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  obtain ⟨e₁, he₁, hye₁, hxe₁, hue₁, hve₁⟩ := exists_unit_smul_eq_of_inner_eq_zero hn hxy
    (real_inner_comm y u ▸ hyu) (real_inner_comm y v ▸ hyv)
  obtain ⟨e₃, he₃, hve₃, hxe₃, hue₃, he₁e₃⟩ := exists_unit_smul_eq_of_inner_eq_zero hn hxv huv
    (real_inner_comm v e₁ ▸ hve₁)
  set e₀ := ‖x‖⁻¹ • x
  set e₂ := ‖u‖⁻¹ • u
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hx
  have he₂ : ‖e₂‖ = 1 := norm_smul_inv_norm hu
  have hxe : x = ‖x‖ • e₀ := (smul_inv_smul₀ hx' x).symm
  have hue : u = ‖u‖ • e₂ := (smul_inv_smul₀ hu' u).symm
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, inner_smul_left, hxe₁]
  have he₀₂ : ⟪e₀, e₂⟫_ℝ = 0 := by simp [e₀, e₂, inner_smul_left, inner_smul_right, hxu]
  have he₀₃ : ⟪e₀, e₃⟫_ℝ = 0 := by simp [e₀, inner_smul_left, hxe₃]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    simp [e₂, inner_smul_right, real_inner_comm u e₁, hue₁]
  have he₂₃ : ⟪e₂, e₃⟫_ℝ = 0 := by simp [e₂, inner_smul_left, hue₃]
  have hf : Orthonormal ℝ ![e₀, e₁, e₂, e₃] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [he₀, he₁, he₂, he₃, he₀₁, he₀₂, he₀₃, he₁₂, he₁e₃, he₂₃,
        real_inner_comm e₀, real_inner_comm e₁, real_inner_comm e₂]
  have hl : ‖v‖ / ‖u‖ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg (norm_nonneg v) (norm_nonneg u)],
      div_le_one_of_le₀ hvu (norm_nonneg u)⟩
  have hm : ‖y‖ / ‖x‖ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg (norm_nonneg y) (norm_nonneg x)],
      div_le_one_of_le₀ hyx (norm_nonneg x)⟩
  rw [hxe, hye₁, hue, hve₃, isotropicExpression_smul_vec e₀ e₁ e₂ e₃ hx' hu']
  exact mul_nonneg (sq_nonneg _) ((isPIC2FourFrame_def r).1 h _ hf _ hl _ hm)


/-- `‖ξ.re‖² - ‖ξ.im‖²`, the real part of the complex bilinear square `g(ξ, ξ)` of `ξ`. -/
private def bilinSq (ξ : Complexification V) : ℝ := ‖ξ.re‖ ^ 2 - ‖ξ.im‖ ^ 2

/-- `‖ξ.re‖² + ‖ξ.im‖²`, the Hermitian square norm `h(ξ, ξ)` of `ξ`. -/
private def hermSq (ξ : Complexification V) : ℝ := ‖ξ.re‖ ^ 2 + ‖ξ.im‖ ^ 2

private theorem bilinSq_ofReal_smul (t : ℝ) (ξ : Complexification V) :
    bilinSq ((t : ℂ) • ξ) = t ^ 2 * bilinSq ξ := by
  simp [bilinSq, norm_smul, mul_pow]
  ring

private theorem hermSq_ofReal_smul (t : ℝ) (ξ : Complexification V) :
    hermSq ((t : ℂ) • ξ) = t ^ 2 * hermSq ξ := by
  simp [hermSq, norm_smul, mul_pow]
  ring

/-- If `2 t B + t² C ≥ 0` for every real `t`, written for the quadratic form
`α ‖·‖² + β ‖·‖²` on pairs of vectors vanishing at `(x, y)`, then the polar value `B` vanishes. -/
private theorem inner_add_inner_eq_zero {α β : ℝ} {x y u v : V}
    (h : ∀ t : ℝ, 0 ≤ α * ‖x + t • u‖ ^ 2 + β * ‖y + t • v‖ ^ 2)
    (h0 : α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 = 0) : α * ⟪x, u⟫_ℝ + β * ⟪y, v⟫_ℝ = 0 := by
  set B := α * ⟪x, u⟫_ℝ + β * ⟪y, v⟫_ℝ
  set C := α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2
  have hexp (t : ℝ) : α * ‖x + t • u‖ ^ 2 + β * ‖y + t • v‖ ^ 2 = 2 * t * B + t ^ 2 * C := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_smul_right, inner_smul_right, norm_smul,
      norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    linear_combination h0
  -- The quadratic `t ↦ C t² + 2 B t` is nonnegative, so its discriminant `4 B²` is not positive.
  have hdisc := discrim_le_zero (a := C) (b := 2 * B) (c := 0) fun t ↦ by
    linarith [h t, hexp t]
  rw [discrim] at hdisc
  nlinarith [sq_nonneg B]

/-- **First variation at a maximum.** If `ξ` maximizes the ratio `bilinSq / hermSq` on the real
line through it in direction `η`, with maximal value `M`, then the polarization of
`M hermSq - bilinSq` vanishes on `(ξ, η)`. -/
private theorem polar_eq_zero {M : ℝ} {ξ η : Complexification V}
    (h0 : bilinSq ξ = M * hermSq ξ)
    (h : ∀ t : ℝ, bilinSq (ξ + (t : ℂ) • η) ≤ M * hermSq (ξ + (t : ℂ) • η)) :
    (M - 1) * ⟪ξ.re, η.re⟫_ℝ + (M + 1) * ⟪ξ.im, η.im⟫_ℝ = 0 := by
  refine inner_add_inner_eq_zero (fun t ↦ ?_) ?_
  · have := h t
    simp only [bilinSq, hermSq, Complexification.add_re, Complexification.add_im,
      Complexification.smul_re, Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, sub_zero, zero_add] at this
    linarith
  · simp only [bilinSq, hermSq] at h0
    linarith

/-- **Existence of a maximizing direction.** On the complex plane spanned by linearly independent
`z, w`, the ratio `bilinSq / hermSq` attains its maximum `M` at some `p₁ z + p₂ w`. -/
private theorem exists_bilinSq_eq_mul_hermSq (z w : Complexification V)
    (hind : ∀ q : ℂ × ℂ, q.1 • z + q.2 • w = 0 → q = 0) :
    ∃ p : ℂ × ℂ, 0 < hermSq (p.1 • z + p.2 • w) ∧ ∃ M : ℝ,
      bilinSq (p.1 • z + p.2 • w) = M * hermSq (p.1 • z + p.2 • w) ∧
      ∀ q : ℂ × ℂ, bilinSq (q.1 • z + q.2 • w) ≤ M * hermSq (q.1 • z + q.2 • w) := by
  set v : ℂ × ℂ → Complexification V := fun q ↦ q.1 • z + q.2 • w with hv_def
  have hv : Continuous v := by fun_prop
  have hre : Continuous fun q ↦ (v q).re := by
    convert (Complexification.reCLM V).continuous.comp hv using 1
    funext q
    simp
  have him : Continuous fun q ↦ (v q).im := by
    convert (Complexification.imCLM V).continuous.comp hv using 1
    funext q
    simp
  have hpos (q : ℂ × ℂ) (hq : q ≠ 0) : 0 < hermSq (v q) := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h ↦ hq (hind q ?_)
    have h₁ : ‖(v q).re‖ = 0 := by nlinarith [sq_nonneg ‖(v q).re‖, sq_nonneg ‖(v q).im‖]
    have h₂ : ‖(v q).im‖ = 0 := by nlinarith [sq_nonneg ‖(v q).re‖, sq_nonneg ‖(v q).im‖]
    exact Complexification.ext (norm_eq_zero.1 h₁) (norm_eq_zero.1 h₂)
  have hcont : ContinuousOn (fun q ↦ bilinSq (v q) / hermSq (v q)) (Metric.sphere 0 1) := by
    refine ContinuousOn.div (by unfold bilinSq; fun_prop) (by unfold hermSq; fun_prop)
      fun q hq ↦ (hpos q (ne_zero_of_mem_sphere one_ne_zero ⟨q, hq⟩)).ne'
  obtain ⟨p, hpS, hp⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).exists_isMaxOn
    ⟨(1, 0), by simp⟩ hcont
  have hp0 : p ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨p, hpS⟩
  refine ⟨p, hpos p hp0, bilinSq (v p) / hermSq (v p), (div_mul_cancel₀ _ (hpos p hp0).ne').symm,
    fun q ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp [bilinSq, hermSq]
  -- Rescale `q` onto the unit sphere; the ratio is unchanged.
  set c : ℝ := ‖q‖⁻¹
  have hcq : (c : ℂ) • q ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
    simp [norm_smul, c, hq]
  have hvq : v ((c : ℂ) • q) = (c : ℂ) • v q := by
    simp only [hv_def, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul]
  have hmax := isMaxOn_iff.1 hp _ hcq
  rw [hvq, bilinSq_ofReal_smul, hermSq_ofReal_smul, mul_div_mul_left _ _ (by positivity)] at hmax
  exact (div_le_iff₀ (hpos q hq)).1 hmax

/-- **Phase normalization.** Every complex vector `ξ` has a nonzero multiple `ω ξ` whose real and
imaginary parts are orthogonal, with the real part the longer one: choose `ω` with `ω² g(ξ, ξ) ≥ 0`
for the complex bilinear square `g(ξ, ξ) = ‖ξ.re‖² - ‖ξ.im‖² + 2 i ⟪ξ.re, ξ.im⟫`. -/
private theorem exists_smul_inner_re_im_eq_zero (ξ : Complexification V) :
    ∃ ω : ℂ, ω ≠ 0 ∧ ⟪(ω • ξ).re, (ω • ξ).im⟫_ℝ = 0 ∧ ‖(ω • ξ).im‖ ≤ ‖(ω • ξ).re‖ := by
  obtain ⟨ω, hω, hγω⟩ := Complex.exists_norm_eq_one_mul_sq_eq_neg_norm
    (-⟨‖ξ.re‖ ^ 2 - ‖ξ.im‖ ^ 2, 2 * ⟪ξ.re, ξ.im⟫_ℝ⟩)
  have hre := congrArg Complex.re hγω
  have him := congrArg Complex.im hγω
  simp only [norm_neg, neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    pow_two, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hsq (a b : ℝ) (u v : V) :
      ‖a • u - b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 - 2 * (a * b) * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  have hsq' (a b : ℝ) (u v : V) :
      ‖b • u + a • v‖ ^ 2 = b ^ 2 * ‖u‖ ^ 2 + 2 * (a * b) * ⟪u, v⟫_ℝ + a ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial]
    ring
  refine ⟨ω, fun h ↦ by simp [h] at hω, ?_, ?_⟩
  · simp only [Complexification.smul_re, Complexification.smul_im, inner_sub_left,
      inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_comm ξ.re ξ.im]
    linear_combination -him / 2
  · have hre' := neg_inj.1 hre
    have hnn : 0 ≤ (‖ξ.re‖ * ‖ξ.re‖ - ‖ξ.im‖ * ‖ξ.im‖) * (ω.re * ω.re - ω.im * ω.im) -
        2 * ⟪ξ.re, ξ.im⟫_ℝ * (ω.re * ω.im + ω.im * ω.re) := hre' ▸ norm_nonneg _
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    simp only [Complexification.smul_re, Complexification.smul_im, hsq, hsq']
    nlinarith [hnn]

/-- At a maximum `ξ` of `bilinSq / hermSq` on a complex subspace, with value `M`, the vector `ξ`
is already phase-normalized: `ξ.re ⊥ ξ.im` and `‖ξ.im‖ ≤ ‖ξ.re‖`. -/
private theorem inner_re_im_eq_zero_of_isMax {M : ℝ} {ξ : Complexification V}
    (hpos : 0 < hermSq ξ) (h0 : bilinSq ξ = M * hermSq ξ)
    (hI : bilinSq (Complex.I • ξ) ≤ M * hermSq (Complex.I • ξ))
    (hpolar : (M - 1) * ⟪ξ.re, (Complex.I • ξ).re⟫_ℝ + (M + 1) * ⟪ξ.im, (Complex.I • ξ).im⟫_ℝ = 0) :
    ⟪ξ.re, ξ.im⟫_ℝ = 0 ∧ ‖ξ.im‖ ≤ ‖ξ.re‖ := by
  simp only [bilinSq, hermSq, Complexification.smul_re, Complexification.smul_im, Complex.I_re,
    Complex.I_im, zero_smul, one_smul, zero_sub, add_zero, norm_neg, inner_neg_right,
    real_inner_comm ξ.re ξ.im] at hpos h0 hI hpolar
  refine ⟨by linear_combination hpolar / 2, ?_⟩
  -- Adding the inequality at `I ξ` to the equality at `ξ` gives `0 ≤ 2 M hermSq ξ`, so `0 ≤ M`.
  have hM : 0 ≤ M := by
    by_contra hM
    have := mul_neg_of_neg_of_pos (not_le.1 hM) hpos
    linarith
  nlinarith [norm_nonneg ξ.re, norm_nonneg ξ.im, mul_nonneg hM hpos.le]

/-- If `η` is Hermitian-orthogonal to `ξ` and the polarization of `M hermSq - bilinSq` vanishes on
`(ξ, η)` and `(ξ, I η)`, then the real and imaginary parts of `ξ` are orthogonal to those of `η`. -/
private theorem inner_eq_zero_of_polar {M : ℝ} {ξ η : Complexification V}
    (h₁ : ⟪η.re, ξ.re⟫_ℝ + ⟪η.im, ξ.im⟫_ℝ = 0) (h₂ : ⟪η.im, ξ.re⟫_ℝ - ⟪η.re, ξ.im⟫_ℝ = 0)
    (hp : (M - 1) * ⟪ξ.re, η.re⟫_ℝ + (M + 1) * ⟪ξ.im, η.im⟫_ℝ = 0)
    (hpI : (M - 1) * ⟪ξ.re, (Complex.I • η).re⟫_ℝ +
      (M + 1) * ⟪ξ.im, (Complex.I • η).im⟫_ℝ = 0) :
    ⟪ξ.re, η.re⟫_ℝ = 0 ∧ ⟪ξ.re, η.im⟫_ℝ = 0 ∧ ⟪ξ.im, η.re⟫_ℝ = 0 ∧ ⟪ξ.im, η.im⟫_ℝ = 0 := by
  simp only [Complexification.smul_re, Complexification.smul_im, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, zero_sub, add_zero, inner_neg_right] at hpI
  rw [real_inner_comm ξ.re η.re, real_inner_comm ξ.im η.im] at h₁
  rw [real_inner_comm ξ.re η.im, real_inner_comm ξ.im η.re] at h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (hp - (M + 1) * h₁) / (-2)
  · linear_combination (hpI + (M + 1) * h₂) / 2
  · linear_combination (hpI + (M - 1) * h₂) / 2
  · linear_combination (hp - (M - 1) * h₁) / 2

/-- **Gram–Schmidt step.** For `ξ ≠ 0`, some `η₀ - c ξ` is Hermitian-orthogonal to `ξ`:
`h(η, ξ) = ⟪η.re, ξ.re⟫ + ⟪η.im, ξ.im⟫ + i (⟪η.im, ξ.re⟫ - ⟪η.re, ξ.im⟫)` vanishes. -/
private theorem exists_hermitian_orthogonal_sub_smul {ξ : Complexification V}
    (hξ : hermSq ξ ≠ 0) (η₀ : Complexification V) :
    ∃ c : ℂ, ⟪(η₀ - c • ξ).re, ξ.re⟫_ℝ + ⟪(η₀ - c • ξ).im, ξ.im⟫_ℝ = 0 ∧
      ⟪(η₀ - c • ξ).im, ξ.re⟫_ℝ - ⟪(η₀ - c • ξ).re, ξ.im⟫_ℝ = 0 := by
  refine ⟨⟨(⟪η₀.re, ξ.re⟫_ℝ + ⟪η₀.im, ξ.im⟫_ℝ) / hermSq ξ,
    (⟪η₀.im, ξ.re⟫_ℝ - ⟪η₀.re, ξ.im⟫_ℝ) / hermSq ξ⟩, ?_, ?_⟩ <;>
  · simp only [hermSq] at hξ ⊢
    simp only [Complexification.sub_re, Complexification.sub_im, Complexification.smul_re,
      Complexification.smul_im, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_comm ξ.re ξ.im]
    field_simp
    ring

/-- The determinant of `p` and `ω ((-conj p₂, conj p₁) - c p)` is `ω (|p₁|² + |p₂|²)`, nonzero for
`p ≠ 0` and `ω ≠ 0`. -/
private theorem det_smul_sub_smul_ne_zero {p : ℂ × ℂ} (hp : p ≠ 0) (c : ℂ) {ω : ℂ} (hω : ω ≠ 0) :
    p.1 * (ω • ((-conj p.2, conj p.1) - c • p)).2 -
      p.2 * (ω • ((-conj p.2, conj p.1) - c • p)).1 ≠ 0 := by
  have hdet : p.1 * (ω • ((-conj p.2, conj p.1) - c • p)).2 -
      p.2 * (ω • ((-conj p.2, conj p.1) - c • p)).1 =
        ω * ((Complex.normSq p.1 + Complex.normSq p.2 : ℝ) : ℂ) := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
      Complex.ofReal_add, ← Complex.mul_conj]
    ring
  rw [hdet]
  refine mul_ne_zero hω (Complex.ofReal_ne_zero.2 (ne_of_gt ?_))
  rcases ne_or_eq p.1 0 with h1 | h1
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h1) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
      (Complex.normSq_pos.2 fun h2 ↦ hp (Prod.ext h1 h2))

/-- **Normal form of a complex plane.** If `z, w` are linearly independent, some basis
`ζ = p₁ z + p₂ w`, `η = q₁ z + q₂ w` of their span has pairwise orthogonal real and imaginary parts
with `‖ζ.im‖ ≤ ‖ζ.re‖` and `‖η.im‖ ≤ ‖η.re‖`; for `r` satisfying PIC2 the isotropic expression of
`(ζ.re, ζ.im, η.re, η.im)` is therefore nonnegative. The vector `ζ` maximizes `bilinSq / hermSq`
on the plane, `η` is Hermitian-orthogonal to it, and the phase of `η` is then normalized. -/
private theorem exists_det_ne_zero_isotropicExpression_nonneg {r : FourTensor V}
    (h : IsPIC2FourFrame r) (hn : 4 ≤ Module.finrank ℝ V) (z w : Complexification V)
    (hind : ∀ q : ℂ × ℂ, q.1 • z + q.2 • w = 0 → q = 0) :
    ∃ p q : ℂ × ℂ, p.1 * q.2 - p.2 * q.1 ≠ 0 ∧
      0 ≤ isotropicExpression r ![(p.1 • z + p.2 • w).re, (p.1 • z + p.2 • w).im,
        (q.1 • z + q.2 • w).re, (q.1 • z + q.2 • w).im] := by
  obtain ⟨p, hpos, M, heq, hle⟩ := exists_bilinSq_eq_mul_hermSq z w hind
  set v : ℂ × ℂ → Complexification V := fun q ↦ q.1 • z + q.2 • w with hv_def
  replace hpos : 0 < hermSq (v p) := hpos
  replace heq : bilinSq (v p) = M * hermSq (v p) := heq
  replace hle : ∀ q, bilinSq (v q) ≤ M * hermSq (v q) := hle
  have hv_add (q : ℂ × ℂ) (c : ℂ) : v (p + c • q) = v p + c • v q := by
    simp only [hv_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_smul,
      smul_add, smul_eq_mul, mul_smul]
    abel
  have hv_smul (c : ℂ) (q : ℂ × ℂ) : v (c • q) = c • v q := by
    simp only [hv_def, Prod.smul_fst, Prod.smul_snd, smul_add, smul_eq_mul, mul_smul]
  have hv_sub (q : ℂ × ℂ) (c : ℂ) : v (q - c • p) = v q - c • v p := by
    simp only [hv_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_smul,
      smul_add, smul_eq_mul, mul_smul]
    abel
  have hpolar (q : ℂ × ℂ) :
      (M - 1) * ⟪(v p).re, (v q).re⟫_ℝ + (M + 1) * ⟪(v p).im, (v q).im⟫_ℝ = 0 :=
    polar_eq_zero heq fun t ↦ hv_add q t ▸ hle _
  -- `ζ = v p` is phase-normalized.
  obtain ⟨hxy, hyx⟩ := inner_re_im_eq_zero_of_isMax hpos heq (hv_smul _ p ▸ hle (Complex.I • p))
    (hv_smul _ p ▸ hpolar (Complex.I • p))
  -- `η₁ = v q₁` is Hermitian-orthogonal to `ζ`, hence orthogonal to it in real terms.
  obtain ⟨c, h₁, h₂⟩ := exists_hermitian_orthogonal_sub_smul hpos.ne' (v (-conj p.2, conj p.1))
  rw [← hv_sub] at h₁ h₂
  set q₁ : ℂ × ℂ := (-conj p.2, conj p.1) - c • p
  obtain ⟨hxu, hxv, hyu, hyv⟩ := inner_eq_zero_of_polar h₁ h₂ (hpolar q₁)
    (hv_smul _ q₁ ▸ hpolar (Complex.I • q₁))
  -- Normalizing the phase of `η₁` gives the second vector.
  obtain ⟨ω, hω, huv, hvu⟩ := exists_smul_inner_re_im_eq_zero (v q₁)
  have hp : p ≠ 0 := by rintro rfl; simp [hv_def, hermSq] at hpos
  refine ⟨p, ω • q₁, det_smul_sub_smul_ne_zero hp c hω, ?_⟩
  have key : 0 ≤ isotropicExpression r ![(v p).re, (v p).im, (v (ω • q₁)).re,
      (v (ω • q₁)).im] := by
    rw [hv_smul]
    refine h.isotropicExpression_nonneg_of_inner_eq_zero hn hxy huv ?_ ?_ ?_ ?_ hyx hvu <;>
      simp [inner_sub_right, inner_add_right, inner_smul_right, hxu, hxv, hyu, hyv]
  -- `v` is a local definition, so `key` is the goal
  exact key

/-- **PIC2 implies nonnegative complex sectional curvature.** In dimension at least four, an
algebraic curvature tensor satisfying PIC2 has `r_ℂ(ζ, η, conj ζ, conj η) ≥ 0` for all complex
vectors `ζ = f₀ + i f₁` and `η = f₂ + i f₃`: its isotropic expression is nonnegative on every
four-tuple of vectors, orthonormal or not. -/
theorem IsPIC2FourFrame.isotropicExpression_nonneg {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (h : IsPIC2FourFrame r) (hn : 4 ≤ Module.finrank ℝ V)
    (f : Fin 4 → V) : 0 ≤ isotropicExpression r f := by
  set z : Complexification V := ⟨f 0, f 1⟩
  set w : Complexification V := ⟨f 2, f 3⟩
  have hf : f = ![z.re, z.im, w.re, w.im] := by ext i; fin_cases i <;> rfl
  rw [hf]
  by_cases hind : ∀ q : ℂ × ℂ, q.1 • z + q.2 • w = 0 → q = 0
  · obtain ⟨p, q, hdet, hnn⟩ := exists_det_ne_zero_isotropicExpression_nonneg h hn z w hind
    rw [hr.isotropicExpression_smul_add_smul] at hnn
    exact (mul_nonneg_iff_of_pos_left (Complex.normSq_pos.2 hdet)).1 hnn
  -- A linear relation between `z` and `w` makes the expression vanish.
  simp only [not_forall, exists_prop] at hind
  obtain ⟨q, hq, hq0⟩ := hind
  rcases ne_or_eq q.1 0 with h1 | h1
  · have := hr.isotropicExpression_smul_add_smul q.1 q.2 0 1 z w
    rw [hq] at this
    simp only [Complexification.zero_re, Complexification.zero_im, zero_smul, one_smul, zero_add,
      mul_one, mul_zero, sub_zero, isotropicExpression_vec_zero_zero_left] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Complex.normSq_pos.2 h1).ne' ▸ le_rfl
  · have h2 : q.2 ≠ 0 := fun h2 ↦ hq0 (Prod.ext h1 h2)
    have := hr.isotropicExpression_smul_add_smul 1 0 q.1 q.2 z w
    rw [hq] at this
    simp only [Complexification.zero_re, Complexification.zero_im, zero_smul, one_smul, add_zero,
      one_mul, zero_mul, sub_zero, isotropicExpression_vec_zero_zero_right] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Complex.normSq_pos.2 h2).ne' ▸ le_rfl

/-- If the isotropic expression of `r` is nonnegative on every four-tuple of vectors, then `r`
satisfies PIC2. -/
theorem isPIC2FourFrame_of_forall_isotropicExpression_nonneg {r : FourTensor V}
    (h : ∀ f : Fin 4 → V, 0 ≤ isotropicExpression r f) : IsPIC2FourFrame r :=
  (isPIC2FourFrame_def r).2 fun f _ l _ m _ ↦ pic2Expression_eq_isotropicExpression r f l m ▸ h _

/-- **PIC2 is nonnegative complex sectional curvature.** In dimension at least four, an algebraic
curvature tensor satisfies PIC2 exactly when its isotropic expression is nonnegative on every
four-tuple of vectors, that is `r_ℂ(ζ, η, conj ζ, conj η) ≥ 0` for all complex vectors `ζ, η`. -/
theorem isPIC2FourFrame_iff_forall_isotropicExpression_nonneg {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (hn : 4 ≤ Module.finrank ℝ V) :
    IsPIC2FourFrame r ↔ ∀ f : Fin 4 → V, 0 ≤ isotropicExpression r f :=
  ⟨fun h ↦ h.isotropicExpression_nonneg hr hn, isPIC2FourFrame_of_forall_isotropicExpression_nonneg⟩

/-- In dimension at least four, PIC2 is preserved by pullback along any continuous linear map. -/
theorem IsPIC2FourFrame.compContinuousLinearMap {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {r : FourTensor V} (hr : IsAlgebraicCurvature r)
    (h : IsPIC2FourFrame r) (hn : 4 ≤ Module.finrank ℝ V) (L : W →L[ℝ] V) :
    IsPIC2FourFrame (r.compContinuousLinearMap fun _ ↦ L) :=
  isPIC2FourFrame_of_forall_isotropicExpression_nonneg fun f ↦ by
    rw [isotropicExpression_def, pic2Expression_compContinuousLinearMap, ← isotropicExpression_def]
    exact h.isotropicExpression_nonneg hr hn _

end NormalForm

section ZeroExtension

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- If the zero extension of `r` from `V` to `V × U`, with `U` of dimension at least two, has
nonnegative isotropic curvature, then `r` satisfies PIC2. On the orthonormal frame
`(f₀, m f₁ + √(1 - m²) e₁, f₂, l f₃ + √(1 - l²) e₂)` of `V × U`, for orthonormal `e₁, e₂` in `U`,
the isotropic expression of the zero extension is `pic2Expression r f l m`. -/
theorem isPIC2FourFrame_of_isPICFourFrame_compContinuousLinearMap_fstL {r : FourTensor V}
    (hU : 2 ≤ Module.finrank ℝ U)
    (h : IsPICFourFrame (r.compContinuousLinearMap fun _ ↦ WithLp.fstL 2 ℝ V U)) :
    IsPIC2FourFrame r := by
  classical
  refine (isPIC2FourFrame_def r).2 fun f hf l hl m hm ↦ ?_
  obtain ⟨e₁, he₁, -⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    (∅ : Finset U) (by simp; omega)
  obtain ⟨e₂, he₂, he₁₂⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    {e₁} (by simp; omega)
  have hnorm (c : ℝ) (hc : c ∈ Icc (-1 : ℝ) 1) (x : V) (hx : ‖x‖ = 1) (e : U) (he : ‖e‖ = 1) :
      ‖WithLp.toLp 2 (c • x, √(1 - c ^ 2) • e)‖ = 1 := by
    have hc' : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    rw [WithLp.prod_norm_eq_of_L2]
    simp [norm_smul, hx, he, sq_abs, Real.sq_sqrt hc']
  set F : Fin 4 → WithLp 2 (V × U) := ![WithLp.toLp 2 (f 0, 0),
    WithLp.toLp 2 (m • f 1, √(1 - m ^ 2) • e₁), WithLp.toLp 2 (f 2, 0),
    WithLp.toLp 2 (l • f 3, √(1 - l ^ 2) • e₂)]
  have hF : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro i j
    have hfij := orthonormal_iff_ite.1 hf
    fin_cases i <;> fin_cases j <;>
      simp [F, WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, hfij, hf.1 0, hf.1 2,
        hnorm m hm (f 1) (hf.1 1) e₁ he₁, hnorm l hl (f 3) (hf.1 3) e₂ he₂, he₁₂ e₁ (by simp),
        real_inner_comm e₁ e₂]
  have hπF : (WithLp.fstL 2 ℝ V U) ∘ F = ![f 0, m • f 1, f 2, l • f 3] := by
    ext i; fin_cases i <;> simp [F]
  have := (isPICFourFrame_def _).1 h F hF
  rwa [isotropicExpression_def, pic2Expression_compContinuousLinearMap, hπF,
    ← isotropicExpression_def, ← pic2Expression_eq_isotropicExpression] at this

/-- **PIC2 is nonnegative isotropic curvature of the zero extension.** In dimension at least four,
an algebraic curvature tensor `r` on `V` satisfies PIC2 exactly when its zero extension to `V × U`,
for any `U` of dimension at least two, has nonnegative isotropic curvature. -/
theorem isPICFourFrame_compContinuousLinearMap_fstL_iff {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (hn : 4 ≤ Module.finrank ℝ V) (hU : 2 ≤ Module.finrank ℝ U) :
    IsPICFourFrame (r.compContinuousLinearMap fun _ ↦ WithLp.fstL 2 ℝ V U) ↔ IsPIC2FourFrame r :=
  ⟨isPIC2FourFrame_of_isPICFourFrame_compContinuousLinearMap_fstL hU,
    fun h ↦ (h.compContinuousLinearMap hr hn _).isPICFourFrame⟩

/-- **PIC preservation gives PIC2 preservation.** The reaction `Q` commutes with zero extension,
so if the algebraic curvature tensors with nonnegative isotropic curvature on `V × U` are
invariant under `R' = Q(R)`, for `U` of dimension at least two, then so are the algebraic curvature
tensors satisfying PIC2 on `V`, in dimension at least four. -/
theorem isReactionInvariant_isPIC2FourFrame_of_isReactionInvariant_isPICFourFrame
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] (hn : 4 ≤ Module.finrank ℝ V)
    (hU : 2 ≤ Module.finrank ℝ U)
    (h : IsReactionInvariant
      {q : FourTensor (WithLp 2 (V × U)) | IsAlgebraicCurvature q ∧ IsPICFourFrame q}) :
    IsReactionInvariant {r : FourTensor V | IsAlgebraicCurvature r ∧ IsPIC2FourFrame r} := by
  refine isReactionInvariant_iff.2 fun R a b hR hR' ha ↦ ?_
  set L : FourTensor V →L[ℝ] FourTensor (WithLp 2 (V × U)) :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ WithLp.fstL 2 ℝ V U
  have hL (r : FourTensor V) : L r = r.compContinuousLinearMap fun _ ↦ WithLp.fstL 2 ℝ V U :=
    (rfl)
  -- The zero extension of a solution is a solution on `V × U`.
  have hmaps := h.mapsTo (R := fun t ↦ L (R t)) (L.continuous.comp_continuousOn hR)
    (fun t ht ↦ by
      have := L.hasFDerivAt.comp_hasDerivWithinAt t (hR' t ht)
      rwa [hL, ← reactionTensor_compContinuousLinearMap_fstL, ← hL] at this)
    ⟨hL _ ▸ ha.1.compContinuousLinearMap _,
      hL _ ▸ (isPICFourFrame_compContinuousLinearMap_fstL_iff ha.1 hn hU).2 ha.2⟩
  have halg := isReactionInvariant_algebraicCurvatureSubmodule.mapsTo hR hR'
    (mem_algebraicCurvatureSubmodule.2 ha.1)
  exact fun t ht ↦ ⟨mem_algebraicCurvatureSubmodule.1 (halg ht),
    isPIC2FourFrame_of_isPICFourFrame_compContinuousLinearMap_fstL hU (hL _ ▸ (hmaps ht).2)⟩

end ZeroExtension

end TauCeti.FourTensor
