/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector

/-!
# PIC2 as nonnegative complex sectional curvature

Let `r` be an algebraic curvature tensor on a real inner product space `V` of dimension at least
four. The real four-frame condition `TauCeti.FourTensor.IsPIC2FourFrame r` asks
`pic2Expression r f l m ≥ 0` for orthonormal four-frames `f` and `l, m ∈ [-1, 1]`. This file proves
that it is **nonnegative complex sectional curvature**: `r_ℂ(ζ, η, conj ζ, conj η) ≥ 0` for all
`ζ, η` in the complexification of `V`, that is `isotropicExpression r f ≥ 0` for every four-tuple
`f` of vectors, orthonormal or not. As a consequence, PIC2 is preserved by pullback along any
continuous linear map.

The substantial implication is from PIC2 to nonnegative complex sectional curvature. Under a change
of basis of the complex plane `P` spanned by `ζ` and `η`, `r_ℂ(ζ, η, conj ζ, conj η)` is multiplied
by `|a d - b c|²` (`TauCeti.FourTensor.IsAlgebraicCurvature.isotropicExpression_smul_add_smul`), so
it suffices to find a basis `x + i y`, `u + i v` of `P` with `x, y, u, v` pairwise orthogonal,
`‖y‖ ≤ ‖x‖` and `‖v‖ ≤ ‖u‖`; there the expression is a positive multiple of a PIC2 expression with
parameters `‖v‖ / ‖u‖` and `‖y‖ / ‖x‖`. The first vector maximizes
`(‖x‖² - ‖y‖²) / (‖x‖² + ‖y‖²)`, the real part of the complex bilinear square of `x + i y` over its
squared norm in the Hilbert complexification `WithLp 2 (TauCeti.Complexification V)`, on `P`. The
first variation at this maximum makes every vector of `P` that is Hermitian-orthogonal to it
orthogonal to it in real terms, and a phase
(`TauCeti.Complexification.exists_norm_eq_one_inner_smul_re_smul_im_eq_zero`) normalizes the second
vector.

## Main results

* `TauCeti.FourTensor.IsPIC2FourFrame.isotropicExpression_nonneg`: PIC2 implies nonnegative
  complex sectional curvature, in dimension at least four.
* `TauCeti.FourTensor.isPIC2FourFrame_iff_forall_isotropicExpression_nonneg`: the equivalence.
* `TauCeti.FourTensor.IsPIC2FourFrame.compContinuousLinearMap`: PIC2 is preserved by pullback
  along continuous linear maps.

## References

* S. Brendle and R. Schoen, *Manifolds with 1/4-pinched curvature are space forms*,
  J. Amer. Math. Soc. 22 (2009), 287–307, Section 3.
-/

public section

open Set WithLp
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace TauCeti.FourTensor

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

/-- **PIC2 on orthogonal frames.** If `r` satisfies PIC2 and `x, y, u, v` are pairwise orthogonal
with `‖y‖ ≤ ‖x‖` and `‖v‖ ≤ ‖u‖`, the isotropic expression of `(x, y, u, v)` is nonnegative: it is
a positive multiple of a PIC2 expression with parameters `‖v‖ / ‖u‖` and `‖y‖ / ‖x‖` in `[0, 1]`. -/
private theorem IsPIC2FourFrame.isotropicExpression_nonneg_of_inner_eq_zero {r : FourTensor V}
    (h : IsPIC2FourFrame r) (hn : 4 ≤ Module.finrank ℝ V) {x y u v : V} (hxy : ⟪x, y⟫_ℝ = 0)
    (huv : ⟪u, v⟫_ℝ = 0) (hxu : ⟪x, u⟫_ℝ = 0) (hxv : ⟪x, v⟫_ℝ = 0) (hyu : ⟪y, u⟫_ℝ = 0)
    (hyv : ⟪y, v⟫_ℝ = 0) (hyx : ‖y‖ ≤ ‖x‖) (hvu : ‖v‖ ≤ ‖u‖) :
    0 ≤ isotropicExpression r ![x, y, u, v] := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · obtain rfl : y = 0 := norm_le_zero_iff.1 (hyx.trans_eq norm_zero)
    simp [isotropicExpression_vec_zero_zero_left]
  rcases eq_or_ne u 0 with rfl | hu
  · obtain rfl : v = 0 := norm_le_zero_iff.1 (hvu.trans_eq norm_zero)
    simp [isotropicExpression_vec_zero_zero_right]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hcard (a b c : V) : ({a, b, c} : Finset V).card < Module.finrank ℝ V :=
    Finset.card_le_three.trans_lt (by omega)
  obtain ⟨e₁, he₁, hye₁, horth₁⟩ :=
    exists_norm_eq_one_eq_norm_smul_forall_inner_eq_zero_of_card_lt_finrank _ (hcard x u v)
      (y := y) (by simp [hxy, real_inner_comm y u ▸ hyu, real_inner_comm y v ▸ hyv])
  obtain ⟨e₃, he₃, hve₃, horth₃⟩ :=
    exists_norm_eq_one_eq_norm_smul_forall_inner_eq_zero_of_card_lt_finrank _ (hcard x u e₁)
      (y := v) (by simp [hxv, huv, real_inner_comm v e₁ ▸ horth₁ v (by simp)])
  set e₀ := ‖x‖⁻¹ • x
  set e₂ := ‖u‖⁻¹ • u
  have hxe : x = ‖x‖ • e₀ := (smul_inv_smul₀ hx' x).symm
  have hue : u = ‖u‖ • e₂ := (smul_inv_smul₀ hu' u).symm
  have hf : Orthonormal ℝ ![e₀, e₁, e₂, e₃] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e₀, e₂, norm_smul, hx', hu', he₁, he₃, inner_smul_right, hxu, horth₁ x (by simp),
        horth₁ u (by simp), horth₃ x (by simp), horth₃ u (by simp), horth₃ e₁ (by simp),
        real_inner_comm x, real_inner_comm u, real_inner_comm e₁, real_inner_comm e₃]
  have hl : ‖v‖ / ‖u‖ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg (norm_nonneg v) (norm_nonneg u)],
      div_le_one_of_le₀ hvu (norm_nonneg u)⟩
  have hm : ‖y‖ / ‖x‖ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_nonneg (norm_nonneg y) (norm_nonneg x)],
      div_le_one_of_le₀ hyx (norm_nonneg x)⟩
  simp only [RCLike.ofReal_real_eq_id, id] at hye₁ hve₃
  rw [hxe, hye₁, hue, hve₃, isotropicExpression_smul_vec e₀ e₁ e₂ e₃ hx' hu']
  exact mul_nonneg (sq_nonneg _) ((isPIC2FourFrame_def r).1 h _ hf _ hl _ hm)

/-- `‖ξ.re‖² - ‖ξ.im‖²`, the real part of the complex bilinear square `g(ξ, ξ)` of `ξ`. -/
private def bilinSq (ξ : Complexification V) : ℝ := ‖ξ.re‖ ^ 2 - ‖ξ.im‖ ^ 2

private theorem bilinSq_ofReal_smul (t : ℝ) (ξ : Complexification V) :
    bilinSq ((t : ℂ) • ξ) = t ^ 2 * bilinSq ξ := by
  simp [bilinSq, norm_smul, mul_pow]
  ring

/-- The ratio of `bilinSq` to the squared Hermitian norm is unchanged under nonzero real
scaling. -/
private theorem bilinSq_div_norm_sq_ofReal_smul {t : ℝ} (ht : t ≠ 0) (ξ : Complexification V) :
    bilinSq ((t : ℂ) • ξ) / ‖toLp 2 ((t : ℂ) • ξ)‖ ^ 2 = bilinSq ξ / ‖toLp 2 ξ‖ ^ 2 := by
  simp only [bilinSq_ofReal_smul, toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ht)

/-- The coefficient map `q ↦ q₁ z + q₂ w` of the complex plane spanned by `z` and `w`. -/
private def coeffMap (z w : Complexification V) : ℂ × ℂ →ₗ[ℂ] Complexification V :=
  (LinearMap.toSpanSingleton ℂ _ z).coprod (LinearMap.toSpanSingleton ℂ _ w)

private theorem coeffMap_apply (z w : Complexification V) (q : ℂ × ℂ) :
    coeffMap z w q = q.1 • z + q.2 • w := by
  simp [coeffMap]

/-- **First variation at a maximum.** If `ξ` maximizes the ratio of `bilinSq` to the squared
Hermitian norm `‖ξ‖² = ‖ξ.re‖² + ‖ξ.im‖²` on the real line through it in direction `η`, with
maximal value `M`, then the polarization of `M ‖·‖² - bilinSq` vanishes on `(ξ, η)`. -/
private theorem polar_eq_zero {M : ℝ} {ξ η : Complexification V}
    (h0 : bilinSq ξ = M * ‖toLp 2 ξ‖ ^ 2)
    (h : ∀ t : ℝ, bilinSq (ξ + (t : ℂ) • η) ≤ M * ‖toLp 2 (ξ + (t : ℂ) • η)‖ ^ 2) :
    (M - 1) * ⟪ξ.re, η.re⟫_ℝ + (M + 1) * ⟪ξ.im, η.im⟫_ℝ = 0 := by
  set B := (M - 1) * ⟪ξ.re, η.re⟫_ℝ + (M + 1) * ⟪ξ.im, η.im⟫_ℝ
  set C := (M - 1) * ‖η.re‖ ^ 2 + (M + 1) * ‖η.im‖ ^ 2
  simp only [bilinSq, complexification_norm_sq_eq] at h0 h
  -- Along `ξ + t η`, `M ‖·‖² - bilinSq` is `C t² + 2 B t`, which is nonnegative, so its
  -- discriminant `4 B²` is not positive.
  have hdisc := discrim_le_zero (a := C) (b := 2 * B) (c := 0) fun t ↦ by
    have := h t
    simp only [Complexification.add_re, Complexification.add_im, Complexification.smul_re,
      Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero,
      zero_add, norm_add_smul_sq_real_inner] at this
    linarith
  rw [discrim] at hdisc
  nlinarith [sq_nonneg B]

/-- **Existence of a maximizing direction.** On the complex plane spanned by linearly independent
`z, w`, the ratio of `bilinSq` to the squared Hermitian norm attains its maximum `M` at some
`p₁ z + p₂ w`. -/
private theorem exists_bilinSq_eq_mul_norm_sq (z w : Complexification V)
    (hind : ∀ q : ℂ × ℂ, coeffMap z w q = 0 → q = 0) :
    ∃ p : ℂ × ℂ, 0 < ‖toLp 2 (coeffMap z w p)‖ ^ 2 ∧ ∃ M : ℝ,
      bilinSq (coeffMap z w p) = M * ‖toLp 2 (coeffMap z w p)‖ ^ 2 ∧
      ∀ q : ℂ × ℂ, bilinSq (coeffMap z w q) ≤ M * ‖toLp 2 (coeffMap z w q)‖ ^ 2 := by
  set v := coeffMap z w
  have hv : Continuous v := v.continuous_of_finiteDimensional
  have hre : Continuous fun q ↦ (v q).re := by
    convert (Complexification.reCLM V).continuous.comp hv using 1
    funext q
    simp
  have him : Continuous fun q ↦ (v q).im := by
    convert (Complexification.imCLM V).continuous.comp hv using 1
    funext q
    simp
  have hpos (q : ℂ × ℂ) (hq : q ≠ 0) : 0 < ‖toLp 2 (v q)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 fun h ↦ hq (hind q (by simpa using h))) 2
  have hcont : ContinuousOn (fun q ↦ bilinSq (v q) / ‖toLp 2 (v q)‖ ^ 2) (Metric.sphere 0 1) := by
    refine ContinuousOn.div (by unfold bilinSq; fun_prop)
      (by simp only [complexification_norm_sq_eq]; fun_prop)
      fun q hq ↦ (hpos q (ne_zero_of_mem_sphere one_ne_zero ⟨q, hq⟩)).ne'
  obtain ⟨p, hpS, hp⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).exists_isMaxOn
    ⟨(1, 0), by simp⟩ hcont
  have hp0 : p ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨p, hpS⟩
  refine ⟨p, hpos p hp0, bilinSq (v p) / ‖toLp 2 (v p)‖ ^ 2,
    (div_mul_cancel₀ _ (hpos p hp0).ne').symm, fun q ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp [bilinSq]
  -- Rescale `q` onto the unit sphere; the ratio is unchanged.
  set c : ℝ := ‖q‖⁻¹
  have hcq : (c : ℂ) • q ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
    simp [norm_smul, c, hq]
  have hmax := isMaxOn_iff.1 hp _ hcq
  rw [map_smul, bilinSq_div_norm_sq_ofReal_smul (by positivity)] at hmax
  exact (div_le_iff₀ (hpos q hq)).1 hmax

/-- At a maximum `ξ` of the ratio of `bilinSq` to the squared Hermitian norm on a complex subspace,
with value `M`, the vector `ξ` is already phase-normalized: `ξ.re ⊥ ξ.im` and
`‖ξ.im‖ ≤ ‖ξ.re‖`. -/
private theorem inner_re_im_eq_zero_of_isMax {M : ℝ} {ξ : Complexification V}
    (hpos : 0 < ‖toLp 2 ξ‖ ^ 2) (h0 : bilinSq ξ = M * ‖toLp 2 ξ‖ ^ 2)
    (hI : bilinSq (Complex.I • ξ) ≤ M * ‖toLp 2 (Complex.I • ξ)‖ ^ 2)
    (hpolar : (M - 1) * ⟪ξ.re, (Complex.I • ξ).re⟫_ℝ + (M + 1) * ⟪ξ.im, (Complex.I • ξ).im⟫_ℝ = 0) :
    ⟪ξ.re, ξ.im⟫_ℝ = 0 ∧ ‖ξ.im‖ ≤ ‖ξ.re‖ := by
  simp only [bilinSq, complexification_norm_sq_eq, Complexification.smul_re,
    Complexification.smul_im, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub, add_zero,
    norm_neg, inner_neg_right, real_inner_comm ξ.re ξ.im] at hpos h0 hI hpolar
  refine ⟨by linear_combination hpolar / 2, ?_⟩
  -- Adding the inequality at `I ξ` to the equality at `ξ` gives `0 ≤ 2 M ‖ξ‖²`, so `0 ≤ M`.
  have hM : 0 ≤ M := by
    by_contra hM
    have := mul_neg_of_neg_of_pos (not_le.1 hM) hpos
    linarith
  nlinarith [norm_nonneg ξ.re, norm_nonneg ξ.im, mul_nonneg hM hpos.le]

/-- If `η` is Hermitian-orthogonal to `ξ` and the polarization of `M ‖·‖² - bilinSq` vanishes on
`(ξ, η)` and `(ξ, I η)`, then the real and imaginary parts of `ξ` are orthogonal to those of `η`. -/
private theorem inner_eq_zero_of_polar {M : ℝ} {ξ η : Complexification V}
    (horth : ⟪toLp 2 ξ, toLp 2 η⟫_ℂ = 0)
    (hp : (M - 1) * ⟪ξ.re, η.re⟫_ℝ + (M + 1) * ⟪ξ.im, η.im⟫_ℝ = 0)
    (hpI : (M - 1) * ⟪ξ.re, (Complex.I • η).re⟫_ℝ +
      (M + 1) * ⟪ξ.im, (Complex.I • η).im⟫_ℝ = 0) :
    ⟪ξ.re, η.re⟫_ℝ = 0 ∧ ⟪ξ.re, η.im⟫_ℝ = 0 ∧ ⟪ξ.im, η.re⟫_ℝ = 0 ∧ ⟪ξ.im, η.im⟫_ℝ = 0 := by
  have h₁ := congrArg Complex.re horth
  have h₂ := congrArg Complex.im horth
  simp only [complexification_re_inner, complexification_im_inner, Complex.zero_re,
    Complex.zero_im] at h₁ h₂
  simp only [Complexification.smul_re, Complexification.smul_im, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, zero_sub, add_zero, inner_neg_right] at hpI
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (hp - (M + 1) * h₁) / (-2)
  · linear_combination (hpI + (M + 1) * h₂) / 2
  · linear_combination (hpI + (M - 1) * h₂) / 2
  · linear_combination (hp - (M - 1) * h₁) / 2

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
`(ζ.re, ζ.im, η.re, η.im)` is therefore nonnegative. The vector `ζ` maximizes the ratio of
`bilinSq` to the squared Hermitian norm on the plane, `η` is Hermitian-orthogonal to it, and the
phase of `η` is then normalized. -/
private theorem exists_det_ne_zero_isotropicExpression_nonneg {r : FourTensor V}
    (h : IsPIC2FourFrame r) (hn : 4 ≤ Module.finrank ℝ V) (z w : Complexification V)
    (hind : ∀ q : ℂ × ℂ, coeffMap z w q = 0 → q = 0) :
    ∃ p q : ℂ × ℂ, p.1 * q.2 - p.2 * q.1 ≠ 0 ∧
      0 ≤ isotropicExpression r ![(coeffMap z w p).re, (coeffMap z w p).im,
        (coeffMap z w q).re, (coeffMap z w q).im] := by
  obtain ⟨p, hpos, M, heq, hle⟩ := exists_bilinSq_eq_mul_norm_sq z w hind
  set v := coeffMap z w
  have hpolar (q : ℂ × ℂ) :
      (M - 1) * ⟪(v p).re, (v q).re⟫_ℝ + (M + 1) * ⟪(v p).im, (v q).im⟫_ℝ = 0 :=
    polar_eq_zero heq fun t ↦ by simpa only [map_add, map_smul] using hle (p + (t : ℂ) • q)
  -- `ζ = v p` is phase-normalized.
  obtain ⟨hxy, hyx⟩ := inner_re_im_eq_zero_of_isMax hpos heq
    (by simpa only [map_smul] using hle (Complex.I • p))
    (by simpa only [map_smul] using hpolar (Complex.I • p))
  -- `η₁ = v q₁` is Hermitian-orthogonal to `ζ`, hence orthogonal to it in real terms.
  set q₀ : ℂ × ℂ := (-conj p.2, conj p.1)
  set c : ℂ := ⟪toLp 2 (v p), toLp 2 (v q₀)⟫_ℂ / (‖toLp 2 (v p)‖ : ℂ) ^ 2
  set q₁ : ℂ × ℂ := q₀ - c • p
  have horth : ⟪toLp 2 (v p), toLp 2 (v q₁)⟫_ℂ = 0 := by
    rw [map_sub, map_smul, toLp_sub, toLp_smul, inner_eq_zero_symm]
    exact inner_sub_div_norm_sq_smul_self_eq_zero _ _
  obtain ⟨hxu, hxv, hyu, hyv⟩ := inner_eq_zero_of_polar horth (hpolar q₁)
    (by simpa only [map_smul] using hpolar (Complex.I • q₁))
  -- Normalizing the phase of `η₁` gives the second vector.
  obtain ⟨ω, hω, huv, hvu⟩ := Complexification.exists_norm_eq_one_inner_smul_re_smul_im_eq_zero
    (v q₁)
  have hp : p ≠ 0 := by rintro rfl; simp at hpos
  refine ⟨p, ω • q₁, det_smul_sub_smul_ne_zero hp c (norm_ne_zero_iff.1 (hω ▸ one_ne_zero)), ?_⟩
  rw [map_smul]
  refine h.isotropicExpression_nonneg_of_inner_eq_zero hn hxy huv ?_ ?_ ?_ ?_ hyx hvu <;>
    simp [inner_sub_right, inner_add_right, inner_smul_right, hxu, hxv, hyu, hyv]

/-- A nontrivial linear relation `q₁ z + q₂ w = 0` makes the isotropic expression of
`(z.re, z.im, w.re, w.im)` vanish. -/
private theorem IsAlgebraicCurvature.isotropicExpression_eq_zero_of_coeffMap_eq_zero
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) {z w : Complexification V} {q : ℂ × ℂ}
    (hq : coeffMap z w q = 0) (hq0 : q ≠ 0) :
    isotropicExpression r ![z.re, z.im, w.re, w.im] = 0 := by
  rw [coeffMap_apply] at hq
  -- Change basis from `(z, w)` to `(q₁ z + q₂ w, w)` or `(z, q₁ z + q₂ w)`, with determinant
  -- `q₁` or `q₂`; the new tuple has two zero entries.
  rcases ne_or_eq q.1 0 with h1 | h1
  · have := hr.isotropicExpression_smul_add_smul q.1 q.2 0 1 z w
    simp only [hq, Complexification.zero_re, Complexification.zero_im, zero_smul, one_smul,
      zero_add, mul_one, mul_zero, sub_zero, isotropicExpression_vec_zero_zero_left] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Complex.normSq_pos.2 h1).ne'
  · have h2 : q.2 ≠ 0 := fun h2 ↦ hq0 (Prod.ext h1 h2)
    have := hr.isotropicExpression_smul_add_smul 1 0 q.1 q.2 z w
    simp only [hq, Complexification.zero_re, Complexification.zero_im, zero_smul, one_smul,
      add_zero, one_mul, zero_mul, sub_zero, isotropicExpression_vec_zero_zero_right] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Complex.normSq_pos.2 h2).ne'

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
  by_cases hind : ∀ q : ℂ × ℂ, coeffMap z w q = 0 → q = 0
  · obtain ⟨p, q, hdet, hnn⟩ := exists_det_ne_zero_isotropicExpression_nonneg h hn z w hind
    rw [coeffMap_apply, coeffMap_apply, hr.isotropicExpression_smul_add_smul] at hnn
    exact (mul_nonneg_iff_of_pos_left (Complex.normSq_pos.2 hdet)).1 hnn
  -- A linear relation between `z` and `w` makes the expression vanish.
  simp only [not_forall, exists_prop] at hind
  obtain ⟨q, hq, hq0⟩ := hind
  exact (hr.isotropicExpression_eq_zero_of_coeffMap_eq_zero hq hq0).ge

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

/-- For an algebraic curvature tensor `r` in dimension at least four, PIC2 is preserved by pullback
along any continuous linear map. -/
theorem IsPIC2FourFrame.compContinuousLinearMap {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {r : FourTensor V} (hr : IsAlgebraicCurvature r)
    (h : IsPIC2FourFrame r) (hn : 4 ≤ Module.finrank ℝ V) (L : W →L[ℝ] V) :
    IsPIC2FourFrame (r.compContinuousLinearMap fun _ ↦ L) :=
  isPIC2FourFrame_of_forall_isotropicExpression_nonneg fun f ↦ by
    rw [isotropicExpression_def, pic2Expression_compContinuousLinearMap, ← isotropicExpression_def]
    exact h.isotropicExpression_nonneg hr hn _

end TauCeti.FourTensor
