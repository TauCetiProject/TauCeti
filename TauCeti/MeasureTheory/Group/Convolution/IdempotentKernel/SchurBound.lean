/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Integral

/-!
# Schur's orthogonality relation and Schur's bound for an idempotent kernel

Let `G` be a group with a measure `μ` invariant under left translations and under inversion (for
example, a Haar measure of a unimodular locally compact group), and `e` an idempotent kernel on `G`
(`TauCeti.IsIdempotentKernel`). Write `(F ⋆ x) y = ∫ a, x a⁻¹ • F (y * a) ∂μ` for the convolution
of a function `F` with an integrable function `x`. This file is about the integrable functions
`x : G → ℂ` with `e ⋆ x = x`, the functions in the minimal right ideal `e ⋆ L¹(G, μ)` of the
convolution algebra.

* Such an `x` is continuous and bounded by `‖e 1‖ * ∫ ‖x‖`
  (`TauCeti.IsIdempotentKernel.continuous_of_convolution_eq`,
  `TauCeti.IsIdempotentKernel.norm_le_of_convolution_eq`).
* **Schur's orthogonality relation**: the left translates of `x` have the inner products of the
  matrix coefficient `e / e 1`,
  `∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ = e (a⁻¹ * b) / e 1 * ∫ ‖x‖²`.
* **Schur's bound**: let `w : G → E` be vectors of an inner product space with
  `⟪w a, w b⟫ = e (a⁻¹ * b) / e 1 * q`, as the translates `π(a) v₀` of a vector of a unitary
  representation `π` reproduced by `e`. Then the vectors `v g = (w ⋆ x) g` satisfy
  `‖∫ g, z g • v g ∂μ‖ₑ² ≤ ‖v 1‖² / ‖e 1‖ * ∫⁻ g, ‖z g‖ₑ²` for every `z : G → ℂ`. The
  factor `∫⁻ g, ‖z g‖ₑ²` is a lower Lebesgue integral, infinite when `z` is not square
  integrable, and the whole right side is `0` when its coefficient `‖v 1‖² / ‖e 1‖` vanishes;
  the left side is a Bochner integral, which Lean sets to zero when `g ↦ z g • v g` is not
  integrable or `E` is not complete. When `E` is a Hilbert space and `z • v` is integrable, it
  bounds the genuine Bochner integral `∫ g, z g • v g ∂μ`.

For the coefficient `e = deg_π · conj ⟨π(·) v, v⟩` of a unit vector of an integrable discrete
series representation `π`, `‖e 1‖` is the formal degree `deg_π`, and the orthogonality relation
is the classical one (Harish-Chandra; Godement). Schur's bound says that integrating the translates
`v g` against `z` loses at most the factor `‖z‖₂² / deg_π`: the map `u ↦ ⟪u, v (·)⟫` is
`(‖v 1‖² / deg_π)^(1/2)` times an isometry from the span of the `w a` into `L²(G)`. It is
the input of `L²` bounds for Bessel functions and Poincaré series fixed by a discrete series
coefficient.

## Main results

* `TauCeti.IsIdempotentKernel.integral_mul_conj_left_translate_eq`: Schur's orthogonality
  relation.
* `TauCeti.IsIdempotentKernel.continuous_of_inner_eq`,
  `TauCeti.IsIdempotentKernel.inner_integral_smul_eq`,
  `TauCeti.IsIdempotentKernel.norm_integral_smul_sq`: the vectors `w` are continuous, the
  coefficients of `w ⋆ x` against them are translates of `x`, and the squared norm of `(w ⋆ x) g`.
* `TauCeti.IsIdempotentKernel.eNorm_integral_smul_sq_le`: Schur's bound.

## References

* R. Godement, *Sur les relations d'orthogonalité de V. Bargmann*, C. R. Acad. Sci. Paris 225
  (1947), 521–523 and 657–659 (the orthogonality relations for square integrable representations
  of unimodular groups).
* J. Dixmier, *C*-Algebras*, North-Holland (1977), Chapter 14 (square integrable
  representations).
* The statements follow `New.IsIdempotentKernel.integral_mul_conj_translate` and
  `New.IsIdempotentKernel.enorm_integral_convolve_sq_le` in
  `src/Lib/DiscreteSeries/Bessel/SchurBound.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); there the
  kernel is assumed bounded, which is derived here (`TauCeti.IsIdempotentKernel.norm_apply_le`),
  the weight `z` is assumed integrable, and the orthogonality relation is deduced from a statement
  on quotients `S \ G`. The proof of Schur's bound follows the strategy of
  `New.IsIdempotentKernel.enorm_integral_convolve_sq_le` there: the Cauchy–Schwarz inequality and
  the orthogonality relation bound `⟪u, V⟫` for the integral `V = ∫ g, z g • v g ∂μ` and `u` in
  the span of the vectors `w a`, and the bound passes to the closure of that span, which
  contains `V`. The proof of the orthogonality
  relation here is different: it shows that the autocorrelation `t ↦ ∫ g, x g * conj (x (t * g))`
  is reproduced by `e` from both sides, and applies the minimality of `e`
  (`TauCeti.IsIdempotentKernel.eq_div_mul_of_integral_mul_eq`).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction ComplexConjugate InnerProductSpace ENNReal

namespace TauCeti

namespace IsIdempotentKernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {e x : G → ℂ}

/-! ### Schur's orthogonality relation -/

section Orthogonality

variable [SecondCountableTopology G] [SFinite μ]

/-- The autocorrelation `t ↦ ∫ g, x g * conj (x (t * g))` of a function reproduced by `e` is
reproduced by `e` from the left. -/
private theorem autocorrelation_eq_integral_left (he : IsIdempotentKernel e μ)
    (hx : Integrable x μ) (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y) (t : G) :
    ∫ g, x g * conj (x (t * g)) ∂μ = ∫ s, e s * ∫ g, x g * conj (x (s * t * g)) ∂μ ∂μ := by
  have hxc := he.continuous_of_convolution_eq hx hex
  -- `x y = ∫ s, e s * x (s⁻¹ * y)`, after the substitution `a ↦ y⁻¹ * s`.
  have hrep (y : G) : x y = ∫ s, e s * x (s⁻¹ * y) ∂μ := by
    rw [← hex y, ← integral_mul_left_eq_self _ y⁻¹]
    simp [mul_comm]
  have hint : Integrable (fun p : G × G => x p.1 * e p.2⁻¹ * conj (x (p.2⁻¹ * (t * p.1))))
      (μ.prod μ) :=
    (hx.mul_prod he.integrable.comp_inv).mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun p => by
        simpa only [Complex.norm_conj] using he.norm_le_of_convolution_eq hx hex _)
  calc ∫ g, x g * conj (x (t * g)) ∂μ
      = ∫ g, ∫ s, x g * e s⁻¹ * conj (x (s⁻¹ * (t * g))) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        simp only
        rw [hrep (t * g), ← integral_conj, ← integral_const_mul]
        simp [he.apply_inv, mul_assoc]
    _ = ∫ s, ∫ g, x g * e s⁻¹ * conj (x (s⁻¹ * (t * g))) ∂μ ∂μ :=
        integral_integral_swap hint
    _ = ∫ s, e s⁻¹ * ∫ g, x g * conj (x (s⁻¹ * t * g)) ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [← integral_const_mul, mul_assoc]
        exact integral_congr_ae (Eventually.of_forall fun g => by ring)
    _ = ∫ s, e s * ∫ g, x g * conj (x (s * t * g)) ∂μ ∂μ := by
        rw [← integral_inv_eq_self _ μ]
        simp

/-- **Schur's orthogonality relation.** If `e` is an idempotent kernel for a measure invariant
under left translations and inversion, and `x` is integrable with `e ⋆ x = x`, the left
translates of `x` have the inner products of the matrix coefficient `e / e 1`:
`∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ = e (a⁻¹ * b) / e 1 * ∫ ‖x‖²`. -/
theorem integral_mul_conj_left_translate_eq (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y) (a b : G) :
    ∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ =
      e (a⁻¹ * b) / e 1 * ((∫ g, ‖x g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  -- The autocorrelation `K = ρ(x) (conj ∘ x)` is bounded, continuous and reproduced by `e` from
  -- both sides, so it is the multiple `K t = e t⁻¹ / e 1 * K 1` (`eq_div_mul_of_integral_mul_eq`).
  set K : G → ℂ := fun t => ∫ g, x g * conj (x (t * g)) ∂μ with hK
  set F : G →ᵇ ℂ := .ofNormedAddCommGroup (fun y => conj (x y))
    (Complex.continuous_conj.comp (he.continuous_of_convolution_eq hx hex)) _
    fun y => by simpa only [Complex.norm_conj] using he.norm_le_of_convolution_eq hx hex y
  have hKρ : ⇑(rightRegularIntegral x μ F) = K :=
    funext fun t => rightRegularIntegral_apply hx F t
  have hL (t : G) : K t = ∫ s, e s * K (s * t) ∂μ :=
    autocorrelation_eq_integral_left he hx hex t
  have hinv (t : G) : K t⁻¹ = conj (K t) := integral_mul_conj_inv_mul x t
  have hR (t : G) : K t = ∫ s, e s * K (t * s) ∂μ := by
    calc K t = conj (∫ s, e s * K (s * t⁻¹) ∂μ) := by rw [← hL, hinv, Complex.conj_conj]
      _ = ∫ s, e s⁻¹ * K (t * s⁻¹) ∂μ := by
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [map_mul, ← he.apply_inv, ← hinv, mul_inv_rev, inv_inv]
      _ = ∫ s, e s * K (t * s) ∂μ := by
        rw [← integral_inv_eq_self _ μ]
        simp
  have hK1 : K 1 = ((∫ g, ‖x g‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [hK, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ∫ g, x (a⁻¹ * g) * conj (x (b⁻¹ * g)) ∂μ = K (b⁻¹ * a) := by
        rw [← integral_mul_left_eq_self _ a]
        simp [hK, mul_assoc]
    _ = _ := by
        rw [eq_div_mul_of_integral_mul_eq he (hKρ ▸ (rightRegularIntegral x μ F).continuous)
          (fun t => hKρ ▸ (rightRegularIntegral x μ F).norm_coe_le_norm t) hL hR, hK1,
          mul_inv_rev, inv_inv]

end Orthogonality

/-! ### Schur's bound -/

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {w : G → E} {q : ℝ}

omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
/-- Vectors with `⟪w a, w b⟫ = e (a⁻¹ * b) / e 1 * q` all have squared norm `q`. -/
theorem norm_sq_of_inner_eq (he : IsIdempotentKernel e μ)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) (a : G) : ‖w a‖ ^ 2 = q := by
  have h := hw a a
  rw [inv_mul_cancel, div_self he.apply_one_ne_zero, one_mul, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by simpa using h)

omit [BorelSpace G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
/-- Vectors with `⟪w a, w b⟫ = e (a⁻¹ * b) / e 1 * q` depend continuously on `a`, since
`‖w b - w a‖² = 2 q - 2 Re (e (b⁻¹ * a) / e 1 * q)`. -/
theorem continuous_of_inner_eq (he : IsIdempotentKernel e μ)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) : Continuous w := by
  refine continuous_iff_continuousAt.2 fun a => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hnorm (b : G) : ‖w b - w a‖ = √(2 * q - 2 * (e (b⁻¹ * a) / e 1 * q).re) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ), hw, he.norm_sq_of_inner_eq hw,
      he.norm_sq_of_inner_eq hw, RCLike.re_to_complex]
    ring_nf
  have hc : Continuous fun b : G => √(2 * q - 2 * (e (b⁻¹ * a) / e 1 * q).re) := by
    have := he.continuous
    fun_prop
  have h0 : √(2 * q - 2 * (e (a⁻¹ * a) / e 1 * q).re) = 0 := by
    rw [inv_mul_cancel, div_self he.apply_one_ne_zero, one_mul, Complex.ofReal_re]
    simp
  simpa only [hnorm, h0] using hc.tendsto a

variable [SecondCountableTopology G]

omit [μ.IsMulLeftInvariant] in
/-- For vectors `w` with `⟪w a, w b⟫ = e (a⁻¹ * b) / e 1 * q` and integrable `x`, the function
`a ↦ x a⁻¹ • w (g * a)` whose integral is `(w ⋆ x) g` is integrable. -/
private theorem integrable_smul (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) (g : G) :
    Integrable (fun a => x a⁻¹ • w (g * a)) μ := by
  have hwc := he.continuous_of_inner_eq hw
  refine hx.comp_inv.smul_bdd √q (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun a => ?_)
  rw [← he.norm_sq_of_inner_eq hw (g * a), Real.sqrt_sq (norm_nonneg _)]

variable [CompleteSpace E]

omit [μ.IsMulLeftInvariant] in
/-- The coefficients of `(w ⋆ x) g = ∫ a, x a⁻¹ • w (g * a)` against the vectors `w b` are
translates of `x`: `⟪w b, (w ⋆ x) g⟫ = q / e 1 * x (b⁻¹ * g)`, when `e ⋆ x = x`. -/
theorem inner_integral_smul_eq (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) (b g : G) :
    ⟪w b, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ = q / e 1 * x (b⁻¹ * g) := by
  rw [← integral_inner (integrable_smul he hx hw g), ← hex, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [inner_smul_right, hw, mul_assoc]
  ring

omit [μ.IsMulLeftInvariant] in
/-- The squared norm of `(w ⋆ x) g = ∫ a, x a⁻¹ • w (g * a)` is `q / ‖e 1‖ * ∫ ‖x‖²`, for every
`g`, when `e ⋆ x = x`. -/
theorem norm_integral_smul_sq (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) (g : G) :
    ‖∫ a, x a⁻¹ • w (g * a) ∂μ‖ ^ 2 = q / ‖e 1‖ * ∫ g, ‖x g‖ ^ 2 ∂μ := by
  -- The translated vectors `w (g * ·)` satisfy the same inner product relation, so it suffices
  -- to treat `g = 1`.
  have hwg (a b : G) : ⟪w (g * a), w (g * b)⟫_ℂ = e (a⁻¹ * b) / e 1 * q := by
    rw [hw, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hint := integrable_smul he hx hwg 1
  simp only [one_mul] at hint
  have hself : ((‖∫ a, x a⁻¹ • w (g * a) ∂μ‖ ^ 2 : ℝ) : ℂ) =
      ⟪∫ a, x a⁻¹ • w (g * a) ∂μ, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  refine Complex.ofReal_injective ?_
  rw [hself, ← integral_inner hint, Complex.ofReal_mul,
    ← integral_complex_ofReal, ← integral_inv_eq_self (fun g => ((‖x g‖ ^ 2 : ℝ) : ℂ)) μ,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  have h := he.inner_integral_smul_eq hx hex hwg a 1
  simp only [one_mul, mul_one] at h
  rw [← he.ofReal_norm_apply_one] at h
  rw [inner_smul_right, ← inner_conj_symm, h]
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_pow]
  rw [← Complex.mul_conj', mul_comm (x a⁻¹)]
  ring

omit [μ.IsMulLeftInvariant] [SecondCountableTopology G] [CompleteSpace E] in
/-- The vectors `(w ⋆ x) g` are bounded by `√q * ∫ ‖x‖`. -/
private theorem norm_integral_smul_le (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) (g : G) :
    ‖∫ a, x a⁻¹ • w (g * a) ∂μ‖ ≤ (∫ a, ‖x a‖ ∂μ) * √q := by
  rw [← integral_inv_eq_self (fun a => ‖x a‖) μ, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hx.comp_inv.norm.mul_const _)
    (Eventually.of_forall fun a => ?_)
  rw [norm_smul, ← he.norm_sq_of_inner_eq hw (g * a), Real.sqrt_sq (norm_nonneg _)]

omit [μ.IsMulLeftInvariant] [SecondCountableTopology G] [CompleteSpace E] in
/-- The coefficients `⟪u, (w ⋆ x) g⟫` are bounded by `‖u‖ * (√q * ∫ ‖x‖)`. -/
private theorem norm_inner_integral_smul_le (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) (u : E) (g : G) :
    ‖⟪u, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ‖ ≤ ‖u‖ * ((∫ a, ‖x a‖ ∂μ) * √q) :=
  (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_integral_smul_le he hx hw g) (norm_nonneg _))

/-- For `u` in the span of the vectors `w a`, the coefficient `g ↦ ⟪u, (w ⋆ x) g⟫` is a finite
combination of left translates of `x`, hence integrable. -/
private theorem integrable_inner_integral_smul (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) {u : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    Integrable (fun g => ⟪u, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ) μ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b, rfl⟩ := hu
    simpa only [he.inner_integral_smul_eq hx hex hw] using (hx.comp_mul_left b⁻¹).const_mul _
  | zero => simp
  | add u u' _ _ h h' =>
    exact (h.add h').congr (Eventually.of_forall fun g => by simp [inner_add_left])
  | smul c u _ h => simpa only [inner_smul_left] using h.const_mul _

variable [SFinite μ]

/-- Schur's orthogonality relation for the coefficients of `w ⋆ x`: for `u`, `u'` in the span of
the vectors `w a`, `∫ g, ⟪u, (w ⋆ x) g⟫ * ⟪(w ⋆ x) g, u'⟫ = q / e 1 * ∫ ‖x‖² / e 1 * ⟪u, u'⟫`. -/
private theorem integral_inner_mul_inner_eq (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) {u u' : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) (hu' : u' ∈ Submodule.span ℂ (Set.range w)) :
    ∫ g, ⟪u, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ * ⟪∫ a, x a⁻¹ • w (g * a) ∂μ, u'⟫_ℂ ∂μ =
      q / e 1 * ((∫ g, ‖x g‖ ^ 2 ∂μ : ℝ) : ℂ) / e 1 * ⟪u, u'⟫_ℂ := by
  have hint {u : E} (hu : u ∈ Submodule.span ℂ (Set.range w)) (u' : E)
      (hu' : u' ∈ Submodule.span ℂ (Set.range w)) :
      Integrable (fun g => ⟪u, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ *
        ⟪∫ a, x a⁻¹ • w (g * a) ∂μ, u'⟫_ℂ) μ := by
    refine (integrable_inner_integral_smul he hx hex hw hu).mul_bdd
      (c := ‖u'‖ * ((∫ a, ‖x a‖ ∂μ) * √q)) ?_ (Eventually.of_forall fun g => ?_)
    · have h_eq : (fun g => ⟪∫ a, x a⁻¹ • w (g * a) ∂μ, u'⟫_ℂ) =
          fun g => conj ⟪u', ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ :=
        funext fun g => (inner_conj_symm _ _).symm
      rw [h_eq]
      exact Complex.continuous_conj.comp_aestronglyMeasurable
        (integrable_inner_integral_smul he hx hex hw hu').aestronglyMeasurable
    · rw [norm_inner_symm]
      exact norm_inner_integral_smul_le he hx hw u' g
  have hconj : conj (e 1) = e 1 := by rw [← he.ofReal_norm_apply_one, Complex.conj_ofReal]
  induction hu, hu' using Submodule.span_induction₂ with
  | mem_mem u u' hu hu' =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hu'
    have hpt (g : G) : ⟪w a, ∫ c, x c⁻¹ • w (g * c) ∂μ⟫_ℂ * ⟪∫ c, x c⁻¹ • w (g * c) ∂μ, w b⟫_ℂ =
        q / e 1 * (q / e 1) * (x (a⁻¹ * g) * conj (x (b⁻¹ * g))) := by
      rw [← inner_conj_symm _ (w b), he.inner_integral_smul_eq hx hex hw,
        he.inner_integral_smul_eq hx hex hw]
      simp only [map_mul, map_div₀, Complex.conj_ofReal, hconj]
      ring
    simp only [hpt, integral_const_mul, he.integral_mul_conj_left_translate_eq hx hex, hw]
    ring
  | zero_left u' _ => simp
  | zero_right u _ => simp
  | add_left u₁ u₂ u' h₁ h₂ h' ih₁ ih₂ =>
    simp only [inner_add_left, add_mul, integral_add (hint h₁ u' h') (hint h₂ u' h'), ih₁, ih₂,
      mul_add]
  | add_right u u₁ u₂ h h₁ h₂ ih₁ ih₂ =>
    simp only [inner_add_right, mul_add, integral_add (hint h u₁ h₁) (hint h u₂ h₂), ih₁, ih₂]
  | smul_left c u u' _ _ ih =>
    simp only [inner_smul_left, mul_assoc, integral_const_mul, ih]
    ring
  | smul_right c u u' _ _ ih =>
    simp only [inner_smul_right, mul_left_comm _ c, integral_const_mul, ih]

/-- For `u` in the span of the vectors `w a`, the coefficient `g ↦ ⟪u, (w ⋆ x) g⟫` has squared
`L²` norm `‖(w ⋆ x) 1‖² / ‖e 1‖ * ‖u‖²`. -/
private theorem lintegral_eNorm_inner_integral_smul_sq (he : IsIdempotentKernel e μ)
    (hx : Integrable x μ) (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) {u : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    ∫⁻ g, ‖⟪u, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (‖∫ a, x a⁻¹ • w a ∂μ‖ ^ 2 / ‖e 1‖) * ‖u‖ₑ ^ 2 := by
  set f : G → ℂ := fun g => ⟪u, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ
  have hf_int : Integrable f μ := integrable_inner_integral_smul he hx hex hw hu
  have hf_sq : Integrable (fun g => ‖f g‖ ^ 2) μ := by
    simpa only [sq] using hf_int.norm.mul_bdd hf_int.aestronglyMeasurable.norm
      (Eventually.of_forall fun g => by
        simpa only [norm_norm] using norm_inner_integral_smul_le he hx hw u g)
  have horth : ∫ g, ‖f g‖ ^ 2 ∂μ = ‖∫ a, x a⁻¹ • w a ∂μ‖ ^ 2 / ‖e 1‖ * ‖u‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    have h := integral_inner_mul_inner_eq he hx hex hw hu hu
    have hu2 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    rw [← he.ofReal_norm_apply_one, hu2] at h
    have h1 := he.norm_integral_smul_sq hx hex hw 1
    simp only [one_mul] at h1
    rw [h1, ← integral_complex_ofReal]
    convert h using 1
    · refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      dsimp only
      rw [← inner_conj_symm _ u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · push_cast
      ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg u),
    ← ENNReal.ofReal_mul (by positivity), ← horth,
    ofReal_integral_eq_lintegral_ofReal hf_sq (Eventually.of_forall fun g => by positivity)]
  refine lintegral_congr fun g => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Schur's bound against the vectors `u` of the span of the `w a`: for the integral
`V = ∫ g, z g • (w ⋆ x) g` of an integrable `z • (w ⋆ x)`,
`‖⟪u, V⟫‖ₑ² ≤ ‖(w ⋆ x) 1‖² / ‖e 1‖ * ∫⁻ g, ‖z g‖ₑ² * ‖u‖ₑ²`, by the
Cauchy–Schwarz inequality and the orthogonality relation for the coefficients of `w ⋆ x`. -/
private theorem eNorm_inner_integral_smul_sq_le (he : IsIdempotentKernel e μ)
    (hx : Integrable x μ) (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) {z : G → ℂ}
    (hzv : Integrable (fun g => z g • ∫ a, x a⁻¹ • w (g * a) ∂μ) μ) {u : E}
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    ‖⟪u, ∫ g, z g • ∫ a, x a⁻¹ • w (g * a) ∂μ ∂μ⟫_ℂ‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖∫ a, x a⁻¹ • w a ∂μ‖ ^ 2 / ‖e 1‖) * (∫⁻ g, ‖z g‖ₑ ^ 2 ∂μ) * ‖u‖ₑ ^ 2 := by
  set f : G → ℂ := fun g => ⟪u, ∫ a, x a⁻¹ • w (g * a) ∂μ⟫_ℂ with hf
  have hf_int : Integrable f μ := integrable_inner_integral_smul he hx hex hw hu
  have hlin : ∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (‖∫ a, x a⁻¹ • w a ∂μ‖ ^ 2 / ‖e 1‖) * ‖u‖ₑ ^ 2 :=
    lintegral_eNorm_inner_integral_smul_sq he hx hex hw hu
  -- `z` need not be measurable, but `z * f = ⟪u, z • (w ⋆ x)⟫` is, and so is the weight
  -- `φ = ‖z * f‖ₑ / ‖f‖ₑ ≤ ‖z‖ₑ`, which satisfies `φ * ‖f‖ₑ = ‖z * f‖ₑ`.
  have hzf : Integrable (fun g => z g * f g) μ := by
    simpa only [hf, inner_smul_right] using hzv.const_inner (𝕜 := ℂ) u
  set φ : G → ℝ≥0∞ := fun g => ‖z g * f g‖ₑ / ‖f g‖ₑ
  have hφ : AEMeasurable φ μ :=
    hzf.aestronglyMeasurable.eNorm.div hf_int.aestronglyMeasurable.eNorm
  have hφf (g : G) : φ g * ‖f g‖ₑ = ‖z g * f g‖ₑ := by
    rcases eq_or_ne ‖f g‖ₑ 0 with h0 | h0
    · simp [φ, eNorm_eq_zero.1 h0]
    · exact ENNReal.div_mul_cancel h0 eNorm_ne_top
  have hφz (g : G) : φ g ≤ ‖z g‖ₑ := by
    simp only [φ, eNorm_mul]
    rw [mul_comm, mul_div_assoc]
    exact ENNReal.mul_div_le
  -- The Cauchy–Schwarz inequality for `∫ g, φ g * ‖f g‖ₑ`.
  have hCS : (∫⁻ g, φ g * ‖f g‖ₑ ∂μ) ^ 2 ≤ (∫⁻ g, φ g ^ 2 ∂μ) * ∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hφ hf_int.aestronglyMeasurable.eNorm
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h
    calc (∫⁻ g, φ g * ‖f g‖ₑ ∂μ) ^ 2
        ≤ ((∫⁻ g, φ g ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr
      _ = (∫⁻ g, φ g ^ 2 ∂μ) * ∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ := by
          simp only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  calc ‖⟪u, ∫ g, z g • ∫ a, x a⁻¹ • w (g * a) ∂μ ∂μ⟫_ℂ‖ₑ ^ 2
      = ‖∫ g, z g * f g ∂μ‖ₑ ^ 2 := by
        rw [← integral_inner hzv]
        simp only [inner_smul_right, hf]
    _ ≤ (∫⁻ g, φ g * ‖f g‖ₑ ∂μ) ^ 2 := by
        gcongr
        simpa only [hφf] using eNorm_integral_le_lintegral_eNorm fun g => z g * f g
    _ ≤ (∫⁻ g, φ g ^ 2 ∂μ) * ∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ := hCS
    _ ≤ (∫⁻ g, ‖z g‖ₑ ^ 2 ∂μ) * ∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ := by
        gcongr with g
        exact hφz g
    _ = _ := by rw [hlin]; ring

omit [CompleteSpace E] in
/-- **Schur's bound.** Let `e` be an idempotent kernel for a measure `μ` invariant under left
translations and inversion, `x` integrable with `e ⋆ x = x`, and `w` vectors of an inner product
space with `⟪w a, w b⟫ = e (a⁻¹ * b) / e 1 * q`. Then the integral of the vectors
`(w ⋆ x) g = ∫ a, x a⁻¹ • w (g * a)` against any `z : G → ℂ` satisfies
`‖∫ g, z g • (w ⋆ x) g‖ₑ² ≤ ‖(w ⋆ x) 1‖² / ‖e 1‖ * ∫⁻ g, ‖z g‖ₑ²`.

The factor `∫⁻ g, ‖z g‖ₑ²` is a lower Lebesgue integral, `∞` when `z` is not square integrable,
and the whole right side is `0` when the coefficient `‖(w ⋆ x) 1‖² / ‖e 1‖` vanishes (Lean's
`0 * ∞ = 0`). The left side is a Bochner integral, which is `0` when `g ↦ z g • (w ⋆ x) g` is
not integrable or `E` is not complete; when `E` is a Hilbert space and `z • (w ⋆ x)` is
integrable, this is a bound on the genuine Bochner integral. -/
theorem eNorm_integral_smul_sq_le (he : IsIdempotentKernel e μ) (hx : Integrable x μ)
    (hex : ∀ y, ∫ a, x a⁻¹ * e (y * a) ∂μ = x y)
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = e (a⁻¹ * b) / e 1 * q) (z : G → ℂ) :
    ‖∫ g, z g • ∫ a, x a⁻¹ • w (g * a) ∂μ ∂μ‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖∫ a, x a⁻¹ • w a ∂μ‖ ^ 2 / ‖e 1‖) * ∫⁻ g, ‖z g‖ₑ ^ 2 ∂μ := by
  -- Let `V` be the integral and `H` the span of the `w a`. The bound for `⟪u, V⟫`, `u ∈ H`,
  -- passes to the closure of `H`, which contains `V`; there it is applied to `u = V`.
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  by_cases hzv : Integrable (fun g => z g • ∫ a, x a⁻¹ • w (g * a) ∂μ) μ
  swap
  · simp [integral_undef hzv]
  set V := ∫ g, z g • ∫ a, x a⁻¹ • w (g * a) ∂μ ∂μ with hV
  set B := ENNReal.ofReal (‖∫ a, x a⁻¹ • w a ∂μ‖ ^ 2 / ‖e 1‖) * ∫⁻ g, ‖z g‖ₑ ^ 2 ∂μ
  obtain hBtop | hBfin := eq_or_ne B ⊤
  · simp [hBtop]
  set H : Submodule ℂ E := Submodule.span ℂ (Set.range w)
  have hV_mem : V ∈ closure (H : Set E) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
    intro u hu
    rw [hV, ← integral_inner hzv]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    rw [Pi.zero_apply, inner_smul_right, ← integral_inner (integrable_smul he hx hw g)]
    simp [inner_smul_right, Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self _)) hu]
  have hclosed : IsClosed {u : E | ‖⟪u, V⟫_ℂ‖ₑ ^ 2 ≤ B * ‖u‖ₑ ^ 2} :=
    isClosed_le (by fun_prop) ((ENNReal.continuous_const_mul hBfin).comp (by fun_prop))
  have hVV : ‖⟪V, V⟫_ℂ‖ₑ ^ 2 ≤ B * ‖V‖ₑ ^ 2 :=
    closure_minimal (fun u hu => eNorm_inner_integral_smul_sq_le he hx hex hw hzv hu) hclosed
      hV_mem
  have hself : ‖⟪V, V⟫_ℂ‖ₑ = ‖V‖ₑ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    simp
  rw [hself, sq (‖V‖ₑ ^ 2)] at hVV
  rcases eq_or_ne (‖V‖ₑ ^ 2) 0 with h0 | h0
  · simp [h0]
  exact (ENNReal.mul_le_mul_iff_left h0 (by simp)).1 hVV

end Vectors

end IsIdempotentKernel

end TauCeti
