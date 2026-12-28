/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Extend

/-!
# Real and complex inner product compatibility and real-span isotropy

Let `E` be a seminormed group carrying both an `RCLike` inner product over `𝕜` (in particular `ℂ`)
and a real inner product for the same norm. Because both inner products satisfy the norm-square
identity on `(E, +, ‖·‖)`, polarization forces `⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜`
(`TauCeti.inner_real_eq_re_inner`) without any separate compatibility hypothesis. This applies
simultaneously to `InnerProductSpace.rclikeToReal` (and `InnerProductSpace.complexToReal`) and to
spaces such as `EuclideanSpace ℂ ι` whose coordinatewise real inner product is only propositionally
equal to `Re ⟪·, ·⟫_ℂ`. For `𝕜 = ℂ` the imaginary part is then `Im ⟪x, y⟫_ℂ = ⟪i x, y⟫_ℝ`
(`TauCeti.im_inner_eq_real_inner_I_smul`). Multiplying both vectors by `ζ : 𝕜` scales their
`𝕜`-inner product by `‖ζ‖ ^ 2` (`TauCeti.inner_smul_smul`), so it preserves it when `‖ζ‖ = 1`
(`TauCeti.inner_smul_smul_of_norm_eq_one`), and on a space with a compatible real inner product it
scales the real inner product by `‖ζ‖ ^ 2` too (`TauCeti.real_inner_smul_smul`), preserving it
when `‖ζ‖ = 1` (`TauCeti.real_inner_smul_smul_of_norm_eq_one`). On such a space the real inner
product of `x` with `ζ • x` is `re ζ * ‖x‖ ^ 2` (`TauCeti.real_inner_smul_self_right`).

On any complex inner product space, Hermitian symmetry gives `Im ⟪x, x⟫_ℂ = 0`, so pairwise
vanishing of `Im ⟪·, ·⟫_ℂ` on a generating set `s` extends by `ℝ`-bilinearity to all pairs in
`Submodule.span ℝ s` (`Set.Pairwise.im_inner_eq_zero_of_mem_span`). Geometrically, this expresses
isotropy of the real span for the alternating form `Im ⟪·, ·⟫_ℂ` (the standard Kähler/symplectic
form when `E` is normed), which becomes the Lagrangian condition when the real span has half the
ambient real dimension.

Conversely, let `E` be a real inner product space with a compatible complex structure. The
complex-linear extension `⟪v, w⟫_ℂ = ⟪v, w⟫ - i ⟪v, i w⟫` of `⟪v, ·⟫`
(`Module.Dual.extendRCLike`) is complex-linear in `w` and real-linear in `v`, and its real part is
`⟪v, w⟫` (`TauCeti.re_extendRCLike_innerₗ`). If multiplication by `i` preserves the real inner
product, as it does for the real part of a Hermitian metric, then it is conjugate-linear in `v`
(`TauCeti.extendRCLike_innerₗ_smul_left`) and Hermitian (`TauCeti.conj_extendRCLike_innerₗ`): it
is the Hermitian form whose real part is the given inner product. A complex-linear map symmetric for
the real inner product is also symmetric for this form
(`TauCeti.extendRCLike_innerₗ_apply_eq_of_isSymmetric`). Whether or not `i` preserves it,
a finite Parseval frame `(vᵢ)` for the real inner product, such as a real orthonormal basis, gives
`∑ᵢ ⟪vᵢ, y⟫_ℂ vᵢ = 2 y` (`TauCeti.sum_extendRCLike_innerₗ_smul_eq`).

## Main results

* `TauCeti.inner_real_eq_re_inner`: `⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜` whenever a `𝕜`-inner product
  (for `[RCLike 𝕜]`) and a real inner product share the same seminormed group structure.
* `TauCeti.im_inner_eq_real_inner_I_smul`: `Im ⟪x, y⟫_ℂ = ⟪i x, y⟫_ℝ` on such a space for `𝕜 = ℂ`.
* `TauCeti.inner_smul_smul`: `⟪ζ • x, ζ • y⟫_𝕜 = ‖ζ‖ ^ 2 * ⟪x, y⟫_𝕜` for `ζ : 𝕜`.
* `TauCeti.inner_lsmul_lsmul`: scalar multiplication, as a bilinear map, multiplies inner products:
  `⟪r • y, r' • y'⟫_𝕜 = ⟪r, r'⟫_𝕜 * ⟪y, y'⟫_𝕜`.
* `TauCeti.inner_smul_smul_of_norm_eq_one`: `⟪ζ • x, ζ • y⟫_𝕜 = ⟪x, y⟫_𝕜` when `‖ζ‖ = 1`.
* `LinearMap.inner_inv_sqrt_smul_apply_eq_div`: scaling a linear map by `(√c)⁻¹` divides the
  pairings of its images by `c` when `0 ≤ c`.
* `TauCeti.real_inner_smul_smul`: `⟪ζ • x, ζ • y⟫_ℝ = ‖ζ‖ ^ 2 * ⟪x, y⟫_ℝ` for `ζ : 𝕜` on such a
  space.
* `TauCeti.real_inner_smul_smul_of_norm_eq_one`: `⟪ζ • x, ζ • y⟫_ℝ = ⟪x, y⟫_ℝ` when `‖ζ‖ = 1`.
* `TauCeti.real_inner_smul_self_right`: `⟪x, ζ • x⟫_ℝ = re ζ * ‖x‖ ^ 2` for `ζ : 𝕜` on such a
  space.
* `Set.Pairwise.im_inner_eq_zero_of_mem_span`: if `Im ⟪x, y⟫_ℂ` vanishes for distinct elements of
  `s`, then `Im ⟪x, y⟫_ℂ = 0` for all `x, y ∈ Submodule.span ℝ s`.
* `TauCeti.real_inner_smul_left_eq_real_inner_smul_right`: multiplication by a real complex number
  is symmetric for a real inner product.
* `TauCeti.eq_zero_of_forall_real_inner_I_smul`: if `⟪a, i t⟫ = ⟪i a, t⟫` for all `a`, then `t = 0`.
* `TauCeti.extendRCLike_innerₗ_smul_left`, `TauCeti.conj_extendRCLike_innerₗ`: for an `i`-invariant
  real inner product, `⟪v, w⟫ - i ⟪v, i w⟫` is a Hermitian form.
* `TauCeti.extendRCLike_innerₗ_apply_eq_of_isSymmetric`: a complex-linear map symmetric for the
  real inner product is symmetric for `⟪v, w⟫ - i ⟪v, i w⟫`.
* `TauCeti.extendRCLike_innerₗ_eq_inner`: when the real inner product is the real part of a complex
  one, `⟪v, w⟫ - i ⟪v, i w⟫` is that complex inner product.
* `TauCeti.inner_apply_eq_neg_inner_apply_of_isometry`: an endomorphism that a real isometry into
  a complex inner product space carries to multiplication by `i` is skew-adjoint.
* `TauCeti.inner_map_map_eq_zero_of_isometry`: for such an isometry `κ`, a vector real-orthogonal
  to `p` and to `J p` is carried to a vector Hermitian orthogonal to `κ p`.
* `TauCeti.apply_apply_eq_neg_of_isometry`: such an endomorphism squares to `-1`.
* `TauCeti.sum_extendRCLike_innerₗ_smul_eq`: a Parseval frame `y = ∑ᵢ ⟪vᵢ, y⟫ vᵢ` for the real
  inner product gives `∑ᵢ ⟪vᵢ, y⟫_ℂ vᵢ = 2 y` for the complex pairings.
* `TauCeti.abs_im_inner_le_norm` and `TauCeti.abs_im_inner_eq_norm_iff`: imaginary-part
  Cauchy–Schwarz inequality `|Im ⟪u, v⟫_ℂ| ≤ ‖u‖ * ‖v‖` and its imaginary-proportionality equality
  criterion.
* `TauCeti.im_inner_sq_add_re_inner_sq_le_norm_mul_norm_sq`: squared imaginary and real parts
  of `⟪u, v⟫_ℂ` bounded by the squared product of the norms.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- On any seminormed space carrying both a `𝕜`-inner product (for an `RCLike` field `𝕜`) and a
real inner product for the same norm, the real inner product equals the real part of the
`𝕜`-inner product. -/
theorem inner_real_eq_re_inner (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [InnerProductSpace ℝ E] (x y : E) :
    ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜 := by
  linarith [norm_add_sq (𝕜 := 𝕜) x y, norm_add_sq_real x y]

/-- On any seminormed space carrying both a complex and a real inner product for the same norm,
the imaginary part of the complex inner product `⟪x, y⟫_ℂ` is the real inner product of `i x`
with `y`. -/
theorem im_inner_eq_real_inner_I_smul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] [InnerProductSpace ℝ E] (x y : E) :
    (⟪x, y⟫_ℂ).im = ⟪Complex.I • x, y⟫_ℝ := by
  rw [inner_real_eq_re_inner ℂ, inner_smul_left]
  simp

/-- Multiplying both vectors by `ζ : 𝕜` scales their `𝕜`-inner product by `‖ζ‖ ^ 2`. -/
theorem inner_smul_smul {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (ζ : 𝕜) (x y : E) :
    ⟪ζ • x, ζ • y⟫_𝕜 = (‖ζ‖ : 𝕜) ^ 2 * ⟪x, y⟫_𝕜 := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul]

/-- Scalar multiplication, as a bilinear map, multiplies inner products. -/
theorem inner_lsmul_lsmul {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (r r' : 𝕜) (y y' : F) :
    ⟪ContinuousLinearMap.lsmul 𝕜 𝕜 r y, ContinuousLinearMap.lsmul 𝕜 𝕜 r' y'⟫_𝕜 =
      ⟪r, r'⟫_𝕜 * ⟪y, y'⟫_𝕜 := by
  simp only [ContinuousLinearMap.lsmul_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply]
  ring

/-- Multiplying both vectors by a scalar `ζ : 𝕜` of norm one, such as a unit complex number,
does not change their `𝕜`-inner product. -/
theorem inner_smul_smul_of_norm_eq_one {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {ζ : 𝕜} (hζ : ‖ζ‖ = 1) (x y : E) :
    ⟪ζ • x, ζ • y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [inner_smul_smul, hζ, RCLike.ofReal_one, one_pow, one_mul]

/-- On any seminormed space carrying both a `𝕜`-inner product (for an `RCLike` field `𝕜`) and a
real inner product for the same norm, scalar multiplication by `ζ : 𝕜` scales the real inner
product by `‖ζ‖ ^ 2`. -/
theorem real_inner_smul_smul {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [InnerProductSpace ℝ E] (ζ : 𝕜) (x y : E) :
    ⟪ζ • x, ζ • y⟫_ℝ = ‖ζ‖ ^ 2 * ⟪x, y⟫_ℝ := by
  rw [inner_real_eq_re_inner 𝕜, inner_real_eq_re_inner 𝕜, inner_smul_smul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul]

/-- On any seminormed space carrying both a `𝕜`-inner product (for an `RCLike` field `𝕜`) and a
real inner product for the same norm, multiplying both vectors by a scalar `ζ : 𝕜` of norm one,
such as `Complex.I`, does not change their real inner product. -/
theorem real_inner_smul_smul_of_norm_eq_one {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [InnerProductSpace ℝ E] {ζ : 𝕜} (hζ : ‖ζ‖ = 1) (x y : E) :
    ⟪ζ • x, ζ • y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_smul_smul, hζ, one_pow, one_mul]

/-- On any seminormed space carrying both a `𝕜`-inner product (for an `RCLike` field `𝕜`) and a
real inner product for the same norm, the real inner product of `x` with `ζ • x`, for `ζ : 𝕜`, is
`re ζ * ‖x‖ ^ 2`. Mathlib's root `real_inner_smul_self_right` is the case of a real scalar. -/
theorem real_inner_smul_self_right {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [InnerProductSpace ℝ E] (ζ : 𝕜) (x : E) :
    ⟪x, ζ • x⟫_ℝ = RCLike.re ζ * ‖x‖ ^ 2 := by
  rw [inner_real_eq_re_inner 𝕜, inner_smul_right, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.re_mul_ofReal]

end TauCeti

namespace LinearMap

/-- Scaling `P` by `(√c)⁻¹` divides the pairing `⟪U (P x), P y⟫` by `c` for `0 ≤ c`.
This includes `c = 0`, when both sides vanish.

This generalizes the normalization in `New.Filling.hasAmplitudeBlocks_smul_of_inner_eq`
from [lsernau/grh-lean, `New/Spanning/Unfolding/Moments.lean` at `72fead1`][moments].

[moments]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/
theorem inner_inv_sqrt_smul_apply_eq_div {𝕜 S T : Type*} [RCLike 𝕜]
    [AddCommMonoid S] [Module 𝕜 S] [SeminormedAddCommGroup T] [InnerProductSpace 𝕜 T]
    (P : S →ₗ[𝕜] T) (U : T →ₗ[𝕜] T) (x y : S) {c : ℝ} (hc : 0 ≤ c) :
    ⟪U (((↑((√c)⁻¹) : 𝕜) • P) x), ((↑((√c)⁻¹) : 𝕜) • P) y⟫_𝕜 =
      ⟪U (P x), P y⟫_𝕜 / (c : 𝕜) := by
  have hfactor : (‖(↑((√c)⁻¹) : 𝕜)‖ : 𝕜) ^ 2 = (c : 𝕜)⁻¹ := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ← RCLike.ofReal_pow, inv_pow, Real.sq_sqrt hc, RCLike.ofReal_inv]
  simp only [LinearMap.smul_apply, map_smul, TauCeti.inner_smul_smul, hfactor, div_eq_inv_mul]

end LinearMap

namespace Set.Pairwise

/-- If `Im ⟪x, y⟫_ℂ = 0` for distinct elements of `s`, then `Im ⟪x, y⟫_ℂ = 0` for all
`x, y ∈ Submodule.span ℝ s`: the real span of `s` is isotropic for `Im ⟪·, ·⟫_ℂ`. -/
theorem im_inner_eq_zero_of_mem_span {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Set E} (hs : s.Pairwise fun x y ↦ (⟪x, y⟫_ℂ).im = 0)
    {x y : E} (hx : x ∈ Submodule.span ℝ s) (hy : y ∈ Submodule.span ℝ s) :
    (⟪x, y⟫_ℂ).im = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases eq_or_ne u v with rfl | huv
      · exact inner_self_im (𝕜 := ℂ) u
      · exact hs hu hv huv
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [inner_add_right, Complex.add_im, hy₁, hy₂, add_zero]
    | smul r y _ hy =>
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right]
      simp [hy]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, Complex.add_im, hx₁, hx₂, add_zero]
  | smul r x _ hx =>
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left]
    simp [hx]

end Set.Pairwise

/-! ### The Hermitian form of an `i`-invariant real inner product -/

section ExtendRCLike

open ComplexConjugate

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The complex-linear extension of `⟪v, ·⟫` is `w ↦ ⟪v, w⟫ - i ⟪v, i w⟫`, with the coercion
`Complex.ofReal`. -/
theorem extendRCLike_innerₗ_apply (v w : E) :
    Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E v) w =
      (⟪v, w⟫_ℝ : ℂ) - Complex.I * (⟪v, Complex.I • w⟫_ℝ : ℂ) := by
  rw [Module.Dual.extendRCLike_apply, innerₗ_apply_apply, innerₗ_apply_apply, RCLike.I_to_complex,
    RCLike.ofReal_eq_complex_ofReal]

/-- The real part of the complex-linear extension `⟪v, w⟫ - i ⟪v, i w⟫` of `⟪v, ·⟫` is the real
inner product `⟪v, w⟫`. -/
@[simp]
theorem re_extendRCLike_innerₗ (v w : E) :
    (Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E v) w).re = ⟪v, w⟫_ℝ := by
  rw [← RCLike.re_to_complex, Module.Dual.re_extendRCLike_apply, innerₗ_apply_apply]

/-- Multiplication by a complex number `c` with `conj c = c`, that is by a real number, is
symmetric for the real inner product: `⟪c v, w⟫ = ⟪v, c w⟫`. -/
theorem real_inner_smul_left_eq_real_inner_smul_right {c : ℂ} (hc : conj c = c) (v w : E) :
    ⟪c • v, w⟫_ℝ = ⟪v, c • w⟫_ℝ := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = c := ⟨c.re, Complex.conj_eq_iff_re.1 hc⟩
  have h (y : E) : (r : ℂ) • y = r • y := (RCLike.real_smul_eq_coe_smul (K := ℂ) r y).symm
  rw [h, h, real_inner_smul_left, real_inner_smul_right]

omit [IsScalarTower ℝ ℂ E] in
/-- If multiplication by `i` preserves a real inner product, then `⟪i v, w⟫ = -⟪v, i w⟫`. -/
theorem real_inner_I_smul_left (hE : ∀ v w : E, ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ)
    (v w : E) : ⟪Complex.I • v, w⟫_ℝ = -⟪v, Complex.I • w⟫_ℝ := by
  have h := hE (Complex.I • v) w
  rwa [smul_smul, Complex.I_mul_I, neg_smul, one_smul, inner_neg_left, eq_comm] at h

/-- A vector `t` with `⟪a, i t⟫ = ⟪i a, t⟫` for all `a` vanishes: for `a = i t` this says
`‖i t‖² = -‖t‖²`. The real inner product need not be preserved by multiplication by `i`. -/
theorem eq_zero_of_forall_real_inner_I_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Module ℂ E] {t : E}
    (h : ∀ a : E, ⟪a, Complex.I • t⟫_ℝ = ⟪Complex.I • a, t⟫_ℝ) : t = 0 := by
  have ht := h (Complex.I • t)
  rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul, inner_neg_left] at ht
  have h0 : ⟪t, t⟫_ℝ = 0 :=
    le_antisymm (by linarith [real_inner_self_nonneg (x := Complex.I • t)]) real_inner_self_nonneg
  exact inner_self_eq_zero.1 h0

/-- If multiplication by `i` preserves a real inner product, then the complex-linear extension
`⟪v, w⟫ - i ⟪v, i w⟫` of `⟪v, ·⟫` is conjugate-linear in `v`. -/
theorem extendRCLike_innerₗ_smul_left
    (hE : ∀ v w : E, ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ) (c : ℂ) (v w : E) :
    Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E (c • v)) w =
      conj c * Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E v) w := by
  have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, ← algebraMap_smul ℂ c.re v, ← algebraMap_smul ℂ c.im (Complex.I • v)]
    simp
  have hI : Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E (Complex.I • v)) w =
      -Complex.I * Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E v) w := by
    rw [extendRCLike_innerₗ_apply, extendRCLike_innerₗ_apply, hE, real_inner_I_smul_left hE]
    push_cast
    linear_combination -(⟪v, Complex.I • w⟫_ℝ : ℂ) * Complex.I_sq
  rw [← Module.Dual.extendRCLikeₗ_apply, hc]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Module.Dual.extendRCLikeₗ_apply, hI, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- If multiplication by `i` preserves a real inner product, then the complex-linear extension
`⟪v, w⟫ - i ⟪v, i w⟫` of `⟪v, ·⟫` is Hermitian. -/
theorem conj_extendRCLike_innerₗ (hE : ∀ v w : E, ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ)
    (v w : E) :
    conj (Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E v) w) =
      Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E w) v := by
  rw [extendRCLike_innerₗ_apply, extendRCLike_innerₗ_apply, real_inner_comm (Complex.I • v) w,
    real_inner_I_smul_left hE, real_inner_comm w v]
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- A complex-linear endomorphism `σ` that is symmetric for the real inner product is symmetric
for the complex-linear extension `⟪u, w⟫ - i ⟪u, i w⟫` of `⟪u, ·⟫`:
`⟪σ u, w⟫_ℂ = ⟪u, σ w⟫_ℂ`. -/
theorem extendRCLike_innerₗ_apply_eq_of_isSymmetric {σ : E →ₗ[ℂ] E}
    (hσ : (σ.restrictScalars ℝ).IsSymmetric) (u w : E) :
    Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E (σ u)) w =
      Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E u) (σ w) := by
  have h (u w : E) : ⟪σ u, w⟫_ℝ = ⟪u, σ w⟫_ℝ := hσ u w
  rw [extendRCLike_innerₗ_apply, extendRCLike_innerₗ_apply, h, h, map_smul]

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- **Parseval families and the complex pairings.** Let `E` be a complex vector space with a real
inner product, and `(vᵢ)` a finite family with `y = ∑ᵢ ⟪vᵢ, y⟫ vᵢ` for every `y`, a Parseval frame
for the real inner product. Then `∑ᵢ ⟪vᵢ, y⟫_ℂ vᵢ = 2 y` for the complex-linear extensions
`⟪v, y⟫_ℂ = ⟪v, y⟫ - i ⟪v, i y⟫` of `⟪v, ·⟫`. -/
theorem TauCeti.sum_extendRCLike_innerₗ_smul_eq {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : ∀ y, ∑ i, ⟪v i, y⟫_ℝ • v i = y) (y : E) :
    ∑ i, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E (v i)) y • v i = (2 : ℂ) • y := by
  have h (z : E) : ∑ i, (⟪v i, z⟫_ℝ : ℂ) • v i = z := by
    simpa only [← Complex.coe_algebraMap, algebraMap_smul] using hv z
  simp only [TauCeti.extendRCLike_innerₗ_apply, sub_smul, Finset.sum_sub_distrib, mul_smul]
  rw [← Finset.smul_sum, h, h, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    two_smul]

end ExtendRCLike

namespace TauCeti

/-- On a space carrying both a complex inner product and a real inner product for the same norm,
with compatible scalar actions, the complex-linear extension `⟪v, w⟫ - i ⟪v, i w⟫` of the real
inner product `⟪v, ·⟫` is the complex inner product `⟪v, w⟫_ℂ`. For instance, for the real inner
product `Re ⟪·, ·⟫_ℂ` of `InnerProductSpace.rclikeToReal`, the complex pairings of
`Module.Dual.extendRCLike` recover the Hermitian inner product. -/
@[simp]
theorem extendRCLike_innerₗ_eq_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] [InnerProductSpace ℝ E] [IsScalarTower ℝ ℂ E] (v w : E) :
    Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ E v) w = ⟪v, w⟫_ℂ := by
  rw [extendRCLike_innerₗ_apply, inner_real_eq_re_inner ℂ, inner_real_eq_re_inner ℂ,
    inner_smul_right]
  apply Complex.ext <;> simp

/-- An endomorphism `J` of a real inner product space that a real isometry `κ` into a complex inner
product space carries to multiplication by `i`, `κ (J s) = i • κ s`, is skew-adjoint:
`⟪J u, w⟫ = -⟪u, J w⟫`. -/
theorem inner_apply_eq_neg_inner_apply_of_isometry {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (κ : V →ₗᵢ[ℝ] W)
    {J : V →L[ℝ] V} (hκJ : ∀ s, κ (J s) = Complex.I • κ s) (u w : V) :
    ⟪J u, w⟫_ℝ = -⟪u, J w⟫_ℝ := by
  let : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  rw [← κ.inner_map_map, ← κ.inner_map_map, hκJ, hκJ, real_inner_eq_re_inner ℂ,
    real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right]
  simp

/-- For a real isometry `κ` into a complex inner product space carrying an endomorphism `J` to
multiplication by `i`, `κ (J s) = i • κ s`, a vector `q` real-orthogonal to `p` and to `J p` is
carried to a vector Hermitian orthogonal to `κ p`: `⟪κ p, κ q⟫_ℂ = 0`. -/
theorem inner_map_map_eq_zero_of_isometry {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (κ : V →ₗᵢ[ℝ] W)
    {J : V →L[ℝ] V} (hκJ : ∀ s, κ (J s) = Complex.I • κ s) {p q : V} (h₁ : ⟪q, p⟫_ℝ = 0)
    (h₂ : ⟪q, J p⟫_ℝ = 0) : ⟪κ p, κ q⟫_ℂ = 0 := by
  let : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  have hr := κ.inner_map_map p q
  have hi := κ.inner_map_map (J p) q
  rw [real_inner_eq_re_inner ℂ, real_inner_comm, h₁] at hr
  rw [real_inner_eq_re_inner ℂ, real_inner_comm, h₂, hκJ, inner_smul_left] at hi
  apply Complex.ext
  · simpa using hr
  · simpa using hi

/-- An endomorphism `J` that a real isometry `κ` into a complex normed space carries to
multiplication by `i`, `κ (J s) = i • κ s`, squares to `-1`. -/
theorem apply_apply_eq_neg_of_isometry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (κ : V →ₗᵢ[ℝ] W) {J : V →L[ℝ] V}
    (hκJ : ∀ s, κ (J s) = Complex.I • κ s) (s : V) : J (J s) = -s :=
  κ.injective <| by rw [hκJ, hκJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

section ImInner

open Complex InnerProductSpace

/-- The imaginary part of a complex inner product is bounded by the product of the norms:
`|im ⟪u, v⟫_ℂ| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_im_inner_le_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : |(⟪u, v⟫_ℂ).im| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_im_le_norm ⟪u, v⟫_ℂ).trans (norm_inner_le_norm u v)

/-- Equality in `abs_im_inner_le_norm` holds iff `v = 0` or `u = (I * μ) • v` for some
`μ : ℝ`. -/
theorem abs_im_inner_eq_norm_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) :
    |(⟪u, v⟫_ℂ).im| = ‖u‖ * ‖v‖ ↔ v = 0 ∨ ∃ μ : ℝ, u = (Complex.I * (μ : ℂ)) • v := by
  constructor
  · intro h
    by_cases hv : v = 0
    · exact Or.inl hv
    · refine Or.inr ?_
      -- Step 1: Equality in Cauchy–Schwarz forces proportionality, and zero real part makes
      -- the inner product purely imaginary.
      have hcs : ‖⟪v, u⟫_ℂ‖ = ‖v‖ * ‖u‖ := by
        rw [norm_inner_symm, mul_comm]
        exact le_antisymm (norm_inner_le_norm u v) (h ▸ Complex.abs_im_le_norm ⟪u, v⟫_ℂ)
      have hlin := ((norm_inner_eq_norm_tfae (𝕜 := ℂ) v u).out 1 2).mp hcs
      have hre : (⟪u, v⟫_ℂ).re = 0 :=
        Complex.abs_im_eq_norm.mp (by rw [h, norm_inner_symm, mul_comm, ← hcs])
      -- Step 2: Compute the proportionality scalar `⟪v, u⟫ / ⟪v, v⟫` as `I * (-im ⟪u, v⟫ / ‖v‖^2)`.
      refine ⟨-(⟪u, v⟫_ℂ).im / ‖v‖ ^ 2, ?_⟩
      have huv : ⟪u, v⟫_ℂ = Complex.I * ((⟪u, v⟫_ℂ).im : ℂ) := by
        apply Complex.ext <;> simp [hre]
      have hvu : ⟪v, u⟫_ℂ = -(Complex.I * ((⟪u, v⟫_ℂ).im : ℂ)) := by
        calc ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := (inner_conj_symm v u).symm
          _ = -(Complex.I * ((⟪u, v⟫_ℂ).im : ℂ)) := by rw [huv]; simp
      have hcoeff : (⟪v, u⟫_ℂ / ⟪v, v⟫_ℂ) =
          Complex.I * ((-(⟪u, v⟫_ℂ).im / ‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [hvu, inner_self_eq_norm_sq_to_K]
        push_cast
        simp [div_eq_mul_inv, mul_assoc]
      rw [← hcoeff]
      exact hlin.resolve_left hv
  · rintro (rfl | ⟨μ, rfl⟩)
    · simp
    · have him : (starRingEnd ℂ (Complex.I * (μ : ℂ)) * (‖v‖ : ℂ) ^ 2).im =
          -(μ * ‖v‖ ^ 2) := by
        simp [← Complex.ofReal_pow, Complex.mul_im]
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      calc |(starRingEnd ℂ (Complex.I * (μ : ℂ)) * (‖v‖ : ℂ) ^ 2).im|
          = |-(μ * ‖v‖ ^ 2)| := congrArg abs him
        _ = ‖(Complex.I * (μ : ℂ)) • v‖ * ‖v‖ := by
            simp [norm_smul, abs_mul]
            ring

/-- The squared imaginary and real parts of a complex inner product are bounded by the squared
product of the norms: `im² + re² ≤ (‖u‖ * ‖v‖)²`. -/
theorem im_inner_sq_add_re_inner_sq_le_norm_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) :
    (⟪u, v⟫_ℂ).im ^ 2 + (⟪u, v⟫_ℂ).re ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
  have hnorm : ‖⟪u, v⟫_ℂ‖ ^ 2 = (⟪u, v⟫_ℂ).im ^ 2 + (⟪u, v⟫_ℂ).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2

end ImInner

end TauCeti
