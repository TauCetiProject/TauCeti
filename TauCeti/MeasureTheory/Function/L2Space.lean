/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.MeasureTheory.Function.Lp.Order
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Algebra.Order.Ring.PosPart.Sq
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Inner products of square-integrable functions

The pointwise inner product of two square-integrable functions with values in an inner product
space is integrable. Mathlib states this for elements of `L²` (`MeasureTheory.L2.integrable_inner`);
this file gives the form for functions satisfying `MemLp f 2 μ`, which is how second-moment
hypotheses on random vectors are usually stated, together with the special case of a quadratic
form `⟪B (f x), f x⟫` of a matrix `B` on a Euclidean-valued function. A measurable function with
values in a finite-dimensional space is square integrable if the second moment of its component
along every vector `v` is `‖v‖²`
(`MeasureTheory.AEStronglyMeasurable.memLp_two_of_integral_norm_inner_sq_eq`). Likewise the weighted
squared norm `V² ‖g‖²` of a square-integrable `g` against an essentially bounded weight `V` is
integrable (`MeasureTheory.MemLp.integrable_sq_mul_norm_sq`), and the squared norm `‖u‖²` of an
element `u` of `L²` is integrable (`MeasureTheory.Lp.integrable_sq_norm`). The `L²` seminorm of
`V • g` is the square root of `∫⁻ V² ‖g‖²` (`TauCeti.eLpNorm_two_smul_eq_lintegral_ofReal_rpow`),
so a bound `∫⁻ V² ‖g‖² ≤ K ∫ ‖g‖²` gives `‖V • g‖₂ ≤ √K ‖g‖₂`
(`MeasureTheory.MemLp.eLpNorm_two_smul_le_of_lintegral_le`), and a bound
`∫⁻ W² ‖y‖² ≤ K₀ ∫⁻ W² ‖f‖²` passes to any weight `w` comparable to `W`
(`TauCeti.eLpNorm_two_smul_le_of_lintegral_le_of_sq_le`). The `Lᵖ` seminorm of the pairing
`x ↦ ⟪f x, c⟫` of a function with a constant vector is at most `‖c‖ₑ` times that of `f`
(`MeasureTheory.eLpNorm_inner_const_le`), and for `f ∈ Lᵖ` the same holds for the real norms
(`MeasureTheory.MemLp.toReal_eLpNorm_inner_const_le`).
For counting measure, singleton-supported vectors separate L² functions and determine
continuous linear maps out of L². On a compact space with a finite measure, the L² pairing of an
L² function with a continuous function is an integral
(`MeasureTheory.L2.inner_toLp_continuousMap`), extending Mathlib's `ContinuousMap.inner_toLp`.
For real continuous functions the square of the L² norm is the integral of the square
(`ContinuousMap.norm_toLp_two_sq`), and the integral of a product is bounded in absolute
value by the product of their L² norms (`ContinuousMap.abs_integral_mul_le_norm_toLp_two`).
More generally, the L² pairing of an L² function with the class of any square-integrable
function is the integral of their pointwise inner product (`MeasureTheory.L2.inner_toLp`), also
in the other order for an L² function given by an almost-everywhere representative
(`MeasureTheory.L2.toLp_inner_of_ae_eq`), and it is bounded by the `L¹` seminorm of any function
dominating the product of the pointwise norms (`MeasureTheory.L2.enorm_inner_le_eLpNorm_of_ae_le`).
In particular, that integral is zero for representatives of orthogonal classes
(`MeasureTheory.L2.integral_inner_eq_zero_of_forall_ae_eq`).
For `a, b ∈ L²`, the absolute value of the imaginary part of `⟪a, b⟫` is at most
`‖a - c‖_r ‖b‖_{r'} + ‖c‖_r ‖b - d‖_{r'}` for any functions `c` and `d` whose pointwise inner
product is real (`MeasureTheory.L2.enorm_im_inner_le_of_ae_im_inner_eq_zero`).
Integration against a square-integrable real function
`h` is the inner product with `h`, hence Lipschitz on `Lp ℝ 2 μ` with constant `‖h‖₂`
(`MeasureTheory.MemLp.lipschitzWith_integral_mul`). On a finite measure space the pairing of a
constant class `c` with `f` is `⟪c, ∫ f⟫` (`MeasureTheory.L2.inner_const_left`), in the other
order `⟪∫ f, c⟫` (`MeasureTheory.L2.inner_const_right`), and for the scalar constant `1` it
equals `∫ f ∂μ` (`MeasureTheory.L2.inner_const_one`). The zero class pairs to zero with every
function
(`MeasureTheory.Lp.integral_inner_coeFn_zero_left`), and composition with a measure-preserving map
preserves the L² inner product (`MeasureTheory.Lp.inner_compMeasurePreserving`).
An L² function orthogonal to every L² function vanishing outside a measurable set vanishes
almost everywhere on that set (`MeasureTheory.L2.ae_restrict_eq_zero_of_forall_inner_eq_zero`).
The second moment of a finite sum of pairwise orthogonal functions with values in a real inner
product space is the sum of their second moments
(`TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero`), with a scalar specialization
`TauCeti.integral_sq_sum_of_pairwise_integral_mul_eq_zero`. A weak equation
`∫ ⟪y, p⟫ = ∫ ⟪g, η⟫` whose left side differs pointwise from `⟪y, p₀⟫` by `⟪w, η⟫` becomes
`∫ ⟪y, p₀⟫ = ∫ ⟪g - w, η⟫` (`TauCeti.integral_inner_eq_integral_inner_sub_of_inner_eq_add`).
If `‖b‖ ≤ w`, then `|⟪b, g⟫ f| ≤ w ‖g‖ |f|` (`TauCeti.norm_inner_mul_le_of_norm_le`), and
integrating, `-∫ ⟪b, g⟫ f ≤ ∫ w ‖g‖ |f|` (`TauCeti.neg_integral_inner_mul_le`); this bounds the
drift term of the weak form of an elliptic operator. If `W` is square integrable and the operator
field `A` is essentially bounded, then `|∫ ⟪W, A W⟫| ≤ ‖A‖_∞ ∫ ‖W‖²`
(`TauCeti.abs_integral_inner_apply_le`).
The integral of `⟪f x, c⟫` is `⟪∫ f, c⟫` (`integral_inner_left`), the counterpart of Mathlib's
`integral_inner` with the integrand in the left slot, the pairing `∫ ⟪f, g⟫` is conjugate
symmetric (`integral_inner_conj_symm`), and the integral of the Hilbert space
adjoints `(f x)†` of an operator-valued function is `(∫ f)†`
(`ContinuousLinearMap.integral_adjoint`).
Indicators of any countably spanning generating π-system of finite-measure sets have
dense real linear span in L². For initial intervals of a second-countable linear order, a
continuous linear map out of `L²` therefore takes almost everywhere `m`-measurable values
once it does so on the indicators (`TauCeti.aestronglyMeasurable_of_indicatorConstLp_Iic`).

The space `L²` of an open-positive, locally finite measure restricted to a nonempty open subset
of a nontrivial real normed space is infinite-dimensional
(`MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen`), which applies to Lebesgue measure
on a nonempty open subset of `ℝⁿ`, `n ≥ 1`: the indicators of disjoint annuli are linearly
independent (`TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint`).

For a complex inner product space `F` regarded as a real one (`InnerProductSpace.complexToReal`),
the real inner product on `L²(α, F)` is the real part of the complex one
(`MeasureTheory.L2.real_inner_eq_re_inner`), so the real adjoint of a complex-linear operator
on `L²` is its complex adjoint (`MeasureTheory.L2.adjoint_restrictScalars`). For a family of
inner product spaces `G i`, evaluating coordinate `i` of an `L²(α, ℓ²(G))` function is adjoint to
placing an `L²(α, G i)` function in coordinate `i` (`MeasureTheory.L2.inner_evalCLM_compLpL`).

On real `L²`, the squared norm of the positive part, `g ↦ ‖g⁺‖²`, is Fréchet differentiable with
derivative `k ↦ 2 ⟪f⁺, k⟫` at `f` (`MeasureTheory.Lp.hasFDerivAt_norm_posPart_sq`), and so is the
squared norm `g ↦ ‖(g - k)⁺‖²` of the truncation above a level `k ≥ 0`, with derivative
`h ↦ 2 ⟪(f - k)⁺, h⟫` (`MeasureTheory.Lp.hasFDerivAt_norm_posPartAbove_sq`). Truncation
arguments for evolution equations use them to differentiate `‖(u(t) - k)⁺‖²` in time.
-/

public section

open Function MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace MeasureTheory

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An a.e. strongly measurable function is square integrable if its totalized squared-norm
integral is nonzero. -/
theorem AEStronglyMeasurable.memLp_two_of_integral_norm_sq_ne_zero
    {F : Type*} [NormedAddCommGroup F] {f : α → F} (hf : AEStronglyMeasurable f μ)
    (h : ∫ x, ‖f x‖ ^ 2 ∂μ ≠ 0) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2 (Integrable.of_integral_ne_zero h)

/-- **Isotropic functions are square integrable.** Let `f` be a.e. strongly measurable with values
in a finite-dimensional inner product space. If `∫ ‖⟪v, f⟫‖² = ‖v‖²` for every vector `v`, then
`f` is square integrable. -/
theorem AEStronglyMeasurable.memLp_two_of_integral_norm_inner_sq_eq [FiniteDimensional 𝕜 E]
    {f : α → E} (hf : AEStronglyMeasurable f μ)
    (h : ∀ v : E, ∫ x, ‖⟪v, f x⟫_𝕜‖ ^ 2 ∂μ = ‖v‖ ^ 2) : MemLp f 2 μ := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [memLp_two_iff_integrable_sq_norm hf]
  simp_rw [← b.sum_sq_norm_inner_right]
  refine integrable_finsetSum _ fun i _ ↦ Integrable.of_integral_ne_zero ?_
  simp [h]

/-- The integral of the square of a sum of real square-integrable functions expands into
its two square integrals and twice their product integral. -/
theorem MemLp.integral_add_sq {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, (f x + g x) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) + 2 * ∫ x, f x * g x ∂μ := by
  have hsum : Integrable (fun x ↦ f x ^ 2 + g x ^ 2) μ :=
    hf.integrable_sq.add hg.integrable_sq
  have hprod : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  simp_rw [add_sq', mul_assoc]
  rw [integral_add hsum (hprod.const_mul 2),
    integral_add hf.integrable_sq hg.integrable_sq, integral_const_mul]

/-- The pointwise inner product of two square-integrable functions is integrable. -/
theorem MemLp.integrable_inner {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_𝕜) μ :=
  hf.integrable_inner_of_holderConjugate hg

/-- The quadratic form of a matrix on a square-integrable Euclidean-valued function is
integrable. -/
theorem MemLp.integrable_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : α → EuclideanSpace 𝕜 ι} (hf : MemLp f 2 μ) (B : Matrix ι ι 𝕜) :
    Integrable (fun x ↦ ⟪B.toEuclideanLin (f x), f x⟫_𝕜) μ :=
  (hf.continuousLinearMap_comp (LinearMap.toContinuousLinearMap B.toEuclideanLin)).integrable_inner
    hf

/-- The weighted squared norm `V² ‖g‖²` of a square-integrable function `g` against an
essentially bounded measurable weight `V` is integrable. -/
theorem MemLp.integrable_sq_mul_norm_sq {F : Type*} [NormedAddCommGroup F] {g : α → F}
    (hg : MemLp g 2 μ) {V : α → ℝ} (hV : AEStronglyMeasurable V μ) {C : ℝ}
    (hVC : ∀ᵐ x ∂μ, V x ^ 2 ≤ C) :
    Integrable (fun x ↦ V x ^ 2 * ‖g x‖ ^ 2) μ :=
  hg.norm.integrable_sq.bdd_mul (hV.pow 2)
    (hVC.mono fun _ hx ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx)

/-- The `Lᵖ` seminorm of the pairing `x ↦ ⟪f x, c⟫` of a function `f` with a constant vector `c`
is at most `‖c‖ₑ` times that of `f`. -/
theorem eLpNorm_inner_const_le (f : α → E) (c : E) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ⟪f x, c⟫_𝕜) p μ ≤ ‖c‖ₑ * eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := ‖c‖₊) (hf.inner aestronglyMeasurable_const)
      (.of_forall fun x ↦ (eNorm_inner_le_eNorm _ _).trans_eq (mul_comm _ _)) p
  obtain rfl | hc := eq_or_ne c 0
  · simp
  simp [eLpNorm_of_not_aestronglyMeasurable hf, hc]

/-- For `f ∈ Lᵖ`, the real `Lᵖ` norm of the pairing `x ↦ ⟪f x, c⟫` with a constant vector `c` is
at most `‖c‖` times that of `f`. -/
theorem MemLp.toReal_eLpNorm_inner_const_le {f : α → E} (hf : MemLp f p μ) (c : E) :
    (eLpNorm (fun x ↦ ⟪f x, c⟫_𝕜) p μ).toReal ≤ ‖c‖ * (eLpNorm f p μ).toReal := by
  simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_inner_const_le f c p)

/-- The squared norm `‖u‖²` of an element of `L²` is integrable. -/
theorem Lp.integrable_sq_norm {F : Type*} [NormedAddCommGroup F] (u : Lp F 2 μ) :
    Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
  (Lp.memLp u).norm.integrable_sq

/-- The `L²` seminorm of `V • g` for a real weight `V` is the square root of
`∫⁻ V² ‖g‖²`. -/
theorem _root_.TauCeti.eLpNorm_two_smul_eq_lintegral_ofReal_rpow {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : α → ℝ} {g : α → F}
    (hVg : AEStronglyMeasurable (fun x ↦ V x • g x) μ) :
    eLpNorm (fun x ↦ V x • g x) 2 μ =
      (∫⁻ x, ENNReal.ofReal (V x ^ 2 * ‖g x‖ ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hVg,
    ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, norm_smul,
    Real.norm_eq_abs, Real.rpow_two, mul_pow, sq_abs]

/-- **A weighted `L²` bound from a weighted integral bound.** If `g ∈ L²` and
`∫⁻ V² ‖g‖² ≤ K ∫ ‖g‖²`, then `‖V • g‖₂ ≤ √K ‖g‖₂`. -/
theorem MemLp.eLpNorm_two_smul_le_of_lintegral_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : α → F} (hg : MemLp g 2 μ) {V : α → ℝ}
    (hVg : AEStronglyMeasurable (fun x ↦ V x • g x) μ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∫⁻ x, ENNReal.ofReal (V x ^ 2 * ‖g x‖ ^ 2) ∂μ ≤ ENNReal.ofReal (K * ∫ x, ‖g x‖ ^ 2 ∂μ)) :
    eLpNorm (fun x ↦ V x • g x) 2 μ ≤ ENNReal.ofReal √K * eLpNorm g 2 μ := by
  rw [TauCeti.eLpNorm_two_smul_eq_lintegral_ofReal_rpow hVg]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [hg.eLpNorm_two_eq_ofReal_sqrt_integral,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hK, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- **Changing a weight to a comparable one in a weighted `L²` bound.** If the real weights `w`
and `W` satisfy `w² ≤ E W²` and `W² ≤ E w²`, a bound `∫⁻ W² ‖y‖² ≤ K₀ ∫⁻ W² ‖f‖²` gives
`‖w • y‖₂ ≤ √(E² K₀) ‖w • f‖₂`, where either side may be infinite. -/
theorem _root_.TauCeti.eLpNorm_two_smul_le_of_lintegral_le_of_sq_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w W : α → ℝ} (hw : AEStronglyMeasurable w μ)
    {E K₀ : ℝ} (hE : 0 ≤ E) (hK₀ : 0 ≤ K₀) (hwW : ∀ x, w x ^ 2 ≤ E * W x ^ 2)
    (hWw : ∀ x, W x ^ 2 ≤ E * w x ^ 2) {f y : α → F} (hf : AEStronglyMeasurable f μ)
    (hy : AEStronglyMeasurable y μ)
    (h : ∫⁻ x, ENNReal.ofReal (W x ^ 2 * ‖y x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal K₀ * ∫⁻ x, ENNReal.ofReal (W x ^ 2 * ‖f x‖ ^ 2) ∂μ) :
    eLpNorm (fun x ↦ w x • y x) 2 μ ≤
      Real.toNNReal √(E * E * K₀) * eLpNorm (fun x ↦ w x • f x) 2 μ := by
  have hcmp {u v : α → ℝ} (huv : ∀ x, u x ^ 2 ≤ E * v x ^ 2) (g : α → F) :
      ∫⁻ x, ENNReal.ofReal (u x ^ 2 * ‖g x‖ ^ 2) ∂μ ≤
        ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (v x ^ 2 * ‖g x‖ ^ 2) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul hE, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (huv x) (sq_nonneg _))
  -- Convert to `L²` norms.
  rw [TauCeti.eLpNorm_two_smul_eq_lintegral_ofReal_rpow (hw.smul hy),
    TauCeti.eLpNorm_two_smul_eq_lintegral_ofReal_rpow (hw.smul hf)]
  have hK : (Real.toNNReal √(E * E * K₀) : ℝ≥0∞) = ENNReal.ofReal (E * E * K₀) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rw [hK, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  gcongr
  calc ∫⁻ x, ENNReal.ofReal (w x ^ 2 * ‖y x‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal E * (ENNReal.ofReal K₀ *
          (ENNReal.ofReal E * ∫⁻ x, ENNReal.ofReal (w x ^ 2 * ‖f x‖ ^ 2) ∂μ)) :=
        (hcmp hwW y).trans (by gcongr; exact h.trans (by gcongr; exact hcmp hWw f))
    _ = ENNReal.ofReal (E * E * K₀) * ∫⁻ x, ENNReal.ofReal (w x ^ 2 * ‖f x‖ ^ 2) ∂μ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hE]
        ring

/-- A counting-measure L² function orthogonal to every singleton-supported vector is zero.
No countability of the underlying measurable space is needed. -/
theorem Lp.eq_zero_of_inner_indicatorConstLp_singleton [MeasurableSingletonClass α]
    (f : Lp E 2 (Measure.count : Measure α))
    (h : ∀ (i : α) (v : E),
      ⟪indicatorConstLp 2 (measurableSet_singleton i) (by simp) v, f⟫_𝕜 = 0) : f = 0 := by
  have hf (i : α) : f i = 0 := by
    refine ext_inner_left 𝕜 fun v => ?_
    have hi := h i v
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, integral_singleton] at hi
    simpa only [count_real_singleton, one_smul, inner_zero_right] using hi
  have hf' : f =ᵐ[Measure.count] fun _ => 0 := Filter.Eventually.of_forall hf
  exact Lp.ext (hf'.trans (Lp.coeFn_zero E 2 Measure.count).symm)

/-- On a compact space with a finite measure, the L² inner product of an L² function `f` with a
continuous function `g` is the integral of their pointwise inner product. -/
theorem L2.inner_toLp_continuousMap [TopologicalSpace α] [BorelSpace α] [CompactSpace α]
    [IsFiniteMeasure μ] (f : Lp 𝕜 2 μ) (g : C(α, 𝕜)) :
    ⟪f, ContinuousMap.toLp 2 μ 𝕜 g⟫_𝕜 = ∫ x, g x * conj (f x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ g] with x hx
  rw [hx, RCLike.inner_apply]

/-- **`L²` of a nonempty open set is infinite-dimensional.** For an open-positive, locally finite
measure on a nontrivial real normed space, `L²` of its restriction to a nonempty open set `U` is
not finite-dimensional. The witnesses are indicators of disjoint concentric annuli in a small
ball inside `U`. -/
theorem L2.not_finiteDimensional_restrict_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) : ¬ FiniteDimensional 𝕜 (Lp 𝕜 2 (μ.restrict U)) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hxV, hV⟩ := μ.finiteAt_nhds x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds hx) hxV)
  -- The annuli `ball x (r / (k + 1)) \ closedBall x (r / (k + 2))` are open, nonempty, disjoint.
  set A : ℕ → Set E := fun k ↦ Metric.ball x (r / (k + 1)) \ Metric.closedBall x (r / (k + 2))
  have hAU (k : ℕ) : A k ⊆ U ∩ V := fun y hy ↦ hrU (Metric.ball_subset_ball
    (div_le_self hr.le (by linarith [k.cast_nonneg (α := ℝ)])) hy.1)
  have hAopen (k : ℕ) : IsOpen (A k) := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hAne (k : ℕ) : (A k).Nonempty := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨v, hv⟩ := exists_norm_eq E (by positivity : 0 ≤ (r / (k + 1) + r / (k + 2)) / 2)
    refine ⟨x + v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
      linarith [div_lt_div_of_pos_left hr hk (by linarith : (k : ℝ) + 1 < k + 2)]
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv, not_le]
      linarith [div_lt_div_of_pos_left hr hk (by linarith : (k : ℝ) + 1 < k + 2)]
  refine TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint (fun k ↦ (hAopen k).measurableSet)
    (fun k ↦ ?_) (fun k ↦ ?_) ?_
  · rw [Measure.restrict_apply (hAopen k).measurableSet]
    exact ((measure_mono (Set.inter_subset_left.trans fun y hy ↦ (hAU k hy).2)).trans_lt hV).ne
  · rw [Measure.restrict_apply (hAopen k).measurableSet,
      Set.inter_eq_left.2 fun y hy ↦ (hAU k hy).1]
    exact ((hAopen k).measure_pos μ (hAne k)).ne'
  · intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
    refine Set.disjoint_left.2 fun y hyj hyk ↦ hyj.2 (Metric.ball_subset_closedBall ?_)
    refine Metric.ball_subset_ball ?_ hyk.1
    have hjk' : (j : ℝ) + 2 ≤ k + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
    exact div_le_div_of_nonneg_left hr.le (by positivity) hjk'

/-- For a complex inner product space `F` with its induced real structure, the real inner product
on `L²(α, F)` is the real part of the complex one. -/
theorem L2.real_inner_eq_re_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f g : Lp F 2 μ) :
    letI : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    inner ℝ f g = Complex.re (inner ℂ f g) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  rw [L2.inner_def, L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) f g)

/-- For complex inner product spaces `F` and `G` with their induced real structures, the adjoint
of a complex-linear operator `L²(α, F) → L²(β, G)` regarded as a real-linear one is its complex
adjoint regarded as a real-linear operator. -/
theorem L2.adjoint_restrictScalars {β F G : Type*} [MeasurableSpace β] {ν : Measure β}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (T : Lp F 2 μ →L[ℂ] Lp G 2 ν) :
    letI : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    letI : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
    ContinuousLinearMap.adjoint (T.restrictScalars ℝ) =
      (ContinuousLinearMap.adjoint T).restrictScalars ℝ := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  let : InnerProductSpace ℝ G := InnerProductSpace.complexToReal
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.real_inner_eq_re_inner, L2.real_inner_eq_re_inner,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.adjoint_inner_left]

/-- Evaluating coordinate `i` of an `L²(α, ℓ²(G))` function is adjoint to placing an
`L²(α, G i)` function in coordinate `i`. -/
theorem L2.inner_evalCLM_compLpL {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)] (i : ι)
    (g : Lp (lp G 2) 2 μ) (u : Lp (G i) 2 μ) :
    ⟪(lp.evalCLM 𝕜 G 2 i).compLpL 2 μ g, u⟫_𝕜 =
      ⟪g, (lp.singleContinuousLinearMap 𝕜 G 2 i).compLpL 2 μ u⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(lp.evalCLM 𝕜 G 2 i).coeFn_compLpL g,
    (lp.singleContinuousLinearMap 𝕜 G 2 i).coeFn_compLpL u] with x h₁ h₂
  rw [h₁, h₂, lp.singleContinuousLinearMap_apply, lp.inner_single_right]
  rfl

/-- The L² inner product of an L² function `f` with the class of a square-integrable function
`g` is the integral of their pointwise inner product. -/
theorem L2.inner_toLp (f : Lp E 2 μ) {g : α → E} (hg : MemLp g 2 μ) :
    ⟪f, hg.toLp g⟫_𝕜 = ∫ x, ⟪f x, g x⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- The L² inner product of the class of a square-integrable function `g` with an L² function `f`
that is almost everywhere equal to `w` is the integral of `⟪g x, w x⟫`. -/
theorem L2.toLp_inner_of_ae_eq {g : α → E} (hg : MemLp g 2 μ) {f : Lp E 2 μ} {w : α → E}
    (hfw : f =ᵐ[μ] w) : ⟪hg.toLp g, f⟫_𝕜 = ∫ x, ⟪g x, w x⟫_𝕜 ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, hfw] with x hx hx'
  rw [hx, hx']

/-- Let `w` represent the `L²` function `v`, and let `φ` be a square-integrable function whose
`L²` class is orthogonal to `v`. Then `∫ ⟪φ, w⟫ = 0`. The orthogonality is assumed for every `L²`
function `c` represented by `φ`, which is the form given by membership of `c` in a set of `L²`
functions described by representatives. -/
theorem L2.integral_inner_eq_zero_of_forall_ae_eq {v : Lp E 2 μ} {φ w : α → E} (hvw : v =ᵐ[μ] w)
    (hφ : MemLp φ 2 μ) (h : ∀ c : Lp E 2 μ, c =ᵐ[μ] φ → ⟪c, v⟫_𝕜 = 0) :
    ∫ x, ⟪φ x, w x⟫_𝕜 ∂μ = 0 :=
  (L2.toLp_inner_of_ae_eq hφ hvw).symm.trans (h _ hφ.coeFn_toLp)

/-- The L² inner product of `u₁` and `u₂` is bounded by the `L¹` seminorm of any function `g`
dominating almost everywhere the product `‖f₁‖ ‖f₂‖` of the norms of their representatives. -/
theorem L2.enorm_inner_le_eLpNorm_of_ae_le {u₁ u₂ : Lp E 2 μ} {f₁ f₂ : α → E} {g : α → ℝ}
    (h₁ : u₁ =ᵐ[μ] f₁) (h₂ : u₂ =ᵐ[μ] f₂) (hgm : AEStronglyMeasurable g μ)
    (hg : ∀ᵐ x ∂μ, ‖f₁ x‖ * ‖f₂ x‖ ≤ g x) :
    ‖⟪u₁, u₂⟫_𝕜‖ₑ ≤ eLpNorm g 1 μ := by
  rw [L2.inner_def, eLpNorm_one_eq_lintegral_eNorm hgm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [h₁, h₂, hg] with x hx₁ hx₂ hx
  rw [hx₁, hx₂, eNorm_le_iff_norm_le]
  exact (norm_inner_le_norm _ _).trans (hx.trans (le_abs_self _))

/-- **The imaginary part of an `L²` pairing near a real one.** Let `a, b ∈ L²` and let `c`, `d` be
functions with `⟪c(x), d(x)⟫` real almost everywhere. Then

`|Im ⟪a, b⟫| ≤ ‖a - c‖_r ‖b‖_{r'} + ‖c‖_r ‖b - d‖_{r'}`

for Hölder conjugate exponents `r` and `r'`. The seminorms on the right may be infinite. -/
theorem L2.enorm_im_inner_le_of_ae_im_inner_eq_zero {r r' : ℝ≥0∞} [r.HolderTriple r' 1]
    (a b : Lp E 2 μ) {c d : α → E} (hc : AEStronglyMeasurable c μ)
    (hd : AEStronglyMeasurable d μ) (hcd : ∀ᵐ x ∂μ, RCLike.im ⟪c x, d x⟫_𝕜 = 0) :
    ‖RCLike.im ⟪a, b⟫_𝕜‖ₑ ≤
      eLpNorm (⇑a - c) r μ * eLpNorm b r' μ + eLpNorm c r μ * eLpNorm (⇑b - d) r' μ := by
  have ha := Lp.aestronglyMeasurable a
  have hb := Lp.aestronglyMeasurable b
  -- Pointwise, `⟪a, b⟫ = ⟪a - c, b⟫ + ⟪c, b - d⟫ + ⟪c, d⟫`, and the last term is real.
  have hpt {a b c d : E} (hcd : RCLike.im ⟪c, d⟫_𝕜 = 0) :
      ‖RCLike.im ⟪a, b⟫_𝕜‖ₑ ≤ ‖a - c‖ₑ * ‖b‖ₑ + ‖c‖ₑ * ‖b - d‖ₑ := by
    have hsplit : RCLike.im ⟪a, b⟫_𝕜 = RCLike.im (⟪a - c, b⟫_𝕜 + ⟪c, b - d⟫_𝕜) := by
      simp [inner_sub_left, inner_sub_right, hcd]
    rw [hsplit]
    exact (eNorm_le_iff_norm_le.2 (RCLike.norm_im_le_norm _)).trans ((eNorm_add_le _ _).trans
      (add_le_add (eNorm_inner_le_eNorm _ _) (eNorm_inner_le_eNorm _ _)))
  rw [L2.inner_def, ← integral_im (L2.integrable_inner a b)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ x, ‖RCLike.im ⟪a x, b x⟫_𝕜‖ₑ ∂μ
      ≤ ∫⁻ x, ‖(⇑a - c) x‖ₑ * ‖b x‖ₑ + ‖c x‖ₑ * ‖(⇑b - d) x‖ₑ ∂μ :=
        lintegral_mono_ae (hcd.mono fun x hx ↦ hpt hx)
    _ = (∫⁻ x, ‖(⇑a - c) x‖ₑ * ‖b x‖ₑ ∂μ) + ∫⁻ x, ‖c x‖ₑ * ‖(⇑b - d) x‖ₑ ∂μ :=
        lintegral_add_left' ((ha.sub hc).eNorm.mul hb.eNorm) _
    _ ≤ _ := add_le_add (TauCeti.lintegral_enorm_mul_enorm_le (ha.sub hc) hb)
        (TauCeti.lintegral_enorm_mul_enorm_le hc (hb.sub hd))

/-- For a square-integrable real function `h`, integration against `h` is Lipschitz on
`Lp ℝ 2 μ`, with constant the `L²` norm of `h`: it is the inner product with `h`. -/
theorem MemLp.lipschitzWith_integral_mul {h : α → ℝ} (hh : MemLp h 2 μ) :
    LipschitzWith (eLpNorm h 2 μ).toNNReal fun F : Lp ℝ 2 μ ↦ ∫ x, F x * h x ∂μ := by
  convert (innerSL ℝ (hh.toLp h)).lipschitzWith using 1
  · ext
    simp [innerSL_apply_norm, ENNReal.coe_toNNReal_eq_toReal]
  · ext F
    simp [L2.toLp_inner_of_ae_eq hh (Filter.EventuallyEq.refl _ (F : α → ℝ)), mul_comm]

/-- On a finite measure space, the L² inner product of the constant class `c` with an L² function
`f` is the inner product of `c` with `∫ f`. -/
@[simp]
theorem L2.inner_const_left [IsFiniteMeasure μ] [CompleteSpace E] [NormedSpace ℝ E] (c : E)
    (f : Lp E 2 μ) : ⟪Lp.const 2 μ c, f⟫_𝕜 = ⟪c, ∫ x, f x ∂μ⟫_𝕜 := by
  rw [← indicatorConstLp_univ, L2.inner_indicatorConstLp_eq_inner_setIntegral, setIntegral_univ]

/-- On a finite measure space, the L² inner product of an L² function `f` with the constant class
`c` is the inner product of `∫ f` with `c`. -/
@[simp]
theorem L2.inner_const_right [IsFiniteMeasure μ] [CompleteSpace E] [NormedSpace ℝ E] (c : E)
    (f : Lp E 2 μ) : ⟪f, Lp.const 2 μ c⟫_𝕜 = ⟪∫ x, f x ∂μ, c⟫_𝕜 := by
  rw [← inner_conj_symm, L2.inner_const_left, inner_conj_symm]

/-- The pointwise inner product of the zero class of `Lᵖ` with any function integrates to zero. -/
theorem Lp.integral_inner_coeFn_zero_left {p : ℝ≥0∞} (g : α → E) :
    ∫ x, ⟪(0 : Lp E p μ) x, g x⟫_𝕜 ∂μ = 0 := by
  rw [integral_congr_ae ((Lp.coeFn_zero E p μ).mono fun x hx ↦ by
    rw [hx, Pi.zero_apply, inner_zero_left]), integral_zero]

/-- On a finite measure space, the `L²` inner product of the constant function `1` with a scalar
`L²` function `f` is its integral. -/
theorem L2.inner_const_one [IsFiniteMeasure μ] (f : Lp 𝕜 2 μ) :
    ⟪Lp.const 2 μ (1 : 𝕜), f⟫_𝕜 = ∫ x, f x ∂μ := by
  rw [L2.inner_const_left]
  simp

/-- Composition with a measure-preserving map preserves the `L²` inner product. -/
@[simp]
theorem Lp.inner_compMeasurePreserving {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) (u v : Lp E 2 ν) :
    ⟪Lp.compMeasurePreserving f hf u, Lp.compMeasurePreserving f hf v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  simpa only [Lp.compMeasurePreservingₗᵢ_apply] using
    (Lp.compMeasurePreservingₗᵢ 𝕜 f hf).inner_map_map u v

/-- An L² function orthogonal to every L² function vanishing outside a measurable set `A`
vanishes almost everywhere on `A`: it is orthogonal to its own restriction to `A`. -/
theorem L2.ae_restrict_eq_zero_of_forall_inner_eq_zero {A : Set α} (hA : MeasurableSet A)
    (f : Lp E 2 μ) (h : ∀ φ : Lp E 2 μ, (∀ᵐ x ∂μ, x ∉ A → φ x = 0) → ⟪φ, f⟫_𝕜 = 0) :
    f =ᵐ[μ.restrict A] 0 := by
  have hmem : MemLp (A.indicator f) 2 μ := (Lp.memLp f).indicator hA.nullMeasurableSet
  have hφ : ∀ᵐ x ∂μ, x ∉ A → hmem.toLp (A.indicator f) x = 0 := by
    filter_upwards [hmem.coeFn_toLp] with x hx hxA
    rw [hx, Set.indicator_of_notMem hxA]
  -- The restriction of `f` to `A` is orthogonal to `f`, hence to itself.
  have hself : ⟪hmem.toLp (A.indicator f), hmem.toLp (A.indicator f)⟫_𝕜 = 0 := by
    rw [← h _ hφ, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxA : x ∈ A <;> simp [hxA]
  have h0 := hmem.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 (inner_self_eq_zero.1 hself))
  rw [Filter.EventuallyEq, ae_restrict_iff' hA]
  filter_upwards [h0] with x hx hxA
  rwa [Set.indicator_of_mem hxA] at hx

open Filter in
/-- **The squared `L²` norm of a truncation is differentiable**: on real `L²`, for a level
`k ≥ 0`, the map `g ↦ ‖(g - k)⁺‖²` has derivative `h ↦ 2 ⟪(f - k)⁺, h⟫` at `f`. -/
theorem Lp.hasFDerivAt_norm_posPartAbove_sq {k : ℝ} (hk : 0 ≤ k) (f : Lp ℝ 2 μ) :
    HasFDerivAt (fun g : Lp ℝ 2 μ ↦ ‖Lp.posPartAbove hk g‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (Lp.posPartAbove hk f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)
  -- The remainder is the integral of the pointwise remainder `φ` of `x ↦ ((x - k)⁺)²`, which lies
  -- between `0` and `h²` since `x ↦ (x⁺)²` is convex with `2`-Lipschitz derivative `2 x⁺`.
  set φ : α → ℝ := fun x ↦
    max (f x - k + h x) 0 ^ 2 - max (f x - k) 0 ^ 2 - 2 * max (f x - k) 0 * h x
  have i₁ := L2.integrable_inner (𝕜 := ℝ) (Lp.posPartAbove hk (f + h))
    (Lp.posPartAbove hk (f + h))
  have i₂ := L2.integrable_inner (𝕜 := ℝ) (Lp.posPartAbove hk f) (Lp.posPartAbove hk f)
  have i₃ := (L2.integrable_inner (𝕜 := ℝ) (Lp.posPartAbove hk f) h).const_mul 2
  have i₁₂ : Integrable (fun x ↦ ⟪Lp.posPartAbove hk (f + h) x, Lp.posPartAbove hk (f + h) x⟫_ℝ -
      ⟪Lp.posPartAbove hk f x, Lp.posPartAbove hk f x⟫_ℝ) μ := i₁.sub i₂
  have hφeq : (fun x ↦ ⟪Lp.posPartAbove hk (f + h) x, Lp.posPartAbove hk (f + h) x⟫_ℝ -
      ⟪Lp.posPartAbove hk f x, Lp.posPartAbove hk f x⟫_ℝ -
        2 * ⟪Lp.posPartAbove hk f x, h x⟫_ℝ) =ᵐ[μ] φ := by
    filter_upwards [Lp.coeFn_posPartAbove hk (f + h), Lp.coeFn_posPartAbove hk f,
      Lp.coeFn_add f h] with x h₁ h₂ h₃
    simp only [φ, h₁, h₂, h₃, Pi.add_apply, RCLike.inner_apply, conj_trivial, add_sub_right_comm]
    ring
  have hrem : ‖Lp.posPartAbove hk (f + h)‖ ^ 2 - ‖Lp.posPartAbove hk f‖ ^ 2 -
      ((2 : ℝ) • innerSL ℝ (Lp.posPartAbove hk f)) h = ∫ x, φ x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, smul_apply,
      innerSL_apply_apply, smul_eq_mul, L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_const_mul, ← integral_sub i₁ i₂, ← integral_sub i₁₂ i₃]
    exact integral_congr_ae hφeq
  -- Pointwise `0 ≤ φ ≤ h²`, so `0 ≤ ∫ φ ≤ ‖h‖²`.
  have hφ : ∀ᵐ x ∂μ, 0 ≤ φ x ∧ φ x ≤ h x * h x := Eventually.of_forall fun x ↦ by
    simpa only [φ, ← sq] using TauCeti.max_add_sq_sub_bounds (f x - k) (h x)
  have hh : ‖h‖ ^ 2 = ∫ x, h x * h x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  rw [hrem, one_mul, norm_pow, norm_norm, Real.norm_of_nonneg
    (integral_nonneg_of_ae (hφ.mono fun x hx ↦ hx.1)), hh]
  exact integral_mono_ae ((i₁₂.sub i₃).congr hφeq)
    (by simpa only [RCLike.inner_apply, conj_trivial] using L2.integrable_inner (𝕜 := ℝ) h h)
    (hφ.mono fun x hx ↦ hx.2)

/-- **The squared `L²` norm of the positive part is differentiable**: on real `L²`, the map
`g ↦ ‖g⁺‖²` has derivative `k ↦ 2 ⟪f⁺, k⟫` at `f`. -/
theorem Lp.hasFDerivAt_norm_posPart_sq (f : Lp ℝ 2 μ) :
    HasFDerivAt (fun g : Lp ℝ 2 μ ↦ ‖Lp.posPart g‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (Lp.posPart f)) f := by
  simpa only [Lp.posPartAbove_zero] using Lp.hasFDerivAt_norm_posPartAbove_sq le_rfl f

end MeasureTheory

namespace TauCeti

open MeasureTheory Finset

/-- The second moment of a finite sum of pairwise orthogonal random vectors is the sum
of their second moments. Only integrability of the pairwise inner products is required. -/
theorem integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : ι → Ω → E} {s : Finset ι}
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) μ)
    (horth : Set.Pairwise ↑s fun i j ↦ (∫ ω, ⟪X i ω, X j ω⟫_ℝ ∂μ) = 0) :
    (∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  rw [integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint i hi j hj]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hint i hi j hj]
  exact sum_eq_single_of_mem i hi fun j hj hji ↦ horth hi hj hji.symm

/-- The second moment of a finite sum of square-integrable real functions with vanishing
pairwise product integrals is the sum of their second moments. No independence or centering
assumption is required. -/
theorem integral_sq_sum_of_pairwise_integral_mul_eq_zero
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (horth : Set.Pairwise ↑s fun i j ↦ (∫ ω, X i ω * X j ω ∂μ) = 0) :
    (∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
      (fun i hi j hj ↦ (hX i hi).integrable_inner (hX j hj))
      (by simpa only [Real.inner_apply] using horth)

/-- **Moving a term of a weak equation to the right-hand side.** If the pairings of `y` with `p`
and with `p₀` differ pointwise by `⟪w, η⟫`, then `∫ ⟪y, p⟫ = ∫ ⟪g, η⟫` gives
`∫ ⟪y, p₀⟫ = ∫ ⟪g - w, η⟫`, as soon as `⟪y, p₀⟫`, `⟪g, η⟫` and `⟪w, η⟫` are integrable. In a weak
formulation `p` and `p₀` are the formal adjoints of two operators applied to a test function `η`,
and `w` is the difference of the operators applied to the weak solution `y`. -/
theorem integral_inner_eq_integral_inner_sub_of_inner_eq_add
    {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {y p p₀ g w η : α → E}
    (hp : ∀ x, ⟪y x, p x⟫_𝕜 = ⟪y x, p₀ x⟫_𝕜 + ⟪w x, η x⟫_𝕜)
    (hp₀ : Integrable (fun x ↦ ⟪y x, p₀ x⟫_𝕜) μ) (hg : Integrable (fun x ↦ ⟪g x, η x⟫_𝕜) μ)
    (hw : Integrable (fun x ↦ ⟪w x, η x⟫_𝕜) μ)
    (hweak : ∫ x, ⟪y x, p x⟫_𝕜 ∂μ = ∫ x, ⟪g x, η x⟫_𝕜 ∂μ) :
    ∫ x, ⟪y x, p₀ x⟫_𝕜 ∂μ = ∫ x, ⟪g x - w x, η x⟫_𝕜 ∂μ := by
  simp_rw [inner_sub_left]
  rw [integral_sub hg hw, ← hweak]
  simp_rw [hp]
  rw [integral_add hp₀ hw]
  ring

/-- **Bounding a weighted inner product pointwise.** If `‖b‖ ≤ w`, then
`|⟪b, g⟫ f| ≤ w ‖g‖ |f|`. -/
theorem norm_inner_mul_le_of_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : E} {w : ℝ} (hb : ‖b‖ ≤ w) (g : E) (f : ℝ) :
    ‖⟪b, g⟫_ℝ * f‖ ≤ w * (‖g‖ * ‖f‖) := by
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)

/-- **Bounding an integrated inner product.** If `‖b‖ ≤ w` almost everywhere, then minus the
pairing `∫ ⟪b, g⟫ f` of vector fields `b` and `g` weighted by a function `f` is at most
`∫ w ‖g‖ |f|`. In a weak formulation, `b` is a drift and this bounds the drift term. -/
theorem neg_integral_inner_mul_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b g : α → E} {f w : α → ℝ}
    (hint : Integrable (fun x ↦ w x * (‖g x‖ * ‖f x‖)) μ) (hb : ∀ᵐ x ∂μ, ‖b x‖ ≤ w x) :
    -∫ x, ⟪b x, g x⟫_ℝ * f x ∂μ ≤ ∫ x, w x * (‖g x‖ * ‖f x‖) ∂μ := by
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hint
    (hb.mono fun x hx ↦ norm_inner_mul_le_of_norm_le hx (g x) (f x))

/-- **Bounding a quadratic form by an essentially bounded operator field.** If `W` is square
integrable and the operator field `A` is essentially bounded, then
`|∫ ⟪W, A W⟫| ≤ ‖A‖_∞ ∫ ‖W‖²`. With `A = ∇U` this bounds the stretching term `∫ ⟪W, (W·∇)U⟫`
of an `L²` energy estimate for a difference of velocity fields. -/
theorem abs_integral_inner_apply_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : α → E →L[ℝ] E} {W : α → E}
    (hW : MemLp W 2 μ) (hA : MemLp A ∞ μ) :
    |∫ x, ⟪W x, A x (W x)⟫_ℝ ∂μ| ≤ lpNorm A ∞ μ * ∫ x, ‖W x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hW.integrable_norm_pow two_ne_zero).const_mul _) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hA] with x hx
  calc ‖⟪W x, A x (W x)⟫_ℝ‖ ≤ ‖W x‖ * (lpNorm A ∞ μ * ‖W x‖) :=
      (norm_inner_le_norm _ _).trans <| by
        gcongr
        exact ((A x).le_opNorm _).trans (by gcongr)
    _ = lpNorm A ∞ μ * ‖W x‖ ^ 2 := by ring

end TauCeti

section IntegralInner

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E]

/-- Integration commutes with the inner product against a fixed vector in the right slot:
`∫ ⟪f x, c⟫ = ⟪∫ f, c⟫`. This is `integral_inner` with the integrand in the left slot. -/
theorem integral_inner_left {f : α → E} (hf : Integrable f μ) (c : E) :
    ∫ x, ⟪f x, c⟫_𝕜 ∂μ = ⟪∫ x, f x ∂μ, c⟫_𝕜 := by
  simpa only [innerSLFlip_apply_apply] using
    (innerSLFlip 𝕜 c).integral_comp_commSL RCLike.conj_smul hf

omit [CompleteSpace E] [NormedSpace ℝ E] in
/-- Conjugate symmetry of the pairing `∫ ⟪f, g⟫` of two functions:
`conj (∫ ⟪g, f⟫) = ∫ ⟪f, g⟫`. No integrability is needed, since conjugation commutes with the
integral (`integral_conj`). -/
theorem integral_inner_conj_symm (f g : α → E) :
    conj (∫ x, ⟪g x, f x⟫_𝕜 ∂μ) = ∫ x, ⟪f x, g x⟫_𝕜 ∂μ := by
  simp_rw [← integral_conj, inner_conj_symm]

/-- The Hilbert space adjoint commutes with the integral of an operator-valued function:
`∫ (f x)† = (∫ f)†`, the counterpart of Mathlib's `integral_conj`. No integrability is needed,
since the adjoint is a real-linear isometric equivalence. -/
theorem ContinuousLinearMap.integral_adjoint {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] (f : α → V →L[ℂ] W) :
    ∫ x, ContinuousLinearMap.adjoint (f x) ∂μ = ContinuousLinearMap.adjoint (∫ x, f x ∂μ) :=
  (IsometryEquiv.toRealLinearIsometryEquivOfMapZero
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := V) (F := W)).toIsometryEquiv
    (by simp)).toContinuousLinearEquiv.integral_comp_comm f

end IntegralInner

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- Indicators of a countably spanning generating π-system of finite-measure sets have
dense real linear span in L². -/
theorem topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    {X : Type*} {m : MeasurableSpace X} {μ : Measure X}
    {S : Set (Set X)} (hgen : m = MeasurableSpace.generateFrom S)
    (hpi : IsPiSystem S) (hcover : IsCountablySpanning S) (hfin : ∀ s ∈ S, μ s ≠ ∞) :
    (Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ (s : Set X) (hs : s ∈ S),
      g = indicatorConstLp 2 (hgen ▸ MeasurableSpace.measurableSet_generateFrom hs)
        (hfin s hs) 1}).topologicalClosure = ⊤ := by
  obtain ⟨v, hv, hspan⟩ := hcover
  have hD : (Submodule.span ℝ ({1} : Set ℝ)).topologicalClosure = ⊤ := by
    rw [(Submodule.span_singleton_eq_top_iff ℝ (1 : ℝ)).2 fun v ↦ ⟨v, mul_one v⟩]
    exact top_unique (Submodule.le_topologicalClosure _)
  refine top_unique ((hpi.topologicalClosure_span_indicatorConstLp_eq_top hgen
    ⟨v, hv, fun n ↦ (hfin _ (hv n)).lt_top, hspan⟩ (by norm_num) hD).symm.trans_le
    (Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)))
  rintro _ ⟨s, hs, -, -, c, rfl, rfl⟩
  exact Submodule.subset_span ⟨s, hs, rfl⟩

/-- Initial-interval indicators have dense real linear span in `L²` for a Borel measure
finite on initial intervals of a second-countable linearly ordered space. -/
theorem topologicalClosure_span_indicatorConstLp_Iic_eq_top
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [SecondCountableTopology α]
    [LinearOrder α] [OrderTopology α] [BorelSpace α] {μ : Measure α}
    (hμ : ∀ a, μ (Set.Iic a) ≠ ∞) :
    (Submodule.span ℝ (Set.range fun a : α ↦
      indicatorConstLp (μ := μ) 2 measurableSet_Iic (hμ a) (1 : ℝ))).topologicalClosure = ⊤ := by
  classical
  cases isEmpty_or_nonempty α
  · apply top_unique
    intro f _
    have hf : f = 0 := Lp.ext (Filter.Eventually.of_forall (fun a ↦ isEmptyElim a))
    rw [hf]
    exact Submodule.zero_mem _
  have hgen : ‹MeasurableSpace α› =
      MeasurableSpace.generateFrom (Set.range Set.Iic) :=
    (BorelSpace.measurable_eq (X := α)).trans (borel_eq_generateFrom_Iic α)
  have hcover : IsCountablySpanning (Set.range (Set.Iic : α → Set α)) := by
    obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (Filter.atTop : Filter α)
    refine ⟨fun n ↦ Set.Iic (u n), fun n ↦ Set.mem_range_self _, ?_⟩
    ext a
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact (hu.eventually (Filter.eventually_ge_atTop a)).exists
  have hfin : ∀ s ∈ Set.range Set.Iic, μ s ≠ ∞ := by
    rintro _ ⟨a, rfl⟩
    exact hμ a
  have hdense := topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen isPiSystem_Iic hcover hfin
  have hset : {g : Lp ℝ 2 μ | ∃ (s : Set α) (hs : s ∈ Set.range Set.Iic),
      g = indicatorConstLp 2 (hgen ▸ MeasurableSpace.measurableSet_generateFrom hs)
        (hfin s hs) 1} = Set.range (fun a : α ↦
        indicatorConstLp (μ := μ) 2 measurableSet_Iic (hμ a) (1 : ℝ)) := by
    ext g
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact Set.mem_range_self a
    · rintro ⟨a, rfl⟩
      exact ⟨Set.Iic a, Set.mem_range_self a, rfl⟩
  rwa [hset] at hdense

/-- A continuous linear map out of real `L²` of a Borel measure finite on initial intervals of a
second-countable linearly ordered space takes almost everywhere `m`-measurable values as soon
as it does so on the initial-interval indicators. -/
theorem aestronglyMeasurable_of_indicatorConstLp_Iic
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [SecondCountableTopology α]
    [LinearOrder α] [OrderTopology α] [BorelSpace α] {μ : Measure α}
    (hμ : ∀ a, μ (Set.Iic a) ≠ ∞) {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm : m ≤ mΩ) (A : Lp ℝ 2 μ →L[ℝ] Lp F p P)
    (hA : ∀ a, AEStronglyMeasurable[m] (A (indicatorConstLp 2 measurableSet_Iic (hμ a) 1)) P)
    (f : Lp ℝ 2 μ) : AEStronglyMeasurable[m] (A f) P := by
  let V : Submodule ℝ (Lp ℝ 2 μ) := (lpMeas F ℝ m p P).comap A.toLinearMap
  have hV : IsClosed (V : Set (Lp ℝ 2 μ)) := by
    convert (isClosed_aestronglyMeasurable (F := F) (p := p) (μ := P) hm).preimage
      A.continuous using 1
    ext g
    simp [V, mem_lpMeas_iff_aestronglyMeasurable]
  have hspan : Submodule.span ℝ (Set.range fun a : α ↦
      indicatorConstLp (μ := μ) 2 measurableSet_Iic (hμ a) (1 : ℝ)) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_comap.2 ((mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).2 (hA a))
  have htop := Submodule.topologicalClosure_minimal _ hspan hV
  rw [topologicalClosure_span_indicatorConstLp_Iic_eq_top hμ] at htop
  exact (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).1
    (Submodule.mem_comap.1 (htop Submodule.mem_top))

end TauCeti

namespace ContinuousMap

open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- The squared L² norm of a real continuous function is its integral of squares. -/
theorem norm_toLp_two_sq (v : C(X, ℝ)) (μ : Measure X) [IsFiniteMeasure μ] :
    ‖ContinuousMap.toLp 2 μ ℝ v‖ ^ 2 = ∫ x, v x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp only [conj_trivial, sq]

/-- Cauchy–Schwarz for the integral of two real continuous functions on a compact space. -/
theorem abs_integral_mul_le_norm_toLp_two (a : C(X, ℝ)) (μ : Measure X)
    [IsFiniteMeasure μ] (b : C(X, ℝ)) :
    |∫ x, a x * b x ∂μ| ≤ ‖ContinuousMap.toLp 2 μ ℝ a‖ * ‖ContinuousMap.toLp 2 μ ℝ b‖ := by
  simpa only [ContinuousMap.inner_toLp, conj_trivial, mul_comm (b _)] using
    (abs_real_inner_le_norm (ContinuousMap.toLp 2 μ ℝ a) (ContinuousMap.toLp 2 μ ℝ b))

/-- The integral of the product is bounded by the product of the L² norms. -/
theorem integral_mul_le_norm_toLp_two (a : C(X, ℝ)) (μ : Measure X)
    [IsFiniteMeasure μ] (b : C(X, ℝ)) :
    (∫ x, a x * b x ∂μ) ≤ ‖ContinuousMap.toLp 2 μ ℝ a‖ * ‖ContinuousMap.toLp 2 μ ℝ b‖ :=
  (le_abs_self _).trans (a.abs_integral_mul_le_norm_toLp_two μ b)

end ContinuousMap
