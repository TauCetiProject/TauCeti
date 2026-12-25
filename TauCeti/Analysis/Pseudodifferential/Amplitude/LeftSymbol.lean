/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Topology
public import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.CoordinateDeriv.ParametricIntegral
import TauCeti.Analysis.Fourier.Parametric.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# The reduction of an amplitude to its left symbol

An amplitude `a(x, y, ξ)` with proper input support (`TauCeti.Amplitude.HasProperInputSupport`),
which vanishes for input positions `y` outside a compact set as long as the output position `x`
stays in a compact set, is a left quantization. Its *left symbol*

`c(x, ξ) = ∫ exp(2πi ⟪θ, x⟫) â(x, θ, ξ + 2πθ) dθ`,

where `â(x, θ, ξ)` is the Fourier transform (with Mathlib's phase `exp(-2πi ⟪y, θ⟫)`) of the
compactly supported input slice `y ↦ a(x, y, ξ)`, is a symbol of order `m` unconditionally on `V`
and `W`; when `V` is complete, its quantization agrees with the quantization of `a` on Schwartz
functions (`TauCeti.Amplitude.quantizeSchwartzValue_leftSymbol`, with both quantizations vanishing
when `W` is incomplete). In angular frequency,
`c(x, ξ) = (2π)⁻ⁿ ∫∫ exp(i ⟪x - y, η - ξ⟫) a(x, y, η) dy dη`.

## Main declarations

* `TauCeti.Amplitude.leftIntegrand`: the integrand `exp(2πi ⟪θ, x⟫) â(x, θ, ξ + sθ)` of the left
  symbol, with the frequency shift scaled by a parameter `s`, and its bounds, uniform for bounded
  `s`: `TauCeti.Amplitude.exists_norm_leftIntegrand_le_seminorm`, by a continuous seminorm of the
  amplitude, and `TauCeti.Amplitude.HasProperInputSupport.exists_norm_leftIntegrand_le`, for a
  single amplitude.
* `TauCeti.Amplitude.leftSymbol`: the left symbol, with its formula
  `TauCeti.Amplitude.coefficient_leftSymbol` and its derivatives
  `TauCeti.Amplitude.spatialDeriv_leftSymbol` (`∂_{x_j} c` is the left symbol of
  `∂_{x_j} a + ∂_{y_j} a`) and `TauCeti.Amplitude.frequencyDeriv_leftSymbol`. It is linear in the
  amplitude (`TauCeti.Amplitude.leftSymbol_add`, `TauCeti.Amplitude.leftSymbol_smul`).
* `TauCeti.Amplitude.exists_seminorm_leftSymbol_le`: every seminorm of the left symbol is at most a
  continuous seminorm of the amplitude, among the amplitudes vanishing for output positions near a
  compact set and input positions outside a compact set.
* `TauCeti.Amplitude.quantizeSchwartzValue_leftSymbol`: the reduction `Op(c) = Op(a)` (for
  complete `V`, with both quantizations vanishing when `W` is incomplete), and
  `TauCeti.Amplitude.coefficient_eq_coefficient_leftSymbol_of_forall_quantizeSchwartzValue_eq`:
  `c` is the only symbol with this property (for complete `V` and `W`).
* `TauCeti.Amplitude.leftSymbol_ofRight_ofSpatial`: the right quantization of multiplication by a
  compactly supported `f(y)` has left symbol `f(x)` (for complete `W`).
* `TauCeti.Amplitude.quantizeAmplitudeValue_add_right`: the quantization of every amplitude, with
  no support condition, is additive on compactly supported Schwartz functions.

## Proof outline

Proper input support gives the rapid decay of `â` in `θ`, and Peetre's inequality
`⟨ξ + 2πθ⟩^m ≤ C ⟨ξ⟩^m ⟨θ⟩^|m|` then bounds the integrand of `c` by `C ⟨ξ⟩^m ⟨θ⟩^(-(n + 1))`,
locally uniformly in `x`. Differentiating under the integral sign, `∂_{ξ_j} c` is the left symbol
of `∂_{ξ_j} a`; the derivative of the phase `exp(2πi ⟪θ, x⟫)` in `x_j` multiplies `â` by
`2πi θⱼ`, which gives the Fourier transform of `∂_{y_j} a`, so `∂_{x_j} c` is the left symbol of
`∂_{x_j} a + ∂_{y_j} a`. Smoothness and the symbol estimates follow by induction on the number of
derivatives (`TauCeti.Amplitude.exists_continuous_seminorm_mixedDeriv_le_of_leibniz`). The identity
`Op(c) = Op(a)` follows from the convolution formula
`𝓕(a(x, ·, η) u)(ζ) = ∫ â(x, ζ - ζ', η) û(ζ') dζ'`, Fubini's theorem for an integrand dominated by
a convolution of integrable functions, and the change of frequency `ζ = ζ' + θ`. The construction
parallels that of the adjoint symbol `TauCeti.Symbol.adjoint`: the formal adjoint of the
quantization of a symbol `b(x, ξ)` is the right quantization of the pointwise adjoint `b(y, ξ)†`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.21)–(1.28).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open TopologicalSpace (Compacts)
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

variable {n : ℕ}

namespace Amplitude

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- Differentiation of `â(x, θ, ξ)` in the output position and the frequency under the integral
sign. -/
theorem HasProperInputSupport.hasFDerivAt_fourier_slice {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (θ : CoordinateSpace n)
    (q : CoordinateSpace n × CoordinateSpace n) :
    HasFDerivAt (fun q : CoordinateSpace n × CoordinateSpace n ↦
        𝓕 (fun y ↦ a.coefficient (q.1, y, q.2)) θ)
      (∫ y, (𝐞 (-⟪y, θ⟫) : ℂ) • fderiv ℝ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        a.coefficient (q.1, y, q.2)) q) q := by
  obtain ⟨L, hL, hLa⟩ := ha.exists_eventually_nhds_eq_zero q
  simpa only [Real.fourier_eq, Circle.smul_def] using hasFDerivAt_integral_fourierChar_smul
    (g := fun r : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n ↦
      a.coefficient (r.2.1, r.1, r.2.2))
    ((a.contDiff_coefficient.comp (by fun_prop)).of_le (by simp)) hL hLa θ

/-- The derivative of `â(x, θ, ξ)` in the direction `v` of output positions and frequencies is the
Fourier transform of the directional derivative of `a` in the direction `(v.1, 0, v.2)`. -/
theorem HasProperInputSupport.fderiv_fourier_slice_apply {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (θ : CoordinateSpace n)
    (q v : CoordinateSpace n × CoordinateSpace n) :
    (∫ y, (𝐞 (-⟪y, θ⟫) : ℂ) • fderiv ℝ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        a.coefficient (q.1, y, q.2)) q) v =
      𝓕 (fun y ↦ fderiv ℝ a.coefficient (q.1, y, q.2) (v.1, 0, v.2)) θ := by
  obtain ⟨L, hL, hLa⟩ := ha.exists_eventually_nhds_eq_zero q
  have h := integral_fourierChar_smul_fderiv_apply
    (g := fun r : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n ↦
      a.coefficient (r.2.1, r.1, r.2.2))
    ((a.contDiff_coefficient.comp (by fun_prop)).of_le (by simp)) hL hLa θ v
  refine h.trans ?_
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  -- The slice `q ↦ a(q.1, y, q.2)` is `a` composed with an affine map with linear part
  -- `w ↦ (w.1, 0, w.2)`.
  have hφ : HasFDerivAt (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, y, q.2))
      ((ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)).prod
        ((0 : CoordinateSpace n × CoordinateSpace n →L[ℝ] CoordinateSpace n).prod
          (ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)))) q :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const (𝕜 := ℝ) y q).prodMk hasFDerivAt_snd)
  have hd := ((a.contDiff_coefficient.differentiable (by simp) _).hasFDerivAt.comp q hφ)
  simp only [Function.comp_def] at hd
  simp only [hd.fderiv, Circle.smul_def]
  rfl

/-! ### The left symbol -/

/-- The integrand `exp(2πi ⟪θ, x⟫) â(x, θ, ξ + sθ)` of the left symbol of an amplitude, with the
frequency shift `2πθ` scaled to `sθ`, where `â(x, θ, ξ)` is the Fourier transform of the input
slice `y ↦ a(x, y, ξ)` at `θ`. The integrand of the left symbol is the case `s = 2π`, and the
cases `s = 2πt` with `t ∈ [0, 1]` interpolate between the restriction `a(x, x, ξ)` of `a` to the
diagonal and the left symbol (`TauCeti.Amplitude.leftSymbol_eq_sum_leftTerm_add_leftRemainder`). -/
def leftIntegrand (a : Amplitude n V W m) (s : ℝ) (p : CoordinateSpace n × CoordinateSpace n)
    (θ : CoordinateSpace n) : V →L[ℂ] W :=
  (𝐞 ⟪θ, p.1⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (p.1, y, p.2 + s • θ)) θ

theorem leftIntegrand_apply (a : Amplitude n V W m) (s : ℝ)
    (p : CoordinateSpace n × CoordinateSpace n) (θ : CoordinateSpace n) :
    leftIntegrand a s p θ = (𝐞 ⟪θ, p.1⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (p.1, y, p.2 + s • θ)) θ :=
  (rfl)

/-- The integrand of the left symbol is continuous in the integration variable. -/
theorem HasProperInputSupport.continuous_leftIntegrand {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (s : ℝ) (p : CoordinateSpace n × CoordinateSpace n) :
    Continuous (leftIntegrand a s p) := by
  have h₁ : Continuous fun θ : CoordinateSpace n ↦ (𝐞 ⟪θ, p.1⟫ : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have h₂ : Continuous fun θ ↦ 𝓕 (fun y ↦ a.coefficient (p.1, y, p.2 + s • θ)) θ :=
    ha.continuous_fourier_slice.comp (f := fun θ : CoordinateSpace n ↦
      (θ, p.1, p.2 + s • θ)) (by fun_prop)
  unfold leftIntegrand
  exact h₁.smul h₂

/-- **The integrand of the left symbol, uniformly in the amplitude.** For compact sets `K` and `L`
and `R`, there is a continuous seminorm `q` on the amplitudes of order `m` such that, for every
amplitude `a` vanishing for output positions `x ∈ K` and input positions `y ∉ L`, the integrand of
the left symbol is bounded by `q(a) ⟨ξ⟩ ^ m ⟨θ⟩ ^ (-(n + 1))` for scales `|s| ≤ R` and output
positions in `K`. This combines Peetre's inequality with the rapid decay of `â`. -/
theorem exists_norm_leftIntegrand_le_seminorm (K L : Compacts (CoordinateSpace n)) (R : ℝ) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧ ∀ a : Amplitude n V W m,
      (∀ x ∈ K, ∀ y ∉ L, ∀ ξ, a.coefficient (x, y, ξ) = 0) →
        ∀ s : ℝ, |s| ≤ R → ∀ x ∈ K, ∀ ξ θ, ‖leftIntegrand a s (x, ξ) θ‖ ≤
          q a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
  obtain ⟨q, hq, hqa⟩ :=
    exists_norm_fourier_slice_le_seminorm (V := V) (W := W) (m := m) K L (|m| + (n + 1))
  set A := (2 ^ (|m| / 2) * (1 + R ^ 2) ^ (|m| / 2)).toNNReal
  refine ⟨A • q, hq.const_smul A, fun a haL s hs x hx ξ θ ↦ ?_⟩
  have hA : (A • q) a = q a * 2 ^ (|m| / 2) * (1 + R ^ 2) ^ (|m| / 2) := by
    rw [smul_apply, NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]
    ring
  have hsθ : ‖s • θ‖ ≤ R * ‖θ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have hθ : (1 + ‖θ‖ ^ 2) ^ (|m| / 2) * (1 + ‖θ‖ ^ 2) ^ (-(|m| + (n + 1)) / 2) =
      (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
    rw [← one_add_norm_sq_rpow_add]
    ring_nf
  rw [leftIntegrand, norm_smul, Circle.norm_coe, one_mul, hA]
  calc ‖𝓕 (fun y ↦ a.coefficient (x, y, ξ + s • θ)) θ‖
      ≤ q a * (1 + ‖ξ + s • θ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (-(|m| + (n + 1)) / 2) :=
        hqa a haL x hx θ _
    _ ≤ q a * (2 ^ (|m| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
          ((1 + R ^ 2) ^ (|m| / 2) * (1 + ‖θ‖ ^ 2) ^ (|m| / 2))) *
          (1 + ‖θ‖ ^ 2) ^ (-(|m| + (n + 1)) / 2) := by
        gcongr
        exact (one_add_norm_add_sq_rpow_le_mul m ξ (s • θ)).trans (by
          gcongr
          exact one_add_norm_sq_rpow_le_mul_of_norm_le_mul (abs_nonneg m) hsθ)
    _ = q a * 2 ^ (|m| / 2) * (1 + R ^ 2) ^ (|m| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
          ((1 + ‖θ‖ ^ 2) ^ (|m| / 2) * (1 + ‖θ‖ ^ 2) ^ (-(|m| + (n + 1)) / 2)) := by ring
    _ = _ := by rw [hθ]

/-- For an amplitude with proper input support, the integrand of the left symbol is bounded by
`C ⟨ξ⟩ ^ m ⟨θ⟩ ^ (-(n + 1))`, uniformly for scales `|s| ≤ R` and output positions in a compact
set. -/
theorem HasProperInputSupport.exists_norm_leftIntegrand_le {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ R → ∀ x ∈ K, ∀ ξ θ, ‖leftIntegrand a s (x, ξ) θ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
  obtain ⟨L, hL, hLa⟩ := hasProperInputSupport_iff.1 ha K hK
  obtain ⟨q, -, hq⟩ :=
    exists_norm_leftIntegrand_le_seminorm (V := V) (W := W) (m := m) ⟨K, hK⟩ ⟨L, hL⟩ R
  exact ⟨q a, apply_nonneg _ _, hq a hLa⟩

/-- The integral over `θ` of the integrand of the left symbol is bounded by `q(a) ⟨ξ⟩ ^ m`, for a
continuous seminorm `q` on the amplitudes of order `m`, uniformly for scales `|s| ≤ R`, for output
positions `x` in a compact set `K` and for the amplitudes `a` vanishing for `x ∈ K` and input
positions outside a compact set `L`. -/
theorem exists_norm_integral_leftIntegrand_le_seminorm (K L : Compacts (CoordinateSpace n))
    (R : ℝ) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧ ∀ a : Amplitude n V W m,
      (∀ x ∈ K, ∀ y ∉ L, ∀ ξ, a.coefficient (x, y, ξ) = 0) → ∀ s : ℝ, |s| ≤ R → ∀ x ∈ K, ∀ ξ,
        ‖∫ θ, leftIntegrand a s (x, ξ) θ‖ ≤ q a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨q, hq, hqa⟩ :=
    exists_norm_leftIntegrand_le_seminorm (V := V) (W := W) (m := m) K L R
  set I := ∫ θ : CoordinateSpace n, (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hI : 0 ≤ I := integral_nonneg fun θ ↦ by positivity
  refine ⟨I.toNNReal • q, hq.const_smul I.toNNReal, fun a haL s hs x hx ξ ↦ ?_⟩
  refine (norm_integral_le_of_norm_le ((integrable_rpow_neg_one_add_norm_sq (by simp)).const_mul
    (q a * (1 + ‖ξ‖ ^ 2) ^ (m / 2))) (.of_forall fun θ ↦ hqa a haL s hs x hx ξ θ)).trans_eq ?_
  rw [integral_const_mul, smul_apply, NNReal.smul_def, Real.coe_toNNReal _ hI, smul_eq_mul]
  ring

/-- The bound `exists_norm_leftIntegrand_le` at the scale `s = 2π` of the left symbol. -/
private theorem HasProperInputSupport.exists_norm_leftIntegrand_two_pi_le
    {a : Amplitude n V W m} (ha : a.HasProperInputSupport) {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ θ, ‖leftIntegrand a (2 * π) (x, ξ) θ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_leftIntegrand_le hK (2 * π)
  exact ⟨C, hC0, hC _ (abs_of_pos Real.two_pi_pos).le⟩

/-- The integrand of the left symbol is integrable in the integration variable. -/
theorem HasProperInputSupport.integrable_leftIntegrand {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (s : ℝ) (p : CoordinateSpace n × CoordinateSpace n) :
    Integrable (leftIntegrand a s p) := by
  obtain ⟨C, -, hC⟩ := ha.exists_norm_leftIntegrand_le (isCompact_singleton (x := p.1))
    |s|
  exact ((integrable_rpow_neg_one_add_norm_sq (by simp)).const_mul
    (C * (1 + ‖p.2‖ ^ 2) ^ (m / 2))).mono'
    (ha.continuous_leftIntegrand s p).aestronglyMeasurable
    (.of_forall fun θ ↦ hC s le_rfl p.1 rfl p.2 θ)

private theorem HasProperInputSupport.differentiableAt_leftIntegrand {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (θ : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) :
    DifferentiableAt ℝ (fun p ↦ leftIntegrand a (2 * π) p θ) p := by
  have hc : DifferentiableAt ℝ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      (𝐞 ⟪θ, p.1⟫ : ℂ)) p :=
    (Real.differentiable_fourierChar _).comp p
      ((differentiableAt_const θ).inner ℝ differentiableAt_fst)
  have hF : DifferentiableAt ℝ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      𝓕 (fun y ↦ a.coefficient (p.1, y, p.2 + (2 * π) • θ)) θ) p :=
    (ha.hasFDerivAt_fourier_slice θ _).differentiableAt.comp p
      (f := fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1, p.2 + (2 * π) • θ))
      (by fun_prop)
  exact hc.smul hF

/-- The derivative of the integrand in the output position `x_j` is the sum of the integrands of
`∂_{x_j} a` and `∂_{y_j} a`: the derivative of the phase `exp(2πi ⟪θ, x⟫)` is
`2πi θⱼ`, and `2πi θⱼ â` is the Fourier transform of `∂_{y_j} a`. -/
private theorem HasProperInputSupport.coordinateDeriv_leftIntegrand_fst
    {a : Amplitude n V W m} (ha : a.HasProperInputSupport) (j : Fin n)
    (θ x ξ : CoordinateSpace n) :
    coordinateDeriv [j] (fun x ↦ leftIntegrand a (2 * π) (x, ξ) θ) x =
      leftIntegrand (Amplitude.spatialDerivFst j a) (2 * π) (x, ξ) θ +
        leftIntegrand (Amplitude.spatialDerivSnd j a) (2 * π) (x, ξ) θ := by
  have hc : HasFDerivAt (fun x : CoordinateSpace n ↦ (𝐞 ⟪θ, x⟫ : ℂ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * π * Complex.I * 𝐞 ⟪θ, x⟫)).comp
        (innerSL ℝ θ)) x :=
    (Real.hasDerivAt_fourierChar ⟪θ, x⟫).hasFDerivAt.comp x (innerSL ℝ θ).hasFDerivAt
  have hF := (ha.hasFDerivAt_fourier_slice θ (x, ξ + (2 * π) • θ)).comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (ξ + (2 * π) • θ))
  have h : HasFDerivAt (fun x : CoordinateSpace n ↦ (𝐞 ⟪θ, x⟫ : ℂ) •
      𝓕 (fun y ↦ a.coefficient (x, y, ξ + (2 * π) • θ)) θ) _ x := hc.smul hF
  rw [coordinateDeriv_cons, coordinateDeriv_nil]
  simp only [leftIntegrand]
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, one_apply_eq_self,
    ha.fderiv_fourier_slice_apply, ha.fourier_spatialDerivSnd_slice,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial, Prod.mk_zero_zero, smul_smul,
    ← coefficient_spatialDerivFst]
  congr 2
  simp only [Complex.real_smul]
  ring

/-- The derivative of the integrand in the frequency `ξ_j` is the integrand of `∂_{ξ_j} a`. -/
private theorem HasProperInputSupport.coordinateDeriv_leftIntegrand_snd
    {a : Amplitude n V W m} (ha : a.HasProperInputSupport) (j : Fin n)
    (θ x ξ : CoordinateSpace n) :
    coordinateDeriv [j] (fun ξ ↦ leftIntegrand a (2 * π) (x, ξ) θ) ξ =
      leftIntegrand (Amplitude.frequencyDeriv j a) (2 * π) (x, ξ) θ := by
  have hF : HasFDerivAt (fun ξ : CoordinateSpace n ↦ (𝐞 ⟪θ, x⟫ : ℂ) •
      𝓕 (fun y ↦ a.coefficient (x, y, ξ + (2 * π) • θ)) θ) _ ξ :=
    (((ha.hasFDerivAt_fourier_slice θ (x, ξ + (2 * π) • θ)).comp ξ
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) x (ξ + (2 * π) • θ)).comp ξ
        ((hasFDerivAt_id ξ).add_const ((2 * π) • θ)))).const_smul (𝐞 ⟪θ, x⟫ : ℂ))
  rw [coordinateDeriv_cons, coordinateDeriv_nil]
  simp only [leftIntegrand]
  rw [hF.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply, ha.fderiv_fourier_slice_apply,
    ← coefficient_frequencyDeriv]


/-- The derivative of the integrand of the left symbol in the direction `v`. -/
private theorem HasProperInputSupport.fderiv_leftIntegrand_apply {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (θ : CoordinateSpace n)
    (p v : CoordinateSpace n × CoordinateSpace n) :
    fderiv ℝ (fun p ↦ leftIntegrand a (2 * π) p θ) p v =
      ∑ j, v.1 j • (leftIntegrand (Amplitude.spatialDerivFst j a) (2 * π) p θ +
        leftIntegrand (Amplitude.spatialDerivSnd j a) (2 * π) p θ) +
      ∑ j, v.2 j • leftIntegrand (Amplitude.frequencyDeriv j a) (2 * π) p θ := by
  rw [fderiv_apply_eq_sum_coordinateDeriv (ha.differentiableAt_leftIntegrand θ p)]
  simp only [ha.coordinateDeriv_leftIntegrand_fst, ha.coordinateDeriv_leftIntegrand_snd]

/-- Near `p₀`, the integrand of the left symbol of an amplitude is dominated by one integrable
function of `θ`. -/
private theorem HasProperInputSupport.exists_norm_leftIntegrand_le_of_mem_ball {s : ℝ}
    {b : Amplitude n V W s} (hb : b.HasProperInputSupport)
    (p₀ : CoordinateSpace n × CoordinateSpace n) :
    ∃ C, 0 ≤ C ∧ ∀ θ, ∀ p ∈ Metric.ball p₀ 1,
      ‖leftIntegrand b (2 * π) p θ‖ ≤ C * (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
  obtain ⟨C, hC0, hC⟩ := hb.exists_norm_leftIntegrand_two_pi_le (isCompact_closedBall p₀.1 1)
  refine ⟨C * (2 ^ |s| * (1 + ‖p₀.2‖ ^ 2) ^ (s / 2)), by positivity, fun θ p hp ↦ ?_⟩
  have hp' : dist p p₀ < 1 := hp
  rw [Prod.dist_eq, max_lt_iff] at hp'
  have hw := one_add_norm_sq_rpow_le_of_norm_sub_le_one
    (dist_eq_norm p.2 p₀.2 ▸ hp'.2.le) s
  calc ‖leftIntegrand b (2 * π) p θ‖
      ≤ C * (1 + ‖p.2‖ ^ 2) ^ (s / 2) * (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) :=
        hC p.1 (Metric.mem_closedBall.2 hp'.1.le) p.2 θ
    _ ≤ _ := by gcongr

/-- The coefficient `c(x, ξ) = ∫ exp(2πi ⟪θ, x⟫) â(x, θ, ξ + 2πθ) dθ` of the left symbol of an
amplitude. -/
private def leftCoeff (a : Amplitude n V W m) (p : CoordinateSpace n × CoordinateSpace n) :
    V →L[ℂ] W :=
  ∫ θ, leftIntegrand a (2 * π) p θ

/-- The coefficient of the left symbol is differentiable, with the derivative computed under the
integral sign. -/
private theorem HasProperInputSupport.differentiableAt_leftCoeff_and_fderiv_apply
    {a : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (p₀ : CoordinateSpace n × CoordinateSpace n) :
    DifferentiableAt ℝ (leftCoeff a) p₀ ∧ ∀ v, fderiv ℝ (leftCoeff a) p₀ v =
      ∑ j, v.1 j • (∫ θ, (leftIntegrand (Amplitude.spatialDerivFst j a) (2 * π) p₀ θ +
        leftIntegrand (Amplitude.spatialDerivSnd j a) (2 * π) p₀ θ)) +
      ∑ j, v.2 j • ∫ θ, leftIntegrand (Amplitude.frequencyDeriv j a) (2 * π) p₀ θ := by
  have hb : ∀ {s : ℝ} {b : Fin n → Amplitude n V W s}, (∀ j, (b j).HasProperInputSupport) →
      ∃ C : Fin n → ℝ, ∀ j θ, ∀ p ∈ Metric.ball p₀ 1,
        ‖leftIntegrand (b j) (2 * π) p θ‖ ≤ C j * (1 + ‖θ‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
    intro s b hb
    have h := fun j ↦ (hb j).exists_norm_leftIntegrand_le_of_mem_ball p₀
    choose C _ hC using h
    exact ⟨C, hC⟩
  obtain ⟨Cx, hCx⟩ := hb fun j ↦ ha.spatialDerivFst j
  obtain ⟨Cy, hCy⟩ := hb fun j ↦ ha.spatialDerivSnd j
  obtain ⟨Cξ, hCξ⟩ := hb fun j ↦ ha.frequencyDeriv j
  refine differentiableAt_integral_and_fderiv_apply_eq_sum (E := V →L[ℂ] W)
    (F := leftIntegrand a (2 * π))
    (A := fun j p θ ↦ leftIntegrand (Amplitude.spatialDerivFst j a) (2 * π) p θ +
      leftIntegrand (Amplitude.spatialDerivSnd j a) (2 * π) p θ)
    (B := fun j p θ ↦ leftIntegrand (Amplitude.frequencyDeriv j a) (2 * π) p θ)
    (fun θ p ↦ ha.differentiableAt_leftIntegrand θ p)
    (fun θ p v ↦ ha.fderiv_leftIntegrand_apply θ p v)
    (ha.integrable_leftIntegrand (2 * π))
    (fun j p ↦ ((ha.spatialDerivFst j).continuous_leftIntegrand (2 * π) p).add
      ((ha.spatialDerivSnd j).continuous_leftIntegrand (2 * π) p))
    (fun j p ↦ (ha.frequencyDeriv j).continuous_leftIntegrand (2 * π) p)
    ((integrable_rpow_neg_one_add_norm_sq (r := n + 1) (by simp)).const_mul
      (∑ j, (Cx j + Cy j) + ∑ j, Cξ j)) p₀ fun θ p hp ↦ ?_
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun j _ ↦ (norm_add_le _ _).trans (by
      rw [add_mul]; exact add_le_add (hCx j θ p hp) (hCy j θ p hp)))
    (Finset.sum_le_sum fun j _ ↦ hCξ j θ p hp)

/-- The derivative `∂_{x_j} c` of the coefficient of the left symbol is the coefficient of the
left symbol of `∂_{x_j} a + ∂_{y_j} a`. -/
private theorem HasProperInputSupport.coordinateDeriv_leftCoeff_fst {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (j : Fin n) (x ξ : CoordinateSpace n) :
    coordinateDeriv [j] (fun x ↦ leftCoeff a (x, ξ)) x =
      leftCoeff (Amplitude.spatialDerivFst j a) (x, ξ) +
        leftCoeff (Amplitude.spatialDerivSnd j a) (x, ξ) := by
  obtain ⟨hd, hf⟩ := ha.differentiableAt_leftCoeff_and_fderiv_apply (x, ξ)
  rw [coordinateDeriv_fst_eq_fderiv (f := leftCoeff a) (p := (x, ξ)) hd, hf]
  simp only [PiLp.ofLp_single, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, PiLp.zero_apply, Finset.sum_const_zero,
    add_zero]
  exact integral_add ((ha.spatialDerivFst j).integrable_leftIntegrand (2 * π) _)
    ((ha.spatialDerivSnd j).integrable_leftIntegrand (2 * π) _)

/-- The derivative `∂_{ξ_j} c` of the coefficient of the left symbol is the coefficient of the
left symbol of `∂_{ξ_j} a`. -/
private theorem HasProperInputSupport.coordinateDeriv_leftCoeff_snd {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (j : Fin n) (x ξ : CoordinateSpace n) :
    coordinateDeriv [j] (fun ξ ↦ leftCoeff a (x, ξ)) ξ =
      leftCoeff (Amplitude.frequencyDeriv j a) (x, ξ) := by
  obtain ⟨hd, hf⟩ := ha.differentiableAt_leftCoeff_and_fderiv_apply (x, ξ)
  rw [coordinateDeriv_snd_eq_fderiv (f := leftCoeff a) (p := (x, ξ)) hd, hf]
  simp only [PiLp.ofLp_single, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, PiLp.zero_apply, Finset.sum_const_zero,
    zero_add]
  rfl

/-- The coefficient of the left symbol is smooth. -/
private theorem HasProperInputSupport.contDiff_leftCoeff :
    ∀ (k : ℕ) {m : ℝ} {a : Amplitude n V W m}, a.HasProperInputSupport →
      ContDiff ℝ k (leftCoeff a)
  | 0, _, _, ha => contDiff_zero.2 <| continuous_iff_continuousAt.2 fun p ↦
      (ha.differentiableAt_leftCoeff_and_fderiv_apply p).1.continuousAt
  | k + 1, _, a, ha => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (ha.differentiableAt_leftCoeff_and_fderiv_apply p).1, by simp,
      contDiff_clm_apply_iff.2 fun v ↦ ?_⟩
    have h : (fun p ↦ fderiv ℝ (leftCoeff a) p v) = fun p ↦
        ∑ j, v.1 j • (leftCoeff (Amplitude.spatialDerivFst j a) p +
          leftCoeff (Amplitude.spatialDerivSnd j a) p) +
        ∑ j, v.2 j • leftCoeff (Amplitude.frequencyDeriv j a) p := funext fun p ↦ by
      rw [fderiv_apply_eq_sum_coordinateDeriv (ha.differentiableAt_leftCoeff_and_fderiv_apply p).1]
      simp only [ha.coordinateDeriv_leftCoeff_fst, ha.coordinateDeriv_leftCoeff_snd]
    rw [h]
    exact (ContDiff.sum fun j _ ↦ (((ha.spatialDerivFst j).contDiff_leftCoeff k).add
      ((ha.spatialDerivSnd j).contDiff_leftCoeff k)).const_smul (v.1 j)).add
      (ContDiff.sum fun j _ ↦ ((ha.frequencyDeriv j).contDiff_leftCoeff k).const_smul (v.2 j))

/-- **The symbol estimates of the left symbol**, by a continuous seminorm of the amplitude, from the
Leibniz rules. -/
private theorem exists_norm_mixedDeriv_leftCoeff_le_seminorm (K L : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧
      ∀ a : Amplitude n V W m, a.HasProperInputSupport →
        (∀ᶠ x in 𝓝ˢ (K : Set (CoordinateSpace n)), ∀ y ∉ L, ∀ ξ, a.coefficient (x, y, ξ) = 0) →
          ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (leftCoeff a) x ξ‖ ≤
            q a * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  have hL := L.isCompact.isClosed
  obtain ⟨q, hq, hqa⟩ := exists_continuous_seminorm_mixedDeriv_le_of_leibniz
    (fun {m} (a : Amplitude n V W m) ↦ a.HasProperInputSupport ∧
      ∀ᶠ x in 𝓝ˢ (K : Set (CoordinateSpace n)), ∀ y ∉ L, ∀ ξ, a.coefficient (x, y, ξ) = 0)
    (fun ha j ↦ ⟨ha.1.spatialDerivFst j, eventually_spatialDerivFst_eq_zero hL ha.2 j⟩)
    (fun ha j ↦ ⟨ha.1.spatialDerivSnd j, eventually_spatialDerivSnd_eq_zero hL ha.2 j⟩)
    (fun ha j ↦ ⟨ha.1.frequencyDeriv j, eventually_frequencyDeriv_eq_zero hL ha.2 j⟩)
    (fun a _ ↦ leftCoeff a)
    (fun _ ha ↦ contDiff_infty.2 fun k ↦ ha.1.contDiff_leftCoeff k)
    (fun _ ha j x ξ ↦ ha.1.coordinateDeriv_leftCoeff_fst j x ξ)
    (fun _ ha j x ξ ↦ ha.1.coordinateDeriv_leftCoeff_snd j x ξ) 0 (K := K)
    (fun m ↦ (exists_norm_integral_leftIntegrand_le_seminorm K L (2 * π)).imp fun q h ↦
      ⟨h.1, fun a ha x hx ξ ↦ by
        simpa [leftCoeff] using
          h.2 a ha.2.self_of_nhdsSet _ (abs_of_pos Real.two_pi_pos).le x hx ξ⟩) α β (m := m)
  exact ⟨q, hq, fun a ha haL ↦ by simpa using hqa a ⟨ha, haL⟩⟩

/-- **The left symbol of an amplitude.** For an amplitude `a` of order `m` with proper input
support, the symbol of order `m`

`c(x, ξ) = ∫ exp(2πi ⟪θ, x⟫) â(x, θ, ξ + 2πθ) dθ`,

where `â(x, θ, ξ)` is the Fourier transform of the input slice `y ↦ a(x, y, ξ)` at `θ`. Its
quantization is the quantization of the amplitude when `V` is complete (with both quantizations
vanishing when `W` is incomplete; `TauCeti.Amplitude.quantizeSchwartzValue_leftSymbol`). -/
def leftSymbol (a : Amplitude n V W m) (ha : a.HasProperInputSupport) : Symbol n V W m where
  coefficient := leftCoeff a
  contDiff_coefficient := contDiff_infty.2 fun k ↦ ha.contDiff_leftCoeff k
  exists_bound K hK α β := by
    obtain ⟨L, hL, hLa⟩ := ha.exists_eventually_eq_zero hK
    obtain ⟨q, -, hq⟩ := exists_norm_mixedDeriv_leftCoeff_le_seminorm (V := V) (W := W) (m := m)
      ⟨K, hK⟩ ⟨L, hL⟩ α β
    exact ⟨q a, apply_nonneg _ _, hq a ha hLa⟩

@[simp]
theorem coefficient_leftSymbol (a : Amplitude n V W m) (ha : a.HasProperInputSupport)
    (x ξ : CoordinateSpace n) :
    (a.leftSymbol ha).coefficient (x, ξ) =
      ∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun y ↦ a.coefficient (x, y, ξ + (2 * π) • θ)) θ :=
  (rfl)

/-- **Seminorm estimate for the left symbol.** For compact sets `K` and `L` of positions and words
`α`, `β`, there is a continuous seminorm `q` on the amplitudes of order `m` with
`p_{K,α,β}(a.leftSymbol ha) ≤ q(a)` for every amplitude `a` with proper input support that vanishes
for output positions near `K` and input positions outside `L`. -/
theorem exists_seminorm_leftSymbol_le (K L : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧
      ∀ (a : Amplitude n V W m) (ha : a.HasProperInputSupport),
        (∀ᶠ x in 𝓝ˢ (K : Set (CoordinateSpace n)), ∀ y ∉ L, ∀ ξ, a.coefficient (x, y, ξ) = 0) →
          Symbol.seminorm K α β (a.leftSymbol ha) ≤ q a := by
  obtain ⟨q, hq, hqa⟩ :=
    exists_norm_mixedDeriv_leftCoeff_le_seminorm (V := V) (W := W) (m := m) K L α β
  exact ⟨q, hq, fun a ha haL ↦
    Symbol.seminorm_le_bound K α β _ (apply_nonneg _ _) (hqa a ha haL)⟩

/-- The integrand of the left symbol is additive on the amplitudes with proper input support. -/
private theorem leftIntegrand_add {a b : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (hb : b.HasProperInputSupport) (s : ℝ) (p : CoordinateSpace n × CoordinateSpace n) :
    leftIntegrand (a + b) s p = leftIntegrand a s p + leftIntegrand b s p := by
  funext θ
  have hint {c : Amplitude n V W m} (hc : c.HasProperInputSupport) :
      Integrable fun y ↦ 𝐞 (-⟪y, θ⟫) • c.coefficient (p.1, y, p.2 + s • θ) :=
    (Real.fourierIntegral_convergent_iff θ).2
      ((c.contDiff_coefficient.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
        (hc.hasCompactSupport_slice p.1 _))
  simp only [leftIntegrand_apply, Pi.add_apply]
  rw [← smul_add, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
    ← integral_add (hint ha) (hint hb)]
  exact congrArg _ (integral_congr_ae (.of_forall fun y ↦ smul_add _ _ _))

/-- The left symbol is additive in the amplitude. -/
@[simp]
theorem leftSymbol_add {a b : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (hb : b.HasProperInputSupport) :
    (a + b).leftSymbol (ha.add hb) = a.leftSymbol ha + b.leftSymbol hb := by
  ext1
  funext p
  exact (integral_congr_ae (.of_forall (congrFun (leftIntegrand_add ha hb (2 * π) p)))).trans
    (integral_add (ha.integrable_leftIntegrand _ p) (hb.integrable_leftIntegrand _ p))

/-- The left symbol is homogeneous in the amplitude. -/
@[simp]
theorem leftSymbol_smul (c : ℂ) {a : Amplitude n V W m} (ha : a.HasProperInputSupport) :
    (c • a).leftSymbol (ha.smul c) = c • a.leftSymbol ha := by
  ext1
  funext ⟨x, ξ⟩
  simp only [coefficient_leftSymbol, Symbol.coefficient_smul, Pi.smul_apply, coefficient_smul,
    Real.fourier_eq, smul_comm _ c, integral_smul]

/-- The left symbol of a difference of amplitudes is the difference of the left symbols. -/
@[simp]
theorem leftSymbol_sub {a b : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (hb : b.HasProperInputSupport) :
    (a - b).leftSymbol (ha.sub hb) = a.leftSymbol ha - b.leftSymbol hb := by
  rw [eq_sub_iff_add_eq, ← leftSymbol_add]
  congr 1
  exact sub_add_cancel a b

/-- Position derivatives of the left symbol: `∂_{x_j} c` is the left symbol of
`∂_{x_j} a + ∂_{y_j} a`. -/
theorem spatialDeriv_leftSymbol {a : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (j : Fin n) :
    Symbol.spatialDeriv j (a.leftSymbol ha) =
      (spatialDerivFst j a).leftSymbol (ha.spatialDerivFst j) +
        (spatialDerivSnd j a).leftSymbol (ha.spatialDerivSnd j) := by
  ext1
  funext ⟨x, ξ⟩
  rw [Symbol.coefficient_spatialDeriv, Symbol.coefficient_add, Pi.add_apply]
  exact ha.coordinateDeriv_leftCoeff_fst j x ξ

/-- Frequency derivatives of the left symbol: `∂_{ξ_j} c` is the left symbol of `∂_{ξ_j} a`. -/
theorem frequencyDeriv_leftSymbol {a : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (j : Fin n) :
    Symbol.frequencyDeriv j (a.leftSymbol ha) =
      (frequencyDeriv j a).leftSymbol (ha.frequencyDeriv j) := by
  ext1
  funext ⟨x, ξ⟩
  rw [Symbol.coefficient_frequencyDeriv]
  exact ha.coordinateDeriv_leftCoeff_snd j x ξ

/-! ### The quantization of the left symbol -/

/-- The Fourier transform of the product `y ↦ a(x, y, η) u(y)` is the convolution
`∫ â(x, ζ - ζ', η) û(ζ') dζ'` of the Fourier transforms. -/
private theorem HasProperInputSupport.fourier_slice_apply [CompleteSpace V] [CompleteSpace W]
    {a : Amplitude n V W m} (ha : a.HasProperInputSupport) (u : 𝓢(CoordinateSpace n, V))
    (x η ζ : CoordinateSpace n) :
    𝓕 (fun y ↦ a.coefficient (x, y, η) (u y)) ζ =
      ∫ ζ', 𝓕 (fun y ↦ a.coefficient (x, y, η)) (ζ - ζ') (𝓕 u ζ') := by
  have hf : ContDiff ℝ ∞ fun y ↦ a.coefficient (x, y, η) :=
    a.contDiff_coefficient.comp (by fun_prop)
  have hb := (Symbol.hasCompactSpatialSupport_ofSpatial_iff hf).2 (ha.hasCompactSupport_slice x η)
  have hc : (Symbol.ofSpatial _ hf).coefficient = fun p ↦ a.coefficient (x, p.1, η) :=
    Symbol.coefficient_ofSpatial_eq _ hf
  have h := hb.fourier_quantizeSchwartzValue u ζ
  have hq : quantizeSchwartzValue (fun p ↦ a.coefficient (x, p.1, η)) u =
      fun y ↦ a.coefficient (x, y, η) (u y) :=
    funext (quantizeSchwartzValue_comp_fst (fun y ↦ a.coefficient (x, y, η)) u)
  rw [hc, hq] at h
  exact h

/-- The double integrand of the quantization of an amplitude, after inserting the convolution
formula for the Fourier transform of `y ↦ a(x, y, 2πζ) u(y)`, is integrable in both frequencies:
it is dominated by a convolution-type product `h(ζ') k(ζ - ζ')` of integrable functions. -/
private theorem HasProperInputSupport.integrable_quantizeIntegrand {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ 𝐞 ⟪q.1, x⟫ •
      𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • q.1)) (q.1 - q.2) (𝓕 u q.2))
      (volume.prod volume) := by
  obtain ⟨C, -, hC⟩ := ha.exists_norm_leftIntegrand_two_pi_le (isCompact_singleton (x := x))
  have hh : Integrable fun ζ : CoordinateSpace n ↦ (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖ :=
    (𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) m
  have hA : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • q.1)) (q.1 - q.2) :=
    ha.continuous_fourier_slice.comp (f := fun q : CoordinateSpace n × CoordinateSpace n ↦
      (q.1 - q.2, x, (2 * π) • q.1)) (by fun_prop)
  have hcont : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ 𝐞 ⟪q.1, x⟫ •
      𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • q.1)) (q.1 - q.2) (𝓕 u q.2) :=
    (Real.continuous_fourierChar.comp (by fun_prop)).smul
      (hA.clm_apply ((𝓕 u).continuous.comp continuous_snd))
  refine ((hh.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_rpow_neg_one_add_norm_sq (r := n + 1) (by simp))).const_mul C).mono'
    hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hξ : (2 * π) • q.1 = (2 * π) • q.2 + (2 * π) • (q.1 - q.2) := by
    rw [← smul_add, add_sub_cancel]
  have h := hC x rfl ((2 * π) • q.2) (q.1 - q.2)
  rw [leftIntegrand, norm_smul, Circle.norm_coe, one_mul, ← hξ] at h
  rw [Circle.norm_smul, ContinuousLinearMap.mul_apply']
  calc ‖𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • q.1)) (q.1 - q.2) (𝓕 u q.2)‖
      ≤ ‖𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • q.1)) (q.1 - q.2)‖ * ‖𝓕 u q.2‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (1 + ‖(2 * π) • q.2‖ ^ 2) ^ (m / 2) *
          (1 + ‖q.1 - q.2‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) * ‖𝓕 u q.2‖ := by gcongr
    _ = _ := by ring

/-- **Reduction of an amplitude to its left symbol.** Requires `V` to be complete (when `W` is
incomplete, both sides vanish by the Bochner integral convention); for an amplitude `a` with proper
input support, the quantization of the left symbol is the quantization of the amplitude: for every
Schwartz function `u`,

`Op(c) u (x) = (2π)⁻ⁿ ∫∫ exp(i ⟪x - y, ξ⟫) a(x, y, ξ) u(y) dy dξ`, with `c = a.leftSymbol ha`. -/
theorem quantizeSchwartzValue_leftSymbol [CompleteSpace V] {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.leftSymbol ha).coefficient u x =
      quantizeAmplitudeValue a.coefficient u x := by
  by_cases hW : CompleteSpace W; swap
  · simp only [quantizeSchwartzValue_of_not_completeSpace hW,
      quantizeAmplitudeValue_of_not_completeSpace hW, Pi.zero_apply]
  set G : CoordinateSpace n → CoordinateSpace n → W := fun ζ ζ' ↦ 𝐞 ⟪ζ, x⟫ •
    𝓕 (fun y ↦ a.coefficient (x, y, (2 * π) • ζ)) (ζ - ζ') (𝓕 u ζ') with hGdef
  have hG : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ G q.1 q.2)
      (volume.prod volume) := ha.integrable_quantizeIntegrand u x
  have hR : quantizeAmplitudeValue a.coefficient u x = ∫ ζ, ∫ ζ', G ζ ζ' := by
    rw [quantizeAmplitudeValue_def]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    beta_reduce
    rw [ha.fourier_slice_apply u x ((2 * π) • ζ) ζ]
    simp only [hGdef, Circle.smul_def, integral_smul]
  rw [hR, integral_integral_swap hG, quantizeSchwartzValue_def]
  refine integral_congr_ae (.of_forall fun ζ' ↦ ?_)
  beta_reduce
  rw [← integral_add_right_eq_self (fun ζ ↦ G ζ ζ') ζ', coefficient_leftSymbol,
    ContinuousLinearMap.integral_apply, Circle.smul_def, ← integral_smul]
  swap
  · exact ha.integrable_leftIntegrand (2 * π) (x, (2 * π) • ζ')
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [hGdef, add_sub_cancel_right, smul_add, smul_apply, Circle.smul_def,
    smul_smul, inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [add_comm ((2 * π) • θ), mul_comm]

/-- **Uniqueness of the left symbol.** A symbol, of any order, whose quantization agrees with that
of an amplitude with proper input support on compactly supported Schwartz functions has the
coefficient of the left symbol of the amplitude. -/
theorem coefficient_eq_coefficient_leftSymbol_of_forall_quantizeSchwartzValue_eq [CompleteSpace V]
    [CompleteSpace W] {a : Amplitude n V W m} (ha : a.HasProperInputSupport) {m' : ℝ}
    {b : Symbol n V W m'}
    (h : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u →
      quantizeSchwartzValue b.coefficient u = quantizeAmplitudeValue a.coefficient u) :
    b.coefficient = (a.leftSymbol ha).coefficient :=
  Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u hu ↦
    (h u hu).trans (funext fun x ↦ (quantizeSchwartzValue_leftSymbol ha u x).symm)

/-- The right quantization of multiplication by a compactly supported smooth `f` is
multiplication by `f`, so when `W` is complete the left symbol of its amplitude `f(y)` is
`f(x)`. -/
@[simp]
theorem leftSymbol_ofRight_ofSpatial [CompleteSpace W]
    {f : CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    (ofRight (Symbol.ofSpatial f hf)).leftSymbol
        ((Symbol.hasCompactSpatialSupport_ofSpatial_iff hf).2 hfs).hasProperInputSupport_ofRight =
      Symbol.ofSpatial f hf := by
  ext1
  funext ⟨x, ξ⟩
  rw [coefficient_leftSymbol, Symbol.coefficient_ofSpatial]
  simp only [coefficient_ofRight, Symbol.coefficient_ofSpatial]
  set g := hfs.toSchwartzMap hf
  have hgf : ⇑g = f := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  -- Express the integral as `𝓕⁻ (𝓕 g) x` and close by Fourier inversion on the Schwartz map `g`.
  have hinv : (∫ θ, (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 f θ) = (𝓕⁻ (𝓕 g)) x := by
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Circle.smul_def,
      SchwartzMap.fourier_coe, hgf]
  rw [hinv, fourierInv_fourier_eq, hgf]

/-! ### Additivity on compactly supported functions -/

/-- The left quantization of an amplitude `b` with proper input support agrees at `u` with the
quantization of any amplitude `a` equal to `b` at all input positions in the support of `u`. -/
theorem quantizeSchwartzValue_leftSymbol_of_forall_mem_tsupport [CompleteSpace V]
    {a b : Amplitude n V W m} (hb : b.HasProperInputSupport) {u : 𝓢(CoordinateSpace n, V)}
    (h : ∀ y ∈ tsupport u, ∀ x ξ, b.coefficient (x, y, ξ) = a.coefficient (x, y, ξ))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (b.leftSymbol hb).coefficient u x =
      quantizeAmplitudeValue a.coefficient u x := by
  rw [quantizeSchwartzValue_leftSymbol, eq_comm]
  simpa using quantizeAmplitudeValue_eq_smul_of_forall_apply_eq (x := x)
    (c := b.coefficient) (c' := a.coefficient) (u := u) (w := u) 1 fun y ξ ↦ by
      by_cases hy : y ∈ tsupport u
      · rw [h y hy, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hy]

/-- The quantization of an amplitude is additive on compactly supported Schwartz functions. -/
theorem quantizeAmplitudeValue_add_right [CompleteSpace V] (a : Amplitude n V W m)
    {u v : 𝓢(CoordinateSpace n, V)} (hu : HasCompactSupport u) (hv : HasCompactSupport v)
    (x : CoordinateSpace n) :
    quantizeAmplitudeValue a.coefficient (u + v) x =
      quantizeAmplitudeValue a.coefficient u x + quantizeAmplitudeValue a.coefficient v x := by
  obtain ⟨b, hb, hba⟩ := a.exists_hasProperInputSupport_and_eventually_eq (hu.union hv)
  have hba' (w : 𝓢(CoordinateSpace n, V)) (hw : tsupport w ⊆ tsupport u ∪ tsupport v) :
      quantizeSchwartzValue (b.leftSymbol hb).coefficient w x =
        quantizeAmplitudeValue a.coefficient w x :=
    quantizeSchwartzValue_leftSymbol_of_forall_mem_tsupport hb
      (fun y hy ↦ hba.self_of_nhdsSet y (hw hy)) x
  have huv : ⇑(u + v) = ⇑u + ⇑v := funext fun y ↦ add_apply u v y
  obtain ⟨C, -, hC⟩ := (b.leftSymbol hb).exists_bound_coefficient_slice x
  rw [← hba' u Set.subset_union_left, ← hba' v Set.subset_union_right,
    ← hba' (u + v) (huv ▸ tsupport_add u v)]
  exact quantizeSchwartzValue_add_right
    ((b.leftSymbol hb).continuous_coefficient_slice x).aestronglyMeasurable hC u v

end Amplitude

end TauCeti
