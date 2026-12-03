/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Inverse

/-!
# The gauge-fixing Laplacian of the Seiberg–Witten equations

Let `M` be a Riemannian manifold and `W` a family of complex inner product spaces over `M`, the
fibres of a spinor bundle. A gauge transformation `u = exp ξ` with `ξ` an imaginary function acts
on a configuration `(A, ψ)` by `(A, ψ) ↦ (A - 2 u⁻¹ du, u ψ)`, so the infinitesimal action of `ξ` at
`(A, ψ)` is

`d₀ ξ = (-2 dξ, ξ ψ)`.

As elsewhere, an imaginary form `i a` is indexed by the real form `a`, so `ξ = i f` for a real
function `f`, and a one-form is identified with a vector field by the metric. In these terms
(`TauCeti.SeibergWitten.gaugeAction`)

`d₀ f = (-2 grad f, f • i ψ)`.

Its formal `L²` adjoint, for the metric on vector fields and the real part of the Hermitian metric
on spinors, is (`TauCeti.SeibergWitten.gaugeActionAdjoint`)

`d₀*(X, φ) = 2 div X + Re ⟪i ψ, φ⟫`,

since `d* = -div` on one-forms: on a closed manifold
`∫ ⟨d₀ f, (X, φ)⟩ dV = ∫ f · d₀*(X, φ) dV`
(`TauCeti.SeibergWitten.integral_inner_gaugeAction_eq_integral_mul_gaugeActionAdjoint`). The
**gauge-fixing Laplacian** is the composite

`d₀* d₀ f = 4 Δ⁺ f + |ψ|² f`

(`TauCeti.SeibergWitten.gaugeActionAdjoint_gaugeAction`), where `Δ⁺ = -div grad` is the nonnegative
Laplacian, with energy `∫ f · d₀* d₀ f dV = 4 ∫ |grad f|² dV + ∫ |ψ|² f² dV`
(`TauCeti.SeibergWitten.integral_mul_gaugeActionAdjoint_gaugeAction`). It is the operator inverted
to construct the local slices `ker d₀*` of the gauge action.

On a closed connected manifold:

* if `ψ` does not vanish identically and `|ψ|²` is smooth, `d₀* d₀` is a linear automorphism of the
  smooth functions: `d₀* d₀ f = g` has exactly one smooth solution for every smooth `g`
  (`TauCeti.SeibergWitten.existsUnique_gaugeActionAdjoint_gaugeAction_eq`). It is `4` times the
  Schrödinger operator `-Δ + |ψ|² / 4` with a nonnegative potential that does not vanish
  identically (`TauCeti.Manifold.existsUnique_smoothSchrodinger_eq`);
* at a reducible configuration, `ψ = 0`, the operator is `4 Δ⁺`, whose kernel is the constants
  (`TauCeti.SeibergWitten.apply_eq_of_gaugeActionAdjoint_gaugeAction_eq_zero`): the constant
  gauge transformations fix the configuration, and the operator is invertible only on functions of
  mean zero.

The inverse between Sobolev completions `H^(s-1) → H^(s+1)` and the slice theorem built from it
are not treated here.

## Main definitions

* `TauCeti.SeibergWitten.gaugeAction`: the infinitesimal gauge action `d₀ f = (-2 grad f, f • i ψ)`.
* `TauCeti.SeibergWitten.gaugeActionAdjoint`: its formal adjoint
  `d₀*(X, φ) = 2 div X + Re ⟪i ψ, φ⟫`.

## Main results

* `TauCeti.SeibergWitten.gaugeActionAdjoint_gaugeAction`: `d₀* d₀ f = -4 Δ f + |ψ|² f`.
* `TauCeti.SeibergWitten.integral_inner_gaugeAction_eq_integral_mul_gaugeActionAdjoint`: `d₀*` is
  the formal adjoint of `d₀`.
* `TauCeti.SeibergWitten.integral_mul_gaugeActionAdjoint_gaugeAction`: the energy identity.
* `TauCeti.SeibergWitten.existsUnique_gaugeActionAdjoint_gaugeAction_eq`: for `ψ ≠ 0`, `d₀* d₀` is
  bijective on smooth functions.
* `TauCeti.SeibergWitten.apply_eq_of_gaugeActionAdjoint_gaugeAction_eq_zero`: for `ψ = 0`, its
  kernel consists of constants.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press (1996), Chapter 4 (the
  gauge action and its local slices).
-/

public section

noncomputable section

open Bundle Function MeasureTheory TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℂ (W x)]

section Pointwise

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **infinitesimal gauge action** `d₀ f = (-2 grad f, f • i ψ)` of the imaginary function
`i f` at a configuration with spinor `ψ`. Its first component is the variation `-2 df` of the
connection, written as a vector field through the metric. -/
def gaugeAction (ψ : (x : M) → W x) (f : M → ℝ) :
    ((x : M) → TangentSpace I x) × ((x : M) → W x) :=
  ((-2 : ℝ) • mgradient I f, fun x ↦ (f x : ℂ) • (Complex.I • ψ x))

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem gaugeAction_fst (ψ : (x : M) → W x) (f : M → ℝ) :
    (gaugeAction I ψ f).1 = (-2 : ℝ) • mgradient I f :=
  (rfl)

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem gaugeAction_snd (ψ : (x : M) → W x) (f : M → ℝ) (x : M) :
    (gaugeAction I ψ f).2 x = (f x : ℂ) • (Complex.I • ψ x) :=
  (rfl)

variable (I) in
/-- The formal adjoint `d₀*(X, φ) = 2 div X + Re ⟪i ψ, φ⟫` of the infinitesimal gauge action at a
configuration with spinor `ψ` (`TauCeti.SeibergWitten.gaugeAction`), for the metric on vector
fields and the real part of the Hermitian metric on spinors. -/
def gaugeActionAdjoint (ψ : (x : M) → W x) (p : ((x : M) → TangentSpace I x) × ((x : M) → W x))
    (x : M) : ℝ :=
  2 * divergence I p.1 x + Complex.re ⟪Complex.I • ψ x, p.2 x⟫_ℂ

theorem gaugeActionAdjoint_apply (ψ : (x : M) → W x)
    (p : ((x : M) → TangentSpace I x) × ((x : M) → W x)) (x : M) :
    gaugeActionAdjoint I ψ p x = 2 * divergence I p.1 x + Complex.re ⟪Complex.I • ψ x, p.2 x⟫_ℂ :=
  (rfl)

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The real pairing of `i ψ` with the spinor component `f • i ψ` of `d₀ f` is `f |ψ|²`. -/
theorem re_inner_I_smul_gaugeAction_snd (ψ : (x : M) → W x) (f : M → ℝ) (x : M) :
    Complex.re ⟪Complex.I • ψ x, (gaugeAction I ψ f).2 x⟫_ℂ = ‖ψ x‖ ^ 2 * f x := by
  rw [gaugeAction_snd, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_I,
    one_mul]
  simp [mul_comm, ← Complex.ofReal_pow]

/-- **The gauge-fixing Laplacian.** For a `C²` function `f`, `d₀* d₀ f = -4 Δ f + |ψ|² f`, that is
`4 Δ⁺ f + |ψ|² f` with the nonnegative Laplacian `Δ⁺ = -div grad`. -/
theorem gaugeActionAdjoint_gaugeAction (ψ : (x : M) → W x) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    gaugeActionAdjoint I ψ (gaugeAction I ψ f) x =
      -4 * laplaceBeltrami I f x + ‖ψ x‖ ^ 2 * f x := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hgrad : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M))
      x :=
    ((contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) x).mdifferentiableAt one_ne_zero
  have hdiv := divergence_smul (I := I) (-2 : ℝ) (mgradient I f) x hgrad
  rw [gaugeActionAdjoint_apply, re_inner_I_smul_gaugeAction_snd, gaugeAction_fst, hdiv,
    laplaceBeltrami_def]
  ring

end Pointwise

section Integral

variable [I.Boundaryless] [IsManifold I 2 M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **`d₀*` is the formal adjoint of `d₀`.** On a closed manifold, for a `C¹` function `f`, a `C¹`
vector field `X` and a spinor field `φ` whose pairing `Re ⟪i ψ, φ⟫` with `i ψ` is continuous,
`∫ (⟨-2 grad f, X⟩ + Re ⟪f • i ψ, φ⟫) dV = ∫ f · d₀*(X, φ) dV`. -/
theorem integral_inner_gaugeAction_eq_integral_mul_gaugeActionAdjoint (ψ : (x : M) → W x)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {φ : (x : M) → W x} (hφ : Continuous fun x ↦ Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ) :
    ∫ x, (inner ℝ ((gaugeAction I ψ f).1 x) (X x) +
        Complex.re ⟪(gaugeAction I ψ f).2 x, φ x⟫_ℂ) ∂riemannianVolume I M =
      ∫ x, f x * gaugeActionAdjoint I ψ (X, φ) x ∂riemannianVolume I M := by
  set ν := riemannianVolume I M
  -- The vector part: `∫ ⟨-2 grad f, X⟩ = -2 ∫ df(X) = 2 ∫ f div X`.
  have hdiv : ∫ x, f x * divergence I X x ∂ν = -∫ x, inner ℝ (mgradient I f x) (X x) ∂ν := by
    simp only [inner_mgradient]
    exact integral_mul_divergence hf (HasCompactSupport.of_compactSpace f) hX
  have hvec (x : M) : inner ℝ ((gaugeAction I ψ f).1 x) (X x) =
      -2 * inner ℝ (mgradient I f x) (X x) := by
    rw [gaugeAction_fst, Pi.smul_apply, real_inner_smul_left]
  -- The spinor part: `Re ⟪f • i ψ, φ⟫ = f Re ⟪i ψ, φ⟫`.
  have hspin (x : M) : Complex.re ⟪(gaugeAction I ψ f).2 x, φ x⟫_ℂ =
      f x * Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ := by
    rw [gaugeAction_snd, inner_smul_left]
    simp
  -- `df(X) = div (f X) - f div X` is continuous.
  have hgradX : Continuous fun x ↦ inner ℝ (mgradient I f x) (X x) := by
    have hfX := continuous_divergence (hf.smul_section hX)
    refine (hfX.sub (hf.continuous.mul (continuous_divergence hX))).congr fun x ↦ ?_
    rw [Pi.sub_apply, Pi.mul_apply, divergence_smul_function I f X x
      (hf.mdifferentiableAt one_ne_zero) (hX.mdifferentiableAt one_ne_zero), inner_mgradient]
    ring
  have hint (g : M → ℝ) (hg : Continuous g) : Integrable g ν :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfR : Continuous fun x ↦ f x * Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ := hf.continuous.mul hφ
  have hfdiv : Continuous fun x ↦ f x * divergence I X x :=
    hf.continuous.mul (continuous_divergence hX)
  have hrhs (x : M) : f x * gaugeActionAdjoint I ψ (X, φ) x =
      2 * (f x * divergence I X x) + f x * Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ := by
    rw [gaugeActionAdjoint_apply]
    ring
  simp only [hvec, hspin, hrhs]
  have h₁ : Integrable (fun x ↦ -2 * inner ℝ (mgradient I f x) (X x)) ν :=
    hint _ (continuous_const.mul hgradX)
  have h₂ : Integrable (fun x ↦ 2 * (f x * divergence I X x)) ν :=
    hint _ (continuous_const.mul hfdiv)
  rw [integral_add h₁ (hint _ hfR), integral_add h₂ (hint _ hfR), integral_const_mul,
    integral_const_mul, hdiv]
  ring

/-- **The energy of the gauge-fixing Laplacian.** On a closed manifold, for a `C²` function `f` and
a spinor field `ψ` with `|ψ|²` continuous,
`∫ f · d₀* d₀ f dV = 4 ∫ |grad f|² dV + ∫ |ψ|² f² dV`. -/
theorem integral_mul_gaugeActionAdjoint_gaugeAction {ψ : (x : M) → W x}
    (hψ : Continuous fun x ↦ ‖ψ x‖ ^ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∫ x, f x * gaugeActionAdjoint I ψ (gaugeAction I ψ f) x ∂riemannianVolume I M =
      4 * ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖ψ x‖ ^ 2 * f x ^ 2 ∂riemannianVolume I M := by
  set ν := riemannianVolume I M
  have hc := HasCompactSupport.of_compactSpace f
  have hGreen := integral_mul_laplaceBeltrami (hf.of_le one_le_two) hc hf
  simp only [real_inner_self_eq_norm_sq] at hGreen
  have hΔ : Integrable (fun x ↦ f x * laplaceBeltrami I f x) ν :=
    (hf.continuous.mul (continuous_laplaceBeltrami hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hψf : Integrable (fun x ↦ ‖ψ x‖ ^ 2 * f x ^ 2) ν :=
    (hψ.mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt (x : M) : f x * gaugeActionAdjoint I ψ (gaugeAction I ψ f) x =
      -4 * (f x * laplaceBeltrami I f x) + ‖ψ x‖ ^ 2 * f x ^ 2 := by
    rw [gaugeActionAdjoint_gaugeAction ψ hf]
    ring
  simp only [hpt]
  rw [integral_add (hΔ.const_mul (-4)) hψf, integral_const_mul, hGreen]
  ring

end Integral

section Inverse

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [PreconnectedSpace M]

/-- **The gauge-fixing Laplacian is invertible at an irreducible configuration.** On a closed
connected manifold, let the spinor field `ψ` not vanish identically, with `|ψ|²` smooth. Then for
every smooth function `g` there is exactly one smooth function `f` with `d₀* d₀ f = g`. -/
theorem existsUnique_gaugeActionAdjoint_gaugeAction_eq {ψ : (x : M) → W x}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ ‖ψ x‖ ^ 2) (hψ₀ : ∃ x, ψ x ≠ 0) (g : C^∞⟮I, M; ℝ⟯) :
    ∃! f : C^∞⟮I, M; ℝ⟯, ∀ x, gaugeActionAdjoint I ψ (gaugeAction I ψ f) x = g x := by
  -- `d₀* d₀ = 4 (-Δ + V)` with the potential `V = |ψ|² / 4`.
  let V : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ ‖ψ x‖ ^ 2 / 4, hψ.div_const 4⟩
  have hV₀ (x : M) : 0 ≤ V x := div_nonneg (sq_nonneg _) zero_le_four
  have hV : ∃ x, V x ≠ 0 := by
    obtain ⟨x, hx⟩ := hψ₀
    exact ⟨x, by simp [V, hx]⟩
  have hd (f : C^∞⟮I, M; ℝ⟯) (x : M) :
      gaugeActionAdjoint I ψ (gaugeAction I ψ f) x =
        4 * (-laplaceBeltrami I f x + V x * f x) := by
    rw [gaugeActionAdjoint_gaugeAction ψ (f.contMDiff.of_le (by simp))]
    simp only [V, ContMDiffMap.coeFn_mk]
    ring
  obtain ⟨f, hf, hu⟩ := existsUnique_smoothSchrodinger_eq hV₀ hV ((1 / 4 : ℝ) • g)
  refine ⟨f, fun x ↦ ?_, fun f' hf' ↦ hu f' fun x ↦ ?_⟩
  · rw [hd, hf]
    simp
  · have h := hf' x
    rw [hd] at h
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    linarith

/-- **The kernel at a reducible configuration.** On a closed connected manifold, at the zero spinor
`d₀* d₀ = 4 Δ⁺`, and a `C²` function `f` with `d₀* d₀ f = 0` is constant. -/
theorem apply_eq_of_gaugeActionAdjoint_gaugeAction_eq_zero {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (h : ∀ x, gaugeActionAdjoint I (0 : (x : M) → W x) (gaugeAction I 0 f) x = 0) (x y : M) :
    f x = f y := by
  refine apply_eq_of_laplaceBeltrami_eq_zero hf (fun z ↦ ?_) x y
  have hz := h z
  rw [gaugeActionAdjoint_gaugeAction _ hf] at hz
  simp only [Pi.zero_apply, norm_zero] at hz
  linarith

end Inverse

end TauCeti.SeibergWitten
