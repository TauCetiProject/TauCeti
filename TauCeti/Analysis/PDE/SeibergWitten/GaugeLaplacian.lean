/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Inverse
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The gauge-fixing Laplacian of the Seiberg–Witten equations

Let `M` be a Riemannian manifold and `W` a family of complex inner product spaces over `M`, the
fibres of a spinor bundle. A gauge transformation `u = exp ξ` with `ξ` an imaginary function acts
on a configuration `(A, ψ)` by `(A, ψ) ↦ (A - 2 u⁻¹ du, u ψ)`, so the infinitesimal action of `ξ` at
`(A, ψ)` is

`d₀ ξ = (-2 dξ, ξ ψ)`.

As elsewhere, an imaginary form `i a` is indexed by the real form `a`, so `ξ = i f` for a real
function `f`, and a one-form is identified with a vector field by the metric. In these terms
(`TauCeti.SeibergWitten.gaugeDirection`)

`d₀ f = (-2 grad f, f • i ψ)`.

Its formal `L²` adjoint, for the metric on vector fields and the real part of the Hermitian metric
on spinors, is (`TauCeti.SeibergWitten.gaugeAdjoint`)

`d₀*(X, φ) = 2 div X + Re ⟪i ψ, φ⟫`,

since `d* = -div` on one-forms: on a closed manifold
`∫ ⟨d₀ f, (X, φ)⟩ dV = ∫ f · d₀*(X, φ) dV`
(`TauCeti.SeibergWitten.integral_inner_gaugeDirection_eq_integral_mul_gaugeAdjoint`). The
**gauge-fixing Laplacian** is the composite

`d₀* d₀ f = 4 Δ⁺ f + |ψ|² f`

(`TauCeti.SeibergWitten.gaugeAdjoint_gaugeDirection`), where `Δ⁺ = -div grad` is the nonnegative
Laplacian, with energy `∫ f · d₀* d₀ f dV = 4 ∫ |grad f|² dV + ∫ |ψ|² f² dV`
(`TauCeti.SeibergWitten.integral_mul_gaugeAdjoint_gaugeDirection`). It is the operator inverted
to construct the local slices `ker d₀*` of the gauge action.

On a closed connected manifold:

* if `ψ` does not vanish identically and `|ψ|²` is smooth, `d₀* d₀` is a linear automorphism of the
  smooth functions (`TauCeti.SeibergWitten.gaugeLaplacianEquiv`): `d₀* d₀ f = g` has exactly one
  smooth solution for every smooth `g`
  (`TauCeti.SeibergWitten.existsUnique_gaugeAdjoint_gaugeDirection_eq`). It is `4` times the
  Schrödinger operator `-Δ + |ψ|² / 4` with a nonnegative potential that does not vanish
  identically (`TauCeti.Manifold.existsUnique_smoothSchrodinger_eq`);
* at a reducible configuration, `ψ = 0`, the operator is `4 Δ⁺`, whose kernel is the constants
  (`TauCeti.SeibergWitten.apply_eq_of_gaugeAdjoint_gaugeDirection_eq_zero`): the constant
  gauge transformations fix the configuration.

The inverse between Sobolev completions `H^(s-1) → H^(s+1)` and the slice theorem built from it
are not treated here.

## Main definitions

* `TauCeti.SeibergWitten.gaugeDirection`: the infinitesimal gauge action
  `d₀ f = (-2 grad f, f • i ψ)`.
* `TauCeti.SeibergWitten.gaugeAdjoint`: its formal adjoint
  `d₀*(X, φ) = 2 div X + Re ⟪i ψ, φ⟫`.
* `TauCeti.SeibergWitten.gaugeLaplacianEquiv`: for `ψ ≠ 0`, the gauge-fixing Laplacian `d₀* d₀` as a
  linear automorphism of the smooth functions.

## Main results

* `TauCeti.SeibergWitten.gaugeAdjoint_gaugeDirection`: `d₀* d₀ f = -4 Δ f + |ψ|² f`.
* `TauCeti.SeibergWitten.integral_inner_gaugeDirection_eq_integral_mul_gaugeAdjoint`: `d₀*` is
  the formal adjoint of `d₀`.
* `TauCeti.SeibergWitten.integral_mul_gaugeAdjoint_gaugeDirection`: the energy identity.
* `TauCeti.SeibergWitten.existsUnique_gaugeAdjoint_gaugeDirection_eq`: for `ψ ≠ 0`, `d₀* d₀` is
  bijective on smooth functions.
* `TauCeti.SeibergWitten.apply_eq_of_gaugeAdjoint_gaugeDirection_eq_zero`: for `ψ = 0`, its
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
def gaugeDirection (ψ : (x : M) → W x) (f : M → ℝ) :
    ((x : M) → TangentSpace I x) × ((x : M) → W x) :=
  ((-2 : ℝ) • mgradient I f, fun x ↦ (f x : ℂ) • (Complex.I • ψ x))

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem gaugeDirection_fst (ψ : (x : M) → W x) (f : M → ℝ) :
    (gaugeDirection I ψ f).1 = (-2 : ℝ) • mgradient I f :=
  (rfl)

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem gaugeDirection_snd (ψ : (x : M) → W x) (f : M → ℝ) (x : M) :
    (gaugeDirection I ψ f).2 x = (f x : ℂ) • (Complex.I • ψ x) :=
  (rfl)

variable (I) in
/-- The formal adjoint `d₀*(X, φ) = 2 div X + Re ⟪i ψ, φ⟫` of the infinitesimal gauge action at a
configuration with spinor `ψ` (`TauCeti.SeibergWitten.gaugeDirection`), for the metric on vector
fields and the real part of the Hermitian metric on spinors. -/
def gaugeAdjoint (ψ : (x : M) → W x) (p : ((x : M) → TangentSpace I x) × ((x : M) → W x))
    (x : M) : ℝ :=
  2 * divergence I p.1 x + Complex.re ⟪Complex.I • ψ x, p.2 x⟫_ℂ

theorem gaugeAdjoint_apply (ψ : (x : M) → W x)
    (p : ((x : M) → TangentSpace I x) × ((x : M) → W x)) (x : M) :
    gaugeAdjoint I ψ p x = 2 * divergence I p.1 x + Complex.re ⟪Complex.I • ψ x, p.2 x⟫_ℂ :=
  (rfl)

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The infinitesimal gauge action is additive on differentiable functions. -/
theorem gaugeDirection_add (ψ : (x : M) → W x) {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ) g) :
    gaugeDirection I ψ (f + g) = gaugeDirection I ψ f + gaugeDirection I ψ g := by
  refine Prod.ext ?_ (funext fun x ↦ ?_)
  · simp [mgradient_add hf hg]
  · simp [add_smul]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The infinitesimal gauge action commutes with multiplication by a real constant. -/
theorem gaugeDirection_smul (ψ : (x : M) → W x) (c : ℝ) (f : M → ℝ) :
    gaugeDirection I ψ (c • f) = c • gaugeDirection I ψ f := by
  refine Prod.ext ?_ (funext fun x ↦ ?_)
  · simp only [gaugeDirection_fst, Prod.smul_fst, mgradient_smul]
    exact smul_comm _ _ _
  · simp [mul_smul, Complex.coe_smul]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem gaugeDirection_zero (ψ : (x : M) → W x) : gaugeDirection I ψ 0 = 0 := by
  simpa using gaugeDirection_smul (I := I) ψ 0 0

/-- The formal adjoint `d₀*` is additive at a point where both vector field components are
differentiable. -/
theorem gaugeAdjoint_add (ψ : (x : M) → W x)
    {p q : ((x : M) → TangentSpace I x) × ((x : M) → W x)} {x : M}
    (hp : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, p.1 y⟩ : TangentBundle I M)) x)
    (hq : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, q.1 y⟩ : TangentBundle I M)) x) :
    gaugeAdjoint I ψ (p + q) x = gaugeAdjoint I ψ p x + gaugeAdjoint I ψ q x := by
  simp only [gaugeAdjoint_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    divergence_add I p.1 q.1 x hp hq, inner_add_right, Complex.add_re]
  ring

/-- The formal adjoint `d₀*` commutes with multiplication by a real constant at a point where the
vector field component is differentiable. -/
theorem gaugeAdjoint_smul (ψ : (x : M) → W x) (c : ℝ)
    {p : ((x : M) → TangentSpace I x) × ((x : M) → W x)} {x : M}
    (hp : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, p.1 y⟩ : TangentBundle I M)) x) :
    gaugeAdjoint I ψ (c • p) x = c * gaugeAdjoint I ψ p x := by
  simp only [gaugeAdjoint_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    divergence_smul I c p.1 x hp, ← Complex.coe_smul, inner_smul_right,
    Complex.re_ofReal_mul]
  ring

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The real pairing of `i ψ` with the spinor component `f • i ψ` of `d₀ f` is `f |ψ|²`. -/
theorem re_inner_I_smul_gaugeDirection_snd (ψ : (x : M) → W x) (f : M → ℝ) (x : M) :
    Complex.re ⟪Complex.I • ψ x, (gaugeDirection I ψ f).2 x⟫_ℂ = ‖ψ x‖ ^ 2 * f x := by
  rw [gaugeDirection_snd, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [norm_smul, mul_comm, ← Complex.ofReal_pow]

/-- **The gauge-fixing Laplacian.** For a `C²` function `f`, `d₀* d₀ f = -4 Δ f + |ψ|² f`, that is
`4 Δ⁺ f + |ψ|² f` with the nonnegative Laplacian `Δ⁺ = -div grad`. -/
theorem gaugeAdjoint_gaugeDirection (ψ : (x : M) → W x) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    gaugeAdjoint I ψ (gaugeDirection I ψ f) x =
      -4 * laplaceBeltrami I f x + ‖ψ x‖ ^ 2 * f x := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hgrad : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M))
      x :=
    ((contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) x).mdifferentiableAt one_ne_zero
  have hdiv := divergence_smul (I := I) (-2 : ℝ) (mgradient I f) x hgrad
  rw [gaugeAdjoint_apply, re_inner_I_smul_gaugeDirection_snd, gaugeDirection_fst, hdiv,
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
theorem integral_inner_gaugeDirection_eq_integral_mul_gaugeAdjoint (ψ : (x : M) → W x)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {φ : (x : M) → W x} (hφ : Continuous fun x ↦ Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ) :
    ∫ x, (inner ℝ ((gaugeDirection I ψ f).1 x) (X x) +
        Complex.re ⟪(gaugeDirection I ψ f).2 x, φ x⟫_ℂ) ∂riemannianVolume I M =
      ∫ x, f x * gaugeAdjoint I ψ (X, φ) x ∂riemannianVolume I M := by
  set ν := riemannianVolume I M
  -- The vector part: `∫ ⟨-2 grad f, X⟩ = -2 ∫ df(X) = 2 ∫ f div X`.
  have hdiv : ∫ x, f x * divergence I X x ∂ν = -∫ x, inner ℝ (mgradient I f x) (X x) ∂ν := by
    simp only [inner_mgradient]
    exact integral_mul_divergence hf (HasCompactSupport.of_compactSpace f) hX
  have hvec (x : M) : inner ℝ ((gaugeDirection I ψ f).1 x) (X x) =
      -2 * inner ℝ (mgradient I f x) (X x) := by
    rw [gaugeDirection_fst, Pi.smul_apply, real_inner_smul_left]
  -- The spinor part: `Re ⟪f • i ψ, φ⟫ = f Re ⟪i ψ, φ⟫`.
  have hspin (x : M) : Complex.re ⟪(gaugeDirection I ψ f).2 x, φ x⟫_ℂ =
      f x * Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ := by
    rw [gaugeDirection_snd, inner_smul_left]
    simp
  -- `df(X) = div (f X) - f div X` is continuous.
  have hgradX : Continuous fun x ↦ inner ℝ (mgradient I f x) (X x) := by
    have hfX := continuous_divergence (hf.smul_section hX)
    refine (hfX.sub (hf.continuous.mul (continuous_divergence hX))).congr fun x ↦ ?_
    rw [Pi.sub_apply, Pi.mul_apply, divergence_smul_function I f X x
      (hf.mdifferentiableAt one_ne_zero) (hX.mdifferentiableAt one_ne_zero), inner_mgradient]
    ring
  have hfR : Continuous fun x ↦ f x * Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ := hf.continuous.mul hφ
  have hfdiv : Continuous fun x ↦ f x * divergence I X x :=
    hf.continuous.mul (continuous_divergence hX)
  have hrhs (x : M) : f x * gaugeAdjoint I ψ (X, φ) x =
      2 * (f x * divergence I X x) + f x * Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ := by
    rw [gaugeAdjoint_apply]
    ring
  simp only [hvec, hspin, hrhs]
  have h₁ : Integrable (fun x ↦ -2 * inner ℝ (mgradient I f x) (X x)) ν :=
    (continuous_const.mul hgradX).integrable_of_compactSpace
  have h₂ : Integrable (fun x ↦ 2 * (f x * divergence I X x)) ν :=
    (continuous_const.mul hfdiv).integrable_of_compactSpace
  have h₃ : Integrable (fun x ↦ f x * Complex.re ⟪Complex.I • ψ x, φ x⟫_ℂ) ν :=
    hfR.integrable_of_compactSpace
  rw [integral_add h₁ h₃, integral_add h₂ h₃, integral_const_mul, integral_const_mul, hdiv]
  ring

/-- **The energy of the gauge-fixing Laplacian.** On a closed manifold, for a `C²` function `f` and
a spinor field `ψ` with `|ψ|²` continuous,
`∫ f · d₀* d₀ f dV = 4 ∫ |grad f|² dV + ∫ |ψ|² f² dV`. -/
theorem integral_mul_gaugeAdjoint_gaugeDirection {ψ : (x : M) → W x}
    (hψ : Continuous fun x ↦ ‖ψ x‖ ^ 2) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∫ x, f x * gaugeAdjoint I ψ (gaugeDirection I ψ f) x ∂riemannianVolume I M =
      4 * ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖ψ x‖ ^ 2 * f x ^ 2 ∂riemannianVolume I M := by
  set ν := riemannianVolume I M
  have hc := HasCompactSupport.of_compactSpace f
  have hGreen := integral_mul_laplaceBeltrami (hf.of_le one_le_two) hc hf
  simp only [real_inner_self_eq_norm_sq] at hGreen
  have hΔ : Integrable (fun x ↦ f x * laplaceBeltrami I f x) ν :=
    (hf.continuous.mul (continuous_laplaceBeltrami hf)).integrable_of_compactSpace
  have hψf : Integrable (fun x ↦ ‖ψ x‖ ^ 2 * f x ^ 2) ν :=
    (hψ.mul (hf.continuous.pow 2)).integrable_of_compactSpace
  have hpt (x : M) : f x * gaugeAdjoint I ψ (gaugeDirection I ψ f) x =
      -4 * (f x * laplaceBeltrami I f x) + ‖ψ x‖ ^ 2 * f x ^ 2 := by
    rw [gaugeAdjoint_gaugeDirection ψ hf]
    ring
  simp only [hpt]
  rw [integral_add (hΔ.const_mul (-4)) hψf, integral_const_mul, hGreen]
  ring

end Integral

section Kernel

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [PreconnectedSpace M]

/-- **The kernel at a reducible configuration.** On a closed connected manifold, at the zero spinor
`d₀* d₀ = 4 Δ⁺`, and a `C²` function `f` with `d₀* d₀ f = 0` is constant. -/
theorem apply_eq_of_gaugeAdjoint_gaugeDirection_eq_zero {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (h : ∀ x, gaugeAdjoint I (0 : (x : M) → W x) (gaugeDirection I 0 f) x = 0) (x y : M) :
    f x = f y := by
  refine apply_eq_of_laplaceBeltrami_eq_zero hf (fun z ↦ ?_) x y
  have hz := h z
  rw [gaugeAdjoint_gaugeDirection _ hf] at hz
  simp only [Pi.zero_apply, norm_zero] at hz
  linarith

end Kernel

section Inverse

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [PreconnectedSpace M]

variable (I M) in
/-- The **gauge-fixing Laplacian** `d₀* d₀` as a linear automorphism of the smooth functions on a
closed connected manifold, at a spinor field `ψ` that does not vanish identically and has `|ψ|²`
smooth. It is `4` times the Schrödinger operator `-Δ + |ψ|² / 4`
(`TauCeti.Manifold.smoothSchrodingerEquiv`). -/
def gaugeLaplacianEquiv {ψ : (x : M) → W x} (hψ : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ ‖ψ x‖ ^ 2)
    (hψ₀ : ∃ x, ψ x ≠ 0) : C^∞⟮I, M; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  (smoothSchrodingerEquiv I M ((4 : ℝ)⁻¹ • ⟨fun x ↦ ‖ψ x‖ ^ 2, hψ⟩)
      (fun x ↦ mul_nonneg (inv_nonneg.2 zero_le_four) (sq_nonneg ‖ψ x‖))
      (hψ₀.imp fun _ hx ↦
        mul_ne_zero (inv_ne_zero four_ne_zero) (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)))).trans
    (LinearEquiv.smulOfNeZero ℝ _ 4 four_ne_zero)

/-- The automorphism `TauCeti.SeibergWitten.gaugeLaplacianEquiv` is `d₀* d₀`. -/
@[simp]
theorem gaugeLaplacianEquiv_apply {ψ : (x : M) → W x}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ ‖ψ x‖ ^ 2) (hψ₀ : ∃ x, ψ x ≠ 0) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    gaugeLaplacianEquiv I M hψ hψ₀ f x = gaugeAdjoint I ψ (gaugeDirection I ψ f) x := by
  rw [gaugeAdjoint_gaugeDirection ψ (f.contMDiff.of_le (by simp))]
  simp only [gaugeLaplacianEquiv, LinearEquiv.trans_apply, coe_smoothSchrodingerEquiv,
    LinearEquiv.smulOfNeZero_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smoothSchrodinger_apply,
    smul_eq_mul]
  -- The potential `4⁻¹ • ⟨|ψ|², hψ⟩` takes the value `4⁻¹ * |ψ x|²` by definition. No rewrite
  -- reaches it: the anonymous constructor elaborates to a `Subtype.mk` whose type is the
  -- underlying subtype instead of `C^∞⟮I, M; ℝ⟯`, so `ContMDiffMap.coe_smul` and
  -- `ContMDiffMap.coeFn_mk` fail to match it at instance transparency.
  change 4 * (-laplaceBeltrami I f x + 4⁻¹ * ‖ψ x‖ ^ 2 * f x) = _
  ring

/-- The inverse of the gauge-fixing Laplacian solves `d₀* d₀ f = g`. -/
@[simp]
theorem gaugeAdjoint_gaugeDirection_gaugeLaplacianEquiv_symm {ψ : (x : M) → W x}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ ‖ψ x‖ ^ 2) (hψ₀ : ∃ x, ψ x ≠ 0) (g : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    gaugeAdjoint I ψ (gaugeDirection I ψ ((gaugeLaplacianEquiv I M hψ hψ₀).symm g)) x = g x := by
  rw [← gaugeLaplacianEquiv_apply hψ hψ₀, LinearEquiv.apply_symm_apply]

/-- **The gauge-fixing Laplacian is invertible at an irreducible configuration.** On a closed
connected manifold, let the spinor field `ψ` not vanish identically, with `|ψ|²` smooth. Then for
every smooth function `g` there is exactly one smooth function `f` with `d₀* d₀ f = g`. -/
theorem existsUnique_gaugeAdjoint_gaugeDirection_eq {ψ : (x : M) → W x}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ ‖ψ x‖ ^ 2) (hψ₀ : ∃ x, ψ x ≠ 0) (g : C^∞⟮I, M; ℝ⟯) :
    ∃! f : C^∞⟮I, M; ℝ⟯, ∀ x, gaugeAdjoint I ψ (gaugeDirection I ψ f) x = g x := by
  refine ⟨_, gaugeAdjoint_gaugeDirection_gaugeLaplacianEquiv_symm hψ hψ₀ g, fun f hf ↦ ?_⟩
  rw [LinearEquiv.eq_symm_apply]
  exact ContMDiffMap.ext fun x ↦ by rw [gaugeLaplacianEquiv_apply, hf]

end Inverse

end TauCeti.SeibergWitten
