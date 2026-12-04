/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Pseudodifferential.Kernel
public import TauCeti.Analysis.Pseudodifferential.SchwartzKernel
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# The displacement kernel of a pseudodifferential operator

Let `a` be a symbol of order `m` on `ℝⁿ` with values in `V →L[ℂ] W`. Formally the Schwartz kernel
of its Kohn–Nirenberg quantization is

`K_a(x, y) = (2π)⁻ⁿ ∫ exp(i ⟪x - y, ξ⟫) a(x, ξ) dξ = k_x(x - y)`,

where, at each position `x`, the **displacement kernel** `k_x` is the inverse Fourier transform of
the angular-frequency slice `ζ ↦ a(x, 2πζ)`. That slice has temperate growth
(`TauCeti.Symbol.hasTemperateGrowth_coefficient_frequency`), so `k_x` is a tempered distribution
with values in `V →L[ℂ] W` for every symbol, of every order
(`TauCeti.Symbol.displacementKernel`). This file proves that it is the kernel of `Op(a)` in the
displacement variable `z = x - y`, and that its Fourier transform is the symbol:

* **Fourier transform.** The Fourier transform of `k_x` is the function `ζ ↦ a(x, 2πζ)`, that is
  `a(x, ξ)` in the angular frequency `ξ = 2πζ` (`TauCeti.Symbol.fourier_displacementKernel`), and
  this characterizes `k_x` (`TauCeti.Symbol.eq_displacementKernel_iff`).
* **The operator.** For a Schwartz function `ψ` and `v ∈ V`,
  `Op(a)(ψ v)(x) = k_x(z ↦ ψ(x - z)) v`
  (`TauCeti.Symbol.quantizeSchwartzValue_eq_displacementKernel_apply`), and these values determine
  `k_x` (`TauCeti.Symbol.eq_displacementKernel_of_forall`).
* **The Schwartz kernel.** For real test functions `φ`, `ψ` and `v ∈ V`, the Schwartz kernel pairs
  with `φ ⊗ ψ` as `K_a(φ ⊗ ψ) v = ∫ φ(x) k_x(z ↦ ψ(x - z)) v dx`
  (`TauCeti.Symbol.schwartzKernel_prodSMulCLM_apply_eq_integral_displacementKernel`): in the
  displacement variable, `K_a(x, x - z)` is `k_x(z)`.
* **Vanishing.** Hence `k_x = 0` exactly when `a(x, ξ) = 0` for every `ξ`
  (`TauCeti.Symbol.displacementKernel_eq_zero_iff`).
* **Order below `-n`.** For `m < -n` the displacement kernel is the function
  `z ↦ K_a(x, x - z)` given by the absolutely convergent kernel `TauCeti.quantizationKernel`
  (`TauCeti.Symbol.displacementKernel_apply_eq_integral_quantizationKernel`).

The displacement kernel is linear in the symbol (`TauCeti.Symbol.displacementKernel_add`,
`TauCeti.Symbol.displacementKernel_neg`, `TauCeti.Symbol.displacementKernel_sub`,
`TauCeti.Symbol.displacementKernel_smul`) and only depends on its coefficient, across orders
(`TauCeti.Symbol.displacementKernel_congr`).

The identity for the operator is a computation with the Fourier transform: the inverse Fourier
transform of `z ↦ ψ(x - z)` at `ζ` is `exp(2πi ⟪ζ, x⟫) 𝓕ψ(ζ)`, which is exactly the factor
multiplying `a(x, 2πζ)` in `Op(a)(ψ v)(x) = ∫ exp(2πi ⟪ζ, x⟫) a(x, 2πζ) 𝓕(ψ v)(ζ) dζ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1.
* R. Melrose, *Introduction to Microlocal Analysis*, lecture notes (2003), §1.7, Corollary 1.1
  (Fourier injectivity on tempered distributions).
* S. Dyatlov, *Notes on pseudodifferential operators*, Lecture 7.
-/

public section

noncomputable section

open MeasureTheory Real SchwartzMap TemperedDistribution TopologicalSpace TestFunction
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap Distributions

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The **displacement kernel** `k_x` of a symbol `a` at the position `x`: the inverse Fourier
transform of the angular-frequency slice `ζ ↦ a(x, 2πζ)`, a tempered distribution with values in
`V →L[ℂ] W`. In the displacement variable `z = x - y`, it is the Schwartz kernel of `Op(a)`:
`Op(a)(ψ v)(x) = k_x(z ↦ ψ(x - z)) v`
(`TauCeti.Symbol.quantizeSchwartzValue_eq_displacementKernel_apply`). -/
def displacementKernel (a : Symbol n V W m) (x : CoordinateSpace n) :
    𝓢'(CoordinateSpace n, V →L[ℂ] W) :=
  𝓕⁻ (a.hasTemperateGrowth_coefficient_two_pi_smul x).toTemperedDistribution

/-- Testing the displacement kernel on `φ` pairs the inverse Fourier transform of `φ` with the
angular-frequency slice. -/
@[simp]
theorem displacementKernel_apply (a : Symbol n V W m) (x : CoordinateSpace n)
    (φ : 𝓢(CoordinateSpace n, ℂ)) :
    a.displacementKernel x φ = ∫ ζ, 𝓕⁻ φ ζ • a.coefficient (x, (2 * π) • ζ) := by
  rw [displacementKernel, TemperedDistribution.fourierInv_apply]
  exact Function.HasTemperateGrowth.toTemperedDistribution_apply _ _ _

/-- **The Fourier transform of the displacement kernel** is the function `ζ ↦ a(x, 2πζ)`, which is
the symbol `a(x, ξ)` in the angular frequency `ξ = 2πζ`. -/
theorem fourier_displacementKernel (a : Symbol n V W m) (x : CoordinateSpace n) :
    𝓕 (a.displacementKernel x) =
      (a.hasTemperateGrowth_coefficient_two_pi_smul x).toTemperedDistribution :=
  FourierTransform.fourier_fourierInv_eq _

/-- The displacement kernel is the only tempered distribution whose Fourier transform is the
angular-frequency slice `ζ ↦ a(x, 2πζ)`. -/
theorem eq_displacementKernel_iff {a : Symbol n V W m} {x : CoordinateSpace n}
    {T : 𝓢'(CoordinateSpace n, V →L[ℂ] W)} :
    T = a.displacementKernel x ↔
      𝓕 T = (a.hasTemperateGrowth_coefficient_two_pi_smul x).toTemperedDistribution := by
  refine ⟨fun h ↦ h ▸ a.fourier_displacementKernel x, fun h ↦ ?_⟩
  rw [displacementKernel, ← h, FourierTransform.fourierInv_fourier_eq]

/-- The displacement kernel only depends on the coefficient of the symbol, across orders. -/
theorem displacementKernel_congr {m' : ℝ} {a : Symbol n V W m} {b : Symbol n V W m'}
    (h : a.coefficient = b.coefficient) (x : CoordinateSpace n) :
    a.displacementKernel x = b.displacementKernel x := by
  ext φ
  simp [h]

/-- The integrand `ζ ↦ g(ζ) a(x, 2πζ)` pairing a Schwartz function with the angular-frequency
slice is integrable. -/
private theorem integrable_smul_coefficient (a : Symbol n V W m) (x : CoordinateSpace n)
    (g : 𝓢(CoordinateSpace n, ℂ)) :
    Integrable fun ζ ↦ g ζ • a.coefficient (x, (2 * π) • ζ) := by
  simpa [SchwartzMap.bilinLeftCLM_apply] using (bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ)
    (a.hasTemperateGrowth_coefficient_two_pi_smul x) g).integrable (μ := volume)

/-- The zero symbol has zero displacement kernel. -/
@[simp]
theorem displacementKernel_zero (x : CoordinateSpace n) :
    (0 : Symbol n V W m).displacementKernel x = 0 := by
  ext φ
  simp

/-- The displacement kernel is additive in the symbol. -/
@[simp]
theorem displacementKernel_add (a b : Symbol n V W m) (x : CoordinateSpace n) :
    (a + b).displacementKernel x = a.displacementKernel x + b.displacementKernel x := by
  ext φ : 1
  simp only [displacementKernel_apply, coefficient_add, Pi.add_apply, smul_add, add_apply]
  exact integral_add (integrable_smul_coefficient a x _) (integrable_smul_coefficient b x _)

/-- The displacement kernel of `-a` is the negative of that of `a`. -/
@[simp]
theorem displacementKernel_neg (a : Symbol n V W m) (x : CoordinateSpace n) :
    (-a).displacementKernel x = -a.displacementKernel x := by
  ext φ : 1
  simp only [displacementKernel_apply, coefficient_neg, Pi.neg_apply, smul_neg, neg_apply]
  exact integral_neg _

/-- The displacement kernel is subtractive in the symbol. -/
@[simp]
theorem displacementKernel_sub (a b : Symbol n V W m) (x : CoordinateSpace n) :
    (a - b).displacementKernel x = a.displacementKernel x - b.displacementKernel x := by
  rw [sub_eq_add_neg, displacementKernel_add, displacementKernel_neg, ← sub_eq_add_neg]

/-- The displacement kernel is homogeneous in the symbol. -/
@[simp]
theorem displacementKernel_smul (c : ℂ) (a : Symbol n V W m) (x : CoordinateSpace n) :
    (c • a).displacementKernel x = c • a.displacementKernel x := by
  ext φ : 1
  simp only [displacementKernel_apply, coefficient_smul, Pi.smul_apply, smul_apply]
  simp_rw [smul_comm _ c]
  exact integral_smul c _

/-- **The displacement kernel vanishes exactly where the symbol does.** At a position `x`,
`k_x = 0` if and only if `a(x, ξ) = 0` for every frequency `ξ`. -/
theorem displacementKernel_eq_zero_iff [CompleteSpace W] {a : Symbol n V W m}
    {x : CoordinateSpace n} :
    a.displacementKernel x = 0 ↔ ∀ ξ, a.coefficient (x, ξ) = 0 := by
  refine ⟨fun h ξ ↦ ?_, fun h ↦ ?_⟩
  · -- The Fourier transform `ζ ↦ a(x, 2πζ)` of `k_x` pairs to zero with every Schwartz function.
    have hT := a.fourier_displacementKernel x
    rw [h, FourierTransform.fourier_zero] at hT
    set G : CoordinateSpace n → ℂ →L[ℂ] (V →L[ℂ] W) :=
      fun ζ ↦ ContinuousLinearMap.toSpanSingleton ℂ (a.coefficient (x, (2 * π) • ζ))
    have hG : Continuous G :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := V →L[ℂ] W)).continuous.comp
        (a.hasTemperateGrowth_coefficient_two_pi_smul x).1.continuous
    have hzero := eq_zero_of_forall_integral_apply_eq_zero (μ := volume) hG (fun g ↦ by
      simpa [G] using congr($hT g).symm) ((2 * π)⁻¹ • ξ)
    have h2π : (2 * π) • (2 * π)⁻¹ • ξ = ξ := smul_inv_smul₀ two_pi_pos.ne' ξ
    have h1 := congr($hzero 1)
    simp only [G, ContinuousLinearMap.toSpanSingleton_apply, one_smul, h2π,
      zero_apply] at h1
    exact h1
  · ext φ
    simp [h]

/-- Testing the displacement kernel on `φ` and applying it to `v` integrates `v` against the
angular-frequency slice. -/
theorem displacementKernel_apply_apply (a : Symbol n V W m) (x : CoordinateSpace n)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (v : V) :
    a.displacementKernel x φ v = ∫ ζ, 𝓕⁻ φ ζ • a.coefficient (x, (2 * π) • ζ) v := by
  rw [displacementKernel_apply, ContinuousLinearMap.integral_apply
    (integrable_smul_coefficient a x _)]
  simp only [smul_apply]

variable [CompleteSpace V]

/-- **The displacement kernel is the kernel of `Op(a)` in the displacement variable.** For a
Schwartz function `ψ`, a vector `v ∈ V` and the Schwartz function `u = ψ v`, the quantization
`Op(a) u (x)` is `k_x` tested on `z ↦ ψ(x - z)`, applied to `v`. -/
theorem quantizeSchwartzValue_eq_displacementKernel_apply (a : Symbol n V W m)
    (x : CoordinateSpace n) {ψ φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : ∀ z, φ z = ψ (x - z)) (v : V)
    {u : 𝓢(CoordinateSpace n, V)} (hu : ∀ y, u y = ψ y • v) :
    quantizeSchwartzValue a.coefficient u x = a.displacementKernel x φ v := by
  -- `φ` is the reflected translate of `ψ`, whose inverse Fourier transform is modulated.
  have hφ' : φ = reflectTranslateCLM ℂ x ψ := by
    ext z
    simp [hφ]
  have hfu (ζ : CoordinateSpace n) : 𝓕 u ζ = 𝓕 ψ ζ • v := by
    rw [SchwartzMap.fourier_coe, show ⇑u = fun y ↦ ψ y • v from funext hu,
      TauCeti.fourier_smul_const, SchwartzMap.fourier_coe]
  rw [displacementKernel_apply_apply, quantizeSchwartzValue_def]
  congr 1 with ζ
  simp [hfu, hφ', fourierInv_reflectTranslateCLM_apply, Circle.smul_def, mul_smul]

/-- `Op(a)(ψ v)(x) = k_x(φ) v` for the Schwartz function `ψ(y) = φ(x - y)`, written as the
reflected translate of `φ`. -/
theorem quantizeSchwartzValue_reflectTranslateCLM_eq_displacementKernel_apply
    (a : Symbol n V W m) (x : CoordinateSpace n) (φ : 𝓢(CoordinateSpace n, ℂ)) (v : V) :
    quantizeSchwartzValue a.coefficient ((reflectTranslateCLM ℂ x φ).postcompCLM
      (ContinuousLinearMap.toSpanSingleton ℂ v)) x = a.displacementKernel x φ v :=
  a.quantizeSchwartzValue_eq_displacementKernel_apply x (ψ := reflectTranslateCLM ℂ x φ) (by simp)
    v (by simp)

/-- **Uniqueness of the displacement kernel.** A tempered distribution `T` with
`Op(a)(ψ v)(x) = T(z ↦ ψ(x - z)) v` for every Schwartz function `ψ` and every `v ∈ V` is the
displacement kernel `k_x`. -/
theorem eq_displacementKernel_of_forall {a : Symbol n V W m} {x : CoordinateSpace n}
    {T : 𝓢'(CoordinateSpace n, V →L[ℂ] W)}
    (h : ∀ (ψ φ : 𝓢(CoordinateSpace n, ℂ)), (∀ z, φ z = ψ (x - z)) → ∀ (v : V)
      (u : 𝓢(CoordinateSpace n, V)), (∀ y, u y = ψ y • v) →
        quantizeSchwartzValue a.coefficient u x = T φ v) :
    T = a.displacementKernel x := by
  ext φ v
  -- Test on `ψ(y) = φ(x - y)`, so that `φ(z) = ψ(x - z)`.
  rw [← a.quantizeSchwartzValue_reflectTranslateCLM_eq_displacementKernel_apply x φ v]
  exact (h (reflectTranslateCLM ℂ x φ) φ (by simp) v _ (by simp)).symm

variable [CompleteSpace W]

/-- **The Schwartz kernel in the displacement variable.** For real test functions `φ`, `ψ` and
`v ∈ V`, the Schwartz kernel of `Op(a)` pairs with `φ ⊗ ψ` as
`K_a(φ ⊗ ψ) v = ∫ φ(x) k_x(z ↦ ψ(x - z)) v dx`, where `ψ'` is `ψ` read as a complex Schwartz
function. Formally, `K_a(x, x - z) = k_x(z)`. -/
theorem schwartzKernel_prodSMulCLM_apply_eq_integral_displacementKernel (a : Symbol n V W m)
    (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V) {ψ' : 𝓢(CoordinateSpace n, ℂ)}
    (hψ : ∀ y, ψ' y = ψ y) :
    a.schwartzKernel (prodSMulCLM ψ (Set.subset_univ _) φ) v =
      ∫ x, φ x • a.displacementKernel x (reflectTranslateCLM ℂ x ψ') v := by
  have hu (y : CoordinateSpace n) :
      ψ'.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) y = ψ y • v := by
    simp [hψ, Complex.coe_smul]
  rw [a.schwartzKernel_prodSMulCLM_apply φ ψ v hu]
  congr 1 with x
  congr 1
  exact a.quantizeSchwartzValue_eq_displacementKernel_apply x (ψ := ψ') (by simp) v (by simp)

/-- **Order below `-n`.** For a symbol of order `m < -n`, the displacement kernel at `x` is the
function `z ↦ K_a(x, x - z)` given by the absolutely convergent kernel
`TauCeti.quantizationKernel`. -/
theorem displacementKernel_apply_eq_integral_quantizationKernel (a : Symbol n V W m)
    (hm : m < -n) (x : CoordinateSpace n) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    a.displacementKernel x φ = ∫ z, φ z • quantizationKernel a.coefficient x (x - z) := by
  have ha := a.integrable_coefficient hm x
  -- The kernel `z ↦ K_a(x, x - z)` is continuous and bounded, so its product with `φ` is
  -- integrable.
  have hK : Continuous fun z ↦ quantizationKernel a.coefficient x (x - z) :=
    (continuous_quantizationKernel_right ha).comp (continuous_sub_left x)
  have hint : Integrable fun z ↦ φ z • quantizationKernel a.coefficient x (x - z) := by
    refine (φ.integrable.norm.mul_const (((2 * π) ^ Module.finrank ℝ (CoordinateSpace n))⁻¹ *
      ∫ ξ, ‖a.coefficient (x, ξ)‖)).mono' (φ.continuous.smul hK).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_quantizationKernel_le a.coefficient x (x - z))
      (norm_nonneg _)
  ext v
  -- Write `k_x(φ) v` as `Op(a)(ψ v)(x)` for `ψ(y) = φ(x - y)`, use the kernel representation of
  -- `Op(a)`, and substitute `y = x - z`.
  rw [← a.quantizeSchwartzValue_reflectTranslateCLM_eq_displacementKernel_apply x φ v,
    quantizeSchwartzValue_eq_integral_quantizationKernel ha,
    ContinuousLinearMap.integral_apply hint]
  have h := integral_sub_left_eq_self
    (fun z ↦ φ z • quantizationKernel a.coefficient x (x - z) v) volume x
  simp only [sub_sub_cancel] at h
  simp only [smul_apply]
  rw [← h]
  congr 1 with y
  simp

end Symbol

end TauCeti
