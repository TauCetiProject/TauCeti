/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Kernel
public import TauCeti.Analysis.Pseudodifferential.SchwartzKernel
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth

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

/-- The frequency slice `ξ ↦ a(x, ξ)` of a symbol at a single position `x` has temperate growth:
its `k`-th derivative is bounded by `C ⟨ξ⟩ ^ (m - k)`. -/
theorem hasTemperateGrowth_coefficient_frequency (a : Symbol n V W m) (x : CoordinateSpace n) :
    (fun ξ ↦ a.coefficient (x, ξ)).HasTemperateGrowth := by
  have hc : ContDiff ℝ ∞ fun ξ ↦ a.coefficient (x, ξ) :=
    a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)
  refine .of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow (m := m) hc fun p ↦ ?_
  choose C _ hC using fun β : List (Fin n) ↦ a.exists_bound {x} isCompact_singleton [] β
  refine ⟨∑ r : Fin p → Fin n, C (List.ofFn r), fun ξ ↦ ?_⟩
  refine (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1 hc p) ξ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simpa only [mixedDeriv_def, coordinateDeriv_nil, List.length_ofFn] using
    hC (List.ofFn r) x rfl ξ

/-- The angular-frequency slice `ζ ↦ a(x, 2πζ)` of a symbol has temperate growth. -/
theorem hasTemperateGrowth_coefficient_two_pi_smul (a : Symbol n V W m) (x : CoordinateSpace n) :
    (fun ζ : CoordinateSpace n ↦ a.coefficient (x, (2 * π) • ζ)).HasTemperateGrowth :=
  (a.hasTemperateGrowth_coefficient_frequency x).comp
    ((2 * π) • ContinuousLinearMap.id ℝ (CoordinateSpace n)).hasTemperateGrowth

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
theorem displacementKernel_apply (a : Symbol n V W m) (x : CoordinateSpace n)
    (φ : 𝓢(CoordinateSpace n, ℂ)) :
    a.displacementKernel x φ = ∫ ζ, 𝓕⁻ φ ζ • a.coefficient (x, (2 * π) • ζ) :=
  (rfl)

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
  simp only [displacementKernel_apply, h]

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
  simp [displacementKernel_apply]

/-- The displacement kernel is additive in the symbol. -/
@[simp]
theorem displacementKernel_add (a b : Symbol n V W m) (x : CoordinateSpace n) :
    (a + b).displacementKernel x = a.displacementKernel x + b.displacementKernel x := by
  ext φ : 1
  simp only [displacementKernel_apply, coefficient_add, Pi.add_apply, smul_add, add_apply]
  exact integral_add (integrable_smul_coefficient a x _) (integrable_smul_coefficient b x _)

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
    simp [displacementKernel_apply, h]

/-- Testing the displacement kernel on `φ` and applying it to `v` integrates `v` against the
angular-frequency slice. -/
theorem displacementKernel_apply_apply (a : Symbol n V W m) (x : CoordinateSpace n)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (v : V) :
    a.displacementKernel x φ v = ∫ ζ, 𝓕⁻ φ ζ • a.coefficient (x, (2 * π) • ζ) v := by
  rw [displacementKernel_apply, ContinuousLinearMap.integral_apply
    (integrable_smul_coefficient a x _)]
  simp only [smul_apply]

variable [CompleteSpace V]

/-- The inverse Fourier transform of `z ↦ ψ(x - z)` is `ζ ↦ exp(2πi ⟪ζ, x⟫) 𝓕ψ(ζ)`. -/
private theorem fourierInv_apply_eq_fourierChar_smul_fourier {x : CoordinateSpace n}
    {ψ φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : ∀ z, φ z = ψ (x - z)) (ζ : CoordinateSpace n) :
    𝓕⁻ φ ζ = 𝐞 ⟪ζ, x⟫ • 𝓕 ψ ζ := by
  -- `φ` is the reflection `z ↦ ψ(-z)` translated by `x`, and translation becomes modulation.
  set ψ' := compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ
  have hφ' : φ = compSubConstCLM ℂ x ψ' := by
    ext z
    simp [ψ', hφ]
  have hψ' : 𝓕 ψ' (-ζ) = 𝓕 ψ ζ := by
    have h : ⇑ψ' = fun z ↦ ψ (-z) := by
      ext z
      simp [ψ']
    rw [SchwartzMap.fourier_coe, h, ← Real.fourierInv_eq_fourier_comp_neg,
      Real.fourierInv_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe]
  rw [hφ', fourierInv_apply_eq_fourier_neg, fourier_compSubConstCLM_apply, hψ', inner_neg_right,
    neg_neg, real_inner_comm]

/-- **The displacement kernel is the kernel of `Op(a)` in the displacement variable.** For a
Schwartz function `ψ`, a vector `v ∈ V` and the Schwartz function `u = ψ v`, the quantization
`Op(a) u (x)` is `k_x` tested on `z ↦ ψ(x - z)`, applied to `v`. -/
theorem quantizeSchwartzValue_eq_displacementKernel_apply (a : Symbol n V W m)
    (x : CoordinateSpace n) {ψ φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : ∀ z, φ z = ψ (x - z)) (v : V)
    {u : 𝓢(CoordinateSpace n, V)} (hu : ∀ y, u y = ψ y • v) :
    quantizeSchwartzValue a.coefficient u x = a.displacementKernel x φ v := by
  have hfu (ζ : CoordinateSpace n) : 𝓕 u ζ = 𝓕 ψ ζ • v := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq, hu, Circle.smul_def, ← smul_assoc]
    exact integral_smul_const _ v
  rw [displacementKernel_apply_apply, quantizeSchwartzValue_def]
  congr 1 with ζ
  rw [hfu, fourierInv_apply_eq_fourierChar_smul_fourier hφ, ContinuousLinearMap.map_smul,
    Circle.smul_def, Circle.smul_def, smul_eq_mul]
  exact (mul_smul _ _ _).symm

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
  set ψ := compSubConstCLM ℂ x (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ)
  have hφ (z : CoordinateSpace n) : φ z = ψ (x - z) := by
    simp [ψ]
  have hu (y : CoordinateSpace n) :
      ψ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) y = ψ y • v := by
    simp
  rw [← h ψ φ hφ v _ hu, a.quantizeSchwartzValue_eq_displacementKernel_apply x hφ v hu]

variable [CompleteSpace W]

/-- **The Schwartz kernel in the displacement variable.** For real test functions `φ`, `ψ` and
`v ∈ V`, the Schwartz kernel of `Op(a)` pairs with `φ ⊗ ψ` as
`K_a(φ ⊗ ψ) v = ∫ φ(x) k_x(z ↦ ψ(x - z)) v dx`, where `ψ'` is `ψ` read as a complex Schwartz
function. Formally, `K_a(x, x - z) = k_x(z)`. -/
theorem schwartzKernel_prodSMulCLM_apply_eq_integral_displacementKernel (a : Symbol n V W m)
    (φ ψ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (v : V) {ψ' : 𝓢(CoordinateSpace n, ℂ)}
    (hψ : ∀ y, ψ' y = ψ y) :
    a.schwartzKernel (prodSMulCLM ψ (Set.subset_univ _) φ) v =
      ∫ x, φ x • a.displacementKernel x
        (compSubConstCLM ℂ x (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) ψ'))
        v := by
  have hu (y : CoordinateSpace n) :
      ψ'.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) y = ψ y • v := by
    simp [hψ, Complex.coe_smul]
  rw [a.schwartzKernel_prodSMulCLM_apply φ ψ v hu]
  congr 1 with x
  congr 1
  exact a.quantizeSchwartzValue_eq_displacementKernel_apply x (ψ := ψ') (fun z ↦ by simp) v
    (fun y ↦ by simp)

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
  set ψ := compSubConstCLM ℂ x (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ)
  have hψ (y : CoordinateSpace n) : ψ y = φ (x - y) := by
    simp [ψ]
  have hu (y : CoordinateSpace n) :
      ψ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v) y = ψ y • v := by
    simp
  rw [← a.quantizeSchwartzValue_eq_displacementKernel_apply x (fun z ↦ by rw [hψ, sub_sub_cancel])
    v hu, quantizeSchwartzValue_eq_integral_quantizationKernel ha,
    ContinuousLinearMap.integral_apply hint]
  have h := integral_sub_left_eq_self
    (fun z ↦ φ z • quantizationKernel a.coefficient x (x - z) v) volume x
  simp only [sub_sub_cancel] at h
  simp only [smul_apply]
  rw [← h]
  congr 1 with y
  rw [hu, map_smul, hψ]

end Symbol

end TauCeti
