/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier

/-!
# Quantization of coefficients that depend on one factor of a product

Let `E` and `D` be finite-dimensional real inner product spaces and `a(x, ξ)` a coefficient on
`E × E`, for instance the symbol of an operator `P = Op(a)` on `E`. On the Euclidean product
`WithLp 2 (E × D)` the coefficient `(z, ζ) ↦ a(z₁, ζ₁)`, which ignores the second position and
the second frequency, is the coefficient of the amplified operator `P ⊗ 1`. This file shows that
its quantization is `P` acting in the first variable, with the second variable as a parameter:

`Op(a ∘ (fst × fst)) u (x, y) = Op(a) (u (·, y)) (x)`

for every Schwartz function `u` on `WithLp 2 (E × D)`
(`TauCeti.quantizeSchwartzValue_comp_prodMap_fstL`), where `u (·, y)` is the Schwartz slice
`SchwartzMap.withLpSliceLeftCLM`. Symmetrically, a coefficient `(z, ζ) ↦ b(z₂, ζ₂)` of the second
factor quantizes to `1 ⊗ Op(b)`, acting in the second variable with the first as a parameter
(`TauCeti.quantizeSchwartzValue_comp_prodMap_sndL`). On simple tensors `u (x, y) = ψ y • f x` this
reads `Op(a ∘ (fst × fst)) (f ⊗ ψ) = Op(a) f ⊗ ψ`
(`TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_of_apply_eq_smul`), and likewise for the second
factor (`TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_of_apply_eq_smul`). The fibres `V` are
arbitrary, so for `V = V₀ ⊗ W₀` and the coefficient `a(x, ξ) ⊗ 1` this is the amplification of an
operator between bundles over the first factor to the external tensor product of bundles.

In product charts these identities identify the amplified operators `P ⊗ 1` and `1 ⊗ Q` with
quantizations of coefficients on the product, as needed to decompose the external product of two
operators chart by chart. The coefficient `a(z₁, ζ₁)` is not a symbol on the product: its frequency
derivatives do not decay in the second frequency. Cut off near the axis `ζ₁ = 0`, such a lift
becomes a symbol (`TauCeti.Symbol.conicLift`), whose quantization is close to that of the uncut
lift (`TauCeti.Symbol.exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_le`).

## The argument

The quantization integral over `ζ = (ξ, η)` is an integral over `E × D`, and Fubini's theorem
integrates in `η` first. The Fourier transform of `u` is the partial transform in the first
variable followed by that in the second
(`SchwartzMap.fourier_eq_partialFourierSnd_partialFourierFst`), so for fixed `ξ` the `η`-integral
`∫ exp(2πi ⟪η, y⟫) 𝓕 u (ξ, η) dη` is Fourier inversion in the second variable. It returns the
partial transform `𝓕 (u (·, y)) ξ` in the first variable, and the remaining `ξ`-integral is the
quantization of `a` on the slice `u (·, y)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open MeasureTheory Real WithLp FourierTransform
open scoped SchwartzMap RealInnerProductSpace

namespace TauCeti

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### Fourier inversion in one variable -/

/-- Fourier inversion in the second variable: integrating the Fourier transform of `u` against
`exp(2πi ⟪η, y⟫)` in the second frequency `η` gives the Fourier transform of the slice
`u (·, y)` in the first variable. -/
theorem integral_fourierChar_smul_fourier_toLp_snd (u : 𝓢(WithLp 2 (E × D), V)) (ξ : E)
    (y : D) :
    ∫ η, 𝐞 ⟪η, y⟫ • 𝓕 u (toLp 2 (ξ, η)) =
      𝓕 (SchwartzMap.withLpSliceLeftCLM ℂ y u) ξ := by
  set h := SchwartzMap.withLpSliceRightCLM ℂ ξ (SchwartzMap.partialFourierFst u)
  -- The Fourier transform of `u` is that of `h = 𝓕₁ u (ξ, ·)` in the second variable.
  have hh (η : D) : 𝓕 u (toLp 2 (ξ, η)) = 𝓕 h η := by
    simp [h, SchwartzMap.fourier_eq_partialFourierSnd_partialFourierFst,
      Real.partialFourierSnd_apply, SchwartzMap.fourier_coe, SchwartzMap.coe_withLpSliceRightCLM]
  simp_rw [hh]
  rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  simp [h, Real.partialFourierFst_apply, SchwartzMap.fourier_coe,
    SchwartzMap.coe_withLpSliceLeftCLM]

/-- Fourier inversion in the first variable: integrating the Fourier transform of `u` against
`exp(2πi ⟪ξ, x⟫)` in the first frequency `ξ` gives the Fourier transform of the slice
`u (x, ·)` in the second variable. -/
theorem integral_fourierChar_smul_fourier_toLp_fst (u : 𝓢(WithLp 2 (E × D), V)) (x : E)
    (η : D) :
    ∫ ξ, 𝐞 ⟪ξ, x⟫ • 𝓕 u (toLp 2 (ξ, η)) =
      𝓕 (SchwartzMap.withLpSliceRightCLM ℂ x u) η := by
  set h := SchwartzMap.withLpSliceLeftCLM ℂ η (SchwartzMap.partialFourierSnd u)
  -- The Fourier transform of `u` is that of `h = 𝓕₂ u (·, η)` in the first variable.
  have hh (ξ : E) : 𝓕 u (toLp 2 (ξ, η)) = 𝓕 h ξ := by
    simp [h, SchwartzMap.fourier_eq_partialFourierFst_partialFourierSnd,
      Real.partialFourierFst_apply, SchwartzMap.fourier_coe, SchwartzMap.coe_withLpSliceLeftCLM]
  simp_rw [hh]
  rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  simp [h, Real.partialFourierSnd_apply, SchwartzMap.fourier_coe,
    SchwartzMap.coe_withLpSliceRightCLM]

/-! ### Coefficients of one factor -/

omit [CompleteSpace V] in
/-- A growth bound `‖a(x, ξ)‖ ≤ C ⟨ξ⟩ ^ m` gives `‖a(x, ξ)‖ ≤ C ⟨ζ⟩ ^ max m 0` whenever
`‖ξ‖ ≤ ‖ζ‖`, for instance for a component `ξ` of a frequency `ζ` on a product. -/
private theorem norm_le_of_norm_le_norm {X G : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup G] {a : X × X → V →L[ℂ] W} {x : X} {C m : ℝ}
    (hC : ∀ ξ, ‖a (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) {ξ : X} {ζ : G} (h : ‖ξ‖ ≤ ‖ζ‖) :
    ‖a (x, ξ)‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (max m 0 / 2) := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC ξ)) (by positivity)
  refine (hC ξ).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  calc (1 + ‖ξ‖ ^ 2) ^ (m / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (max m 0 / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖])
          (by have := le_max_left m 0; linarith)
    _ ≤ (1 + ‖ζ‖ ^ 2) ^ (max m 0 / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by have := pow_le_pow_left₀ (norm_nonneg ξ) h 2; linarith)
          (div_nonneg (le_max_right m 0) zero_le_two)

/-- **A coefficient of the first factor acts in the first variable.** Let `a(x, ξ)` be a
coefficient on `E × E` with `ξ ↦ a(x₁, ξ)` continuous and of polynomial growth at the point `x₁`.
On `WithLp 2 (E × D)` the coefficient `(z, ζ) ↦ a(z₁, ζ₁)` quantizes, at `z = (x₁, y)`, to the
quantization of `a` on the slice `u (·, y)`:

`Op(a ∘ (fst × fst)) u (x₁, y) = Op(a) (u (·, y)) (x₁)`.

So `Op(a ∘ (fst × fst))` is `Op(a) ⊗ 1`, acting in the first variable with the second as a
parameter. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL {a : E × E → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hcont : Continuous fun ξ ↦ a (z.fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a (z.fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) (u : 𝓢(WithLp 2 (E × D), V)) :
    quantizeSchwartzValue (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceLeftCLM ℂ z.snd u) z.fst := by
  by_cases hW : CompleteSpace W
  swap
  · simp [quantizeSchwartzValue_of_not_completeSpace hW]
  set b := a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)
  have hint := integrable_quantizeSchwartzValue_integrand (a := b) (x := z)
    (hcont.comp (fstL 2 ℝ E D).continuous).aestronglyMeasurable
    (fun ζ ↦ norm_le_of_norm_le_norm hC (norm_fst_le _ ζ)) (𝓕 u)
  -- The integrand at `(ξ, η)`: the character splits, and `a(z₁, 2π ξ)` does not depend on `η`.
  have hsplit (ξ : E) (η : D) :
      𝐞 ⟪toLp 2 (ξ, η), z⟫ • b (z, (2 * π) • toLp 2 (ξ, η)) (𝓕 u (toLp 2 (ξ, η))) =
        𝐞 ⟪ξ, z.fst⟫ • a (z.fst, (2 * π) • ξ) (𝐞 ⟪η, z.snd⟫ • 𝓕 u (toLp 2 (ξ, η))) := by
    simp only [b, Function.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      fstL_apply, prod_inner_apply, toLp_fst, ← toLp_smul, Prod.smul_mk, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, map_smul, smul_smul, ofLp_fst, ofLp_snd]
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def,
    ← (volume_preserving_symm_measurableEquiv_toLp_prod E D).symm.integral_comp',
    MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Measure.volume_eq_prod, integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hφ : Integrable fun η : D ↦ 𝐞 ⟪η, z.snd⟫ • 𝓕 u (toLp 2 (ξ, η)) := by
      simpa [inner_neg_right] using
        (Real.fourierIntegral_convergent_iff (μ := volume) (-z.snd)).2
          (SchwartzMap.withLpSliceRightCLM ℂ ξ (𝓕 u)).integrable
    simp only [hsplit]
    rw [← integral_fourierChar_smul_fourier_toLp_snd,
      ← (a (z.fst, (2 * π) • ξ)).integral_comp_comm hφ]
    simp only [Circle.smul_def]
    exact integral_smul _ _
  · rw [← Measure.volume_eq_prod]
    exact (volume_preserving_symm_measurableEquiv_toLp_prod E D).symm.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _) |>.mpr hint

/-- **A coefficient of the second factor acts in the second variable.** Let `a(y, η)` be a
coefficient on `D × D` with `η ↦ a(y₂, η)` continuous and of polynomial growth at the point `y₂`.
On `WithLp 2 (E × D)` the coefficient `(z, ζ) ↦ a(z₂, ζ₂)` quantizes, at `z = (x, y₂)`, to the
quantization of `a` on the slice `u (x, ·)`:

`Op(a ∘ (snd × snd)) u (x, y₂) = Op(a) (u (x, ·)) (y₂)`.

So `Op(a ∘ (snd × snd))` is `1 ⊗ Op(a)`, acting in the second variable with the first as a
parameter. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL {a : D × D → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hcont : Continuous fun η ↦ a (z.snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a (z.snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) (u : 𝓢(WithLp 2 (E × D), V)) :
    quantizeSchwartzValue (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceRightCLM ℂ z.fst u) z.snd := by
  by_cases hW : CompleteSpace W
  swap
  · simp [quantizeSchwartzValue_of_not_completeSpace hW]
  set b := a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)
  have hint := integrable_quantizeSchwartzValue_integrand (a := b) (x := z)
    (hcont.comp (sndL 2 ℝ E D).continuous).aestronglyMeasurable
    (fun ζ ↦ norm_le_of_norm_le_norm hC (norm_snd_le _ ζ)) (𝓕 u)
  -- The integrand at `(ξ, η)`: the character splits, and `a(z₂, 2π η)` does not depend on `ξ`.
  have hsplit (ξ : E) (η : D) :
      𝐞 ⟪toLp 2 (ξ, η), z⟫ • b (z, (2 * π) • toLp 2 (ξ, η)) (𝓕 u (toLp 2 (ξ, η))) =
        𝐞 ⟪η, z.snd⟫ • a (z.snd, (2 * π) • η) (𝐞 ⟪ξ, z.fst⟫ • 𝓕 u (toLp 2 (ξ, η))) := by
    simp only [b, Function.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      sndL_apply, prod_inner_apply, toLp_snd, ← toLp_smul, Prod.smul_mk, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, map_smul, smul_smul, ofLp_fst, ofLp_snd, mul_comm]
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def,
    ← (volume_preserving_symm_measurableEquiv_toLp_prod E D).symm.integral_comp',
    MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Measure.volume_eq_prod,
    integral_prod_symm]
  · refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    have hφ : Integrable fun ξ : E ↦ 𝐞 ⟪ξ, z.fst⟫ • 𝓕 u (toLp 2 (ξ, η)) := by
      simpa [inner_neg_right] using
        (Real.fourierIntegral_convergent_iff (μ := volume) (-z.fst)).2
          (SchwartzMap.withLpSliceLeftCLM ℂ η (𝓕 u)).integrable
    simp only [hsplit]
    rw [← integral_fourierChar_smul_fourier_toLp_fst,
      ← (a (z.snd, (2 * π) • η)).integral_comp_comm hφ]
    simp only [Circle.smul_def]
    exact integral_smul _ _
  · rw [← Measure.volume_eq_prod]
    exact (volume_preserving_symm_measurableEquiv_toLp_prod E D).symm.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _) |>.mpr hint

/-! ### Simple tensors -/

/-- On a simple tensor `u (x, y) = ψ y • f x`, a coefficient of the first factor acts on `f`:
`Op(a ∘ (fst × fst)) (f ⊗ ψ) = Op(a) f ⊗ ψ`. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_of_apply_eq_smul {a : E × E → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hcont : Continuous fun ξ ↦ a (z.fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a (z.fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) {u : 𝓢(WithLp 2 (E × D), V)}
    {f : 𝓢(E, V)} {ψ : D → ℂ} (hu : ∀ x y, u (toLp 2 (x, y)) = ψ y • f x) :
    quantizeSchwartzValue (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) u z =
      ψ z.snd • quantizeSchwartzValue a f z.fst := by
  have hslice : SchwartzMap.withLpSliceLeftCLM ℂ z.snd u = ψ z.snd • f := by
    ext x
    simp [hu]
  rw [quantizeSchwartzValue_comp_prodMap_fstL hcont hC, hslice, quantizeSchwartzValue_smul_right]

/-- On a simple tensor `u (x, y) = ψ x • g y`, a coefficient of the second factor acts on `g`:
`Op(a ∘ (snd × snd)) (ψ ⊗ g) = ψ ⊗ Op(a) g`. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_of_apply_eq_smul {a : D × D → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hcont : Continuous fun η ↦ a (z.snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a (z.snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) {u : 𝓢(WithLp 2 (E × D), V)}
    {g : 𝓢(D, V)} {ψ : E → ℂ} (hu : ∀ x y, u (toLp 2 (x, y)) = ψ x • g y) :
    quantizeSchwartzValue (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) u z =
      ψ z.fst • quantizeSchwartzValue a g z.snd := by
  have hslice : SchwartzMap.withLpSliceRightCLM ℂ z.fst u = ψ z.fst • g := by
    ext y
    simp [hu]
  rw [quantizeSchwartzValue_comp_prodMap_sndL hcont hC, hslice, quantizeSchwartzValue_smul_right]

end TauCeti
