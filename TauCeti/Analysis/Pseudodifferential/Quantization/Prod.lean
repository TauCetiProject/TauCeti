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
import TauCeti.Analysis.Pseudodifferential.LinearChange
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod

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

A product chart reads `WithLp 2 (E × D)` in a single Euclidean space `E'`, such as `ℝ^{n + n'}`,
through a linear isometry `e : E' ≃ WithLp 2 (E × D)`. Since an isometry transforms positions and
frequencies alike (`TauCeti.quantizeSchwartzValue_comp_prodMap_linearIsometryEquiv`), the
coefficient `a(P₁ z, P₁ ζ)` with `P₁ = fst ∘ e` quantizes in these coordinates to the action of
`Op(a)` in the first variable, `Op(a ∘ (P₁ × P₁)) u (z) = Op(a) (v (·, y)) (x)` for
`(x, y) = e z` and `v = u ∘ e⁻¹`
(`TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv`), and likewise for
the second factor (`TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv`).
For a symbol `a` on `ℝⁿ` and `E' = ℝᴺ` these hold without further hypotheses
(`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv`,
`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv`).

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
`∫ exp(2πi ⟪η, y⟫) 𝓕 u (ξ, η) dη` is Fourier inversion in the second variable
(`SchwartzMap.integral_fourierChar_smul_fourier_toLp_snd`). It returns the partial transform
`𝓕 (u (·, y)) ξ` in the first variable, and the remaining `ξ`-integral is the quantization of `a`
on the slice `u (·, y)`.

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

/-! ### Coefficients of one factor -/

omit [CompleteSpace V] in
/-- A growth bound `‖a(x, ξ)‖ ≤ C ⟨ξ⟩ ^ m` gives `‖a(x, ξ)‖ ≤ C ⟨ζ⟩ ^ max m 0` whenever
`‖ξ‖ ≤ ‖ζ‖`, for instance for a component `ξ` of a frequency `ζ` on a product. -/
private theorem norm_le_of_norm_le_norm {X G : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup G] {a : X × X → V →L[ℂ] W} {x : X} {C m : ℝ}
    (hC : ∀ ξ, ‖a (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) {ξ : X} {ζ : G} (h : ‖ξ‖ ≤ ‖ζ‖) :
    ‖a (x, ξ)‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (max m 0 / 2) := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC ξ)) (by positivity)
  exact (hC ξ).trans (mul_le_mul_of_nonneg_left
    (Real.one_add_sq_rpow_le_one_add_sq_rpow_max_of_abs_le (by simpa using h) m) hC0)

/-- **A coefficient of the first factor acts in the first variable.** Let `a(x, ξ)` be a
coefficient on `E × E` with `ξ ↦ a(x₁, ξ)` measurable and of polynomial growth at the point `x₁`.
On `WithLp 2 (E × D)` the coefficient `(z, ζ) ↦ a(z₁, ζ₁)` quantizes, at `z = (x₁, y)`, to the
quantization of `a` on the slice `u (·, y)`:

`Op(a ∘ (fst × fst)) u (x₁, y) = Op(a) (u (·, y)) (x₁)`.

So `Op(a ∘ (fst × fst))` is `Op(a) ⊗ 1`, acting in the first variable with the second as a
parameter. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL {a : E × E → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun ξ ↦ a (z.fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a (z.fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) (u : 𝓢(WithLp 2 (E × D), V)) :
    quantizeSchwartzValue (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceLeftCLM ℂ z.snd u) z.fst := by
  by_cases hW : CompleteSpace W
  swap
  · simp [quantizeSchwartzValue_of_not_completeSpace hW]
  set b := a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)
  have hint := integrable_quantizeSchwartzValue_integrand (a := b) (x := z)
    (hmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp (volume_preserving_ofLp E D).quasiMeasurePreserving))
    (fun ζ ↦ norm_le_of_norm_le_norm hC (norm_fst_le _ ζ)) (𝓕 u)
  -- The integrand at `(ξ, η)`: the character splits, and `a(z₁, 2π ξ)` does not depend on `η`.
  have hsplit (ξ : E) (η : D) :
      𝐞 ⟪toLp 2 (ξ, η), z⟫ • b (z, (2 * π) • toLp 2 (ξ, η)) (𝓕 u (toLp 2 (ξ, η))) =
        𝐞 ⟪ξ, z.fst⟫ • a (z.fst, (2 * π) • ξ) (𝐞 ⟪η, z.snd⟫ • 𝓕 u (toLp 2 (ξ, η))) := by
    simp only [b, Function.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      fstL_apply, prod_inner_apply, toLp_fst, ← toLp_smul, Prod.smul_mk, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, map_smul, smul_smul, ofLp_fst, ofLp_snd]
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def,
    hint.integral_eq_integral_integral_toLp]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hφ : Integrable fun η : D ↦ 𝐞 ⟪η, z.snd⟫ • 𝓕 u (toLp 2 (ξ, η)) := by
    simpa [inner_neg_right] using
      (Real.fourierIntegral_convergent_iff (μ := volume) (-z.snd)).2
        (SchwartzMap.withLpSliceRightCLM ℂ ξ (𝓕 u)).integrable
  simp only [hsplit]
  rw [← SchwartzMap.integral_fourierChar_smul_fourier_toLp_snd,
    ← (a (z.fst, (2 * π) • ξ)).integral_comp_comm hφ]
  simp only [Circle.smul_def]
  exact integral_smul _ _

/-- **A coefficient of the second factor acts in the second variable.** Let `a(y, η)` be a
coefficient on `D × D` with `η ↦ a(y₂, η)` measurable and of polynomial growth at the point `y₂`.
On `WithLp 2 (E × D)` the coefficient `(z, ζ) ↦ a(z₂, ζ₂)` quantizes, at `z = (x, y₂)`, to the
quantization of `a` on the slice `u (x, ·)`:

`Op(a ∘ (snd × snd)) u (x, y₂) = Op(a) (u (x, ·)) (y₂)`.

So `Op(a ∘ (snd × snd))` is `1 ⊗ Op(a)`, acting in the second variable with the first as a
parameter. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL {a : D × D → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun η ↦ a (z.snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a (z.snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) (u : 𝓢(WithLp 2 (E × D), V)) :
    quantizeSchwartzValue (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceRightCLM ℂ z.fst u) z.snd := by
  by_cases hW : CompleteSpace W
  swap
  · simp [quantizeSchwartzValue_of_not_completeSpace hW]
  set b := a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)
  have hint := integrable_quantizeSchwartzValue_integrand (a := b) (x := z)
    (hmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp (volume_preserving_ofLp E D).quasiMeasurePreserving))
    (fun ζ ↦ norm_le_of_norm_le_norm hC (norm_snd_le _ ζ)) (𝓕 u)
  -- The integrand at `(ξ, η)`: the character splits, and `a(z₂, 2π η)` does not depend on `ξ`.
  have hsplit (ξ : E) (η : D) :
      𝐞 ⟪toLp 2 (ξ, η), z⟫ • b (z, (2 * π) • toLp 2 (ξ, η)) (𝓕 u (toLp 2 (ξ, η))) =
        𝐞 ⟪η, z.snd⟫ • a (z.snd, (2 * π) • η) (𝐞 ⟪ξ, z.fst⟫ • 𝓕 u (toLp 2 (ξ, η))) := by
    simp only [b, Function.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      sndL_apply, prod_inner_apply, toLp_snd, ← toLp_smul, Prod.smul_mk, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, map_smul, smul_smul, ofLp_fst, ofLp_snd, mul_comm]
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def,
    hint.integral_eq_integral_integral_toLp_symm]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  have hφ : Integrable fun ξ : E ↦ 𝐞 ⟪ξ, z.fst⟫ • 𝓕 u (toLp 2 (ξ, η)) := by
    simpa [inner_neg_right] using
      (Real.fourierIntegral_convergent_iff (μ := volume) (-z.fst)).2
        (SchwartzMap.withLpSliceLeftCLM ℂ η (𝓕 u)).integrable
  simp only [hsplit]
  rw [← SchwartzMap.integral_fourierChar_smul_fourier_toLp_fst,
    ← (a (z.snd, (2 * π) • η)).integral_comp_comm hφ]
  simp only [Circle.smul_def]
  exact integral_smul _ _

/-! ### Simple tensors -/

/-- On a simple tensor `u (x, y) = ψ y • f x`, a coefficient of the first factor acts on `f`:
`Op(a ∘ (fst × fst)) (f ⊗ ψ) = Op(a) f ⊗ ψ`. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_of_apply_eq_smul {a : E × E → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun ξ ↦ a (z.fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a (z.fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) {u : 𝓢(WithLp 2 (E × D), V)}
    {f : 𝓢(E, V)} {ψ : D → ℂ} (hu : ∀ x y, u (toLp 2 (x, y)) = ψ y • f x) :
    quantizeSchwartzValue (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) u z =
      ψ z.snd • quantizeSchwartzValue a f z.fst := by
  have hslice : SchwartzMap.withLpSliceLeftCLM ℂ z.snd u = ψ z.snd • f := by
    ext x
    simp [hu]
  rw [quantizeSchwartzValue_comp_prodMap_fstL hmeas hC, hslice, quantizeSchwartzValue_smul_right]

/-- On a simple tensor `u (x, y) = ψ x • g y`, a coefficient of the second factor acts on `g`:
`Op(a ∘ (snd × snd)) (ψ ⊗ g) = ψ ⊗ Op(a) g`. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_of_apply_eq_smul {a : D × D → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun η ↦ a (z.snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a (z.snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) {u : 𝓢(WithLp 2 (E × D), V)}
    {g : 𝓢(D, V)} {ψ : E → ℂ} (hu : ∀ x y, u (toLp 2 (x, y)) = ψ x • g y) :
    quantizeSchwartzValue (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) u z =
      ψ z.fst • quantizeSchwartzValue a g z.snd := by
  have hslice : SchwartzMap.withLpSliceRightCLM ℂ z.fst u = ψ z.fst • g := by
    ext y
    simp [hu]
  rw [quantizeSchwartzValue_comp_prodMap_sndL hmeas hC, hslice, quantizeSchwartzValue_smul_right]

/-! ### Coordinates on the product

A product chart reads the product of two manifolds modelled on `E` and `D` in one Euclidean space
`E'`, such as `ℝ^{n + n'}` for `E = ℝⁿ` and `D = ℝⁿ'`, through a linear isometry
`e : E' ≃ WithLp 2 (E × D)`. The coordinates of the two factors are then the linear maps
`P₁ = fst ∘ e` and `P₂ = snd ∘ e`, and a coefficient of one factor, read in these coordinates, is
`a(P₁ z, P₁ ζ)`. Its quantization is again the action in that factor, with the other as a
parameter. -/

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **A coefficient of the first factor, in product coordinates.** Let
`e : E' ≃ WithLp 2 (E × D)` be a linear isometry and `P₁ = fst ∘ e`. For a coefficient `a(x, ξ)`
on `E × E` with `ξ ↦ a(x, ξ)` measurable and of polynomial growth at the point `x = (e z)₁`,

`Op(a ∘ (P₁ × P₁)) u (z) = Op(a) (v (·, y)) (x)`, where `(x, y) = e z` and `v = u ∘ e⁻¹`.

So in the coordinates `e`, the quantization of the lifted coefficient is `Op(a) ⊗ 1`. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv
    (e : E' ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {a : E × E → V →L[ℂ] W} {z : E'}
    (hmeas : AEStronglyMeasurable fun ξ ↦ a ((e z).fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a ((e z).fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) (u : 𝓢(E', V)) :
    quantizeSchwartzValue (a ∘
        ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).fst := by
  set v := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u
  have hu : u = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv v := by
    ext z
    simp [v]
  rw [hu, ← quantizeSchwartzValue_comp_prodMap_fstL hmeas hC v,
    ← quantizeSchwartzValue_comp_prodMap_linearIsometryEquiv e]
  -- Both sides quantize `(z, ζ) ↦ a((e z)₁, (e ζ)₁)`, the first as `a ∘ (P₁ × P₁)` and the second
  -- as `(a ∘ (fst × fst)) ∘ (e × e)`.
  have ha : a ∘ ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
      ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap) =
      (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) ∘ Prod.map e e := by
    funext ⟨w, ζ⟩
    simp
  rw [ha]

/-- **A coefficient of the second factor, in product coordinates.** Let
`e : E' ≃ WithLp 2 (E × D)` be a linear isometry and `P₂ = snd ∘ e`. For a coefficient `a(y, η)`
on `D × D` with `η ↦ a(y, η)` measurable and of polynomial growth at the point `y = (e z)₂`,

`Op(a ∘ (P₂ × P₂)) u (z) = Op(a) (v (x, ·)) (y)`, where `(x, y) = e z` and `v = u ∘ e⁻¹`.

So in the coordinates `e`, the quantization of the lifted coefficient is `1 ⊗ Op(a)`. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv
    (e : E' ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {a : D × D → V →L[ℂ] W} {z : E'}
    (hmeas : AEStronglyMeasurable fun η ↦ a ((e z).snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a ((e z).snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) (u : 𝓢(E', V)) :
    quantizeSchwartzValue (a ∘
        ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).snd := by
  set v := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u
  have hu : u = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv v := by
    ext z
    simp [v]
  rw [hu, ← quantizeSchwartzValue_comp_prodMap_sndL hmeas hC v,
    ← quantizeSchwartzValue_comp_prodMap_linearIsometryEquiv e]
  -- Both sides quantize `(z, ζ) ↦ a((e z)₂, (e ζ)₂)`, the first as `a ∘ (P₂ × P₂)` and the second
  -- as `(a ∘ (snd × snd)) ∘ (e × e)`.
  have ha : a ∘ ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
      ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap) =
      (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) ∘ Prod.map e e := by
    funext ⟨w, ζ⟩
    simp
  rw [ha]

/-! ### Lifts of a symbol in product coordinates -/

namespace Symbol

variable {N n n' : ℕ} {m : ℝ}
  (e : CoordinateSpace N ≃ₗᵢ[ℝ] WithLp 2 (CoordinateSpace n × CoordinateSpace n'))

/-- `TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv` for a symbol: in the
coordinates `e`, the uncut lift of `a` along the first coordinate acts on `u` by `Op(a)` on the
slice of `u` at the second coordinate. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv (a : Symbol n V W m)
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (a.coefficient ∘
        ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue a.coefficient (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).fst := by
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice (e z).fst
  exact TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv e
    (a.continuous_coefficient_slice _).aestronglyMeasurable hC u

/-- `TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv` for a symbol: in the
coordinates `e`, the uncut lift of `b` along the second coordinate acts on `u` by `Op(b)` on the
slice of `u` at the first coordinate. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv (b : Symbol n' V W m)
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (b.coefficient ∘
        ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue b.coefficient (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).snd := by
  obtain ⟨C, -, hC⟩ := b.exists_bound_coefficient_slice (e z).snd
  exact TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv e
    (b.continuous_coefficient_slice _).aestronglyMeasurable hC u

end Symbol

end TauCeti
