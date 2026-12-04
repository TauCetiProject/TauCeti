/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Partial automorphic kernels on adelic unitary groups

For a framed hermitian space `V = (J, x)` of signs `s` over a CM field `E`, functions
`k : G_∞(s) → ℂ` and `φ : G_f → ℂ`, a weight `a : U(J)(E) → ℂ`, and a subset `Z ⊆ U(J)(E)`, this
file defines the weighted rational kernel term `TauCeti.FramedHermitianSpace.kernelTerm` and the
partial kernel `TauCeti.FramedHermitianSpace.partialKernel` summed over `Z`, and proves their left
rational invariance (`partialKernel_rationalEmbedding_mul`), right finite-level invariance
(`partialKernel_mul_ofFinite`), and reproduction under right convolution with an idempotent
archimedean kernel (`integral_mul_kernelTerm`, `integral_mul_partialKernel`).

## Attribution

The definitions and invariance / convolution-reproducing lemmas follow `[ShortProof]`,
`src/Lib/Adelic/TraceFormula/Convergence.lean` (`New.Space.kernelTerm`, `New.Space.partialKernel`,
`New.Space.partialKernel_ratEmbed_mul`, `New.Space.hasLevel_partialKernel`,
`New.Space.integral_mul_kernelTerm`, `New.Space.realConv_partialKernel`) in `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`); the
formalization here is independent of that code and drops unnecessary hypotheses on `φ` and `μ`.
-/

public noncomputable section

open Matrix MeasureTheory NumberField
open scoped ENNReal

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The term of a rational point `γ`, weighted by `a γ`, in the automorphic kernel of `k ⊗ φ` at
the pair `(g, x)`: `a γ * (k (g⁻¹ γ x)_∞ * φ (g⁻¹ γ x)_f)`. -/
def kernelTerm (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (a : unitaryGroupOf V.gram → ℂ) (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram)
    (x : adelicUnitaryGroup E s) : ℂ :=
  a γ * (k (adelicUnitaryGroup.infinitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) *
    φ (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)))

/-- Unfolding lemma for `TauCeti.FramedHermitianSpace.kernelTerm`. -/
theorem kernelTerm_def (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram)
    (x : adelicUnitaryGroup E s) :
    V.kernelTerm k φ a g γ x =
      a γ * (k (adelicUnitaryGroup.infinitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) *
        φ (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * x))) :=
  (rfl)

/-- The partial kernel of `k ⊗ φ` at `(g, x)` summed over the rational points in `Z`. -/
def partialKernel (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) : ℂ :=
  ∑' γ : unitaryGroupOf V.gram, V.kernelTerm k φ (Z.indicator 1) g γ x

/-- Unfolding lemma for `TauCeti.FramedHermitianSpace.partialKernel`. -/
theorem partialKernel_def (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z : Set (unitaryGroupOf V.gram))
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z g x =
      ∑' γ : unitaryGroupOf V.gram, V.kernelTerm k φ (Z.indicator 1) g γ x :=
  (rfl)

/-- The partial kernel summed over `Z` is left invariant in `g` under every rational point `ν`
whose left multiplication preserves `Z`. -/
theorem partialKernel_rationalEmbedding_mul (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {Z : Set (unitaryGroupOf V.gram)}
    {ν : unitaryGroupOf V.gram} (hν : ∀ γ : unitaryGroupOf V.gram, ν * γ ∈ Z ↔ γ ∈ Z)
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z (V.rationalEmbedding ν * g) x = V.partialKernel k φ Z g x := by
  classical
  have hpt (γ : unitaryGroupOf V.gram) :
      (V.rationalEmbedding ν * g)⁻¹ * V.rationalEmbedding (ν * γ) * x =
        g⁻¹ * V.rationalEmbedding γ * x := by
    simp [mul_assoc]
  calc V.partialKernel k φ Z (V.rationalEmbedding ν * g) x
      = ∑' γ : unitaryGroupOf V.gram,
          V.kernelTerm k φ (Z.indicator 1) (V.rationalEmbedding ν * g) (ν * γ) x :=
        ((Equiv.mulLeft ν).tsum_eq _).symm
    _ = V.partialKernel k φ Z g x :=
        tsum_congr fun γ ↦ by simp only [kernelTerm, hpt, Set.indicator, hν, Pi.one_apply]

/-- If `φ` is left invariant under `u⁻¹`, then the partial kernel is right invariant in `g` under
`adelicUnitaryGroup.ofFinite E s u`. -/
theorem partialKernel_mul_ofFinite (k : infiniteAdelicUnitaryGroup E s → ℂ)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} {u : finiteAdelicUnitaryGroup E ι}
    (hu : ∀ y : finiteAdelicUnitaryGroup E ι, φ (u⁻¹ * y) = φ y)
    (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z (g * adelicUnitaryGroup.ofFinite E s u) x =
      V.partialKernel k φ Z g x := by
  refine tsum_congr fun γ ↦ ?_
  have hpt : (g * adelicUnitaryGroup.ofFinite E s u)⁻¹ * V.rationalEmbedding γ * x =
      adelicUnitaryGroup.ofFinite E s u⁻¹ * (g⁻¹ * V.rationalEmbedding γ * x) := by
    simp [mul_assoc]
  simp only [kernelTerm, hpt, map_mul, adelicUnitaryGroup.infinitePart_ofFinite, one_mul,
    adelicUnitaryGroup.finitePart_ofFinite, hu]

private theorem mul_kernelTerm_mul_ofInfinite (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram) (x : adelicUnitaryGroup E s)
    (h : infiniteAdelicUnitaryGroup E s) :
    k h * V.kernelTerm k φ a (g * adelicUnitaryGroup.ofInfinite E s h) γ x =
      a γ * φ (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) *
        (k h * k (h⁻¹ * adelicUnitaryGroup.infinitePart E s
          (g⁻¹ * V.rationalEmbedding γ * x))) := by
  set y := g⁻¹ * V.rationalEmbedding γ * x
  have hpt : (g * adelicUnitaryGroup.ofInfinite E s h)⁻¹ * V.rationalEmbedding γ * x =
      adelicUnitaryGroup.ofInfinite E s h⁻¹ * y := by simp [y, mul_assoc]
  dsimp only [kernelTerm]
  rw [hpt, (adelicUnitaryGroup.infinitePart E s).map_mul,
    (adelicUnitaryGroup.finitePart E s).map_mul, adelicUnitaryGroup.infinitePart_ofInfinite,
    adelicUnitaryGroup.finitePart_ofInfinite, one_mul]
  ring

section Convolution

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- If `k` is idempotent under convolution with respect to `μ`, then each weighted kernel term is
fixed by right convolution with `k` in the first variable. -/
theorem integral_mul_kernelTerm {μ : Measure (infiniteAdelicUnitaryGroup E s)}
    {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : ∀ y : infiniteAdelicUnitaryGroup E s, ∫ h, k h * k (h⁻¹ * y) ∂μ = k y)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    (g : adelicUnitaryGroup E s) (γ : unitaryGroupOf V.gram) (x : adelicUnitaryGroup E s) :
    ∫ h, k h * V.kernelTerm k φ a (g * adelicUnitaryGroup.ofInfinite E s h) γ x ∂μ =
      V.kernelTerm k φ a g γ x := by
  simp_rw [V.mul_kernelTerm_mul_ofInfinite, integral_const_mul, hk, kernelTerm]
  ring

/-- If `k` is measurable, has finite integral for `μ`, and is idempotent under convolution, and
the `enorm`-sum of the weighted kernel terms along `g * ofInfinite h` is bounded almost everywhere
by some `C ≠ ⊤`, then `∑' γ, V.kernelTerm k φ a · γ x` is fixed at `g` by right convolution
with `k`. -/
theorem integral_mul_tsum_kernelTerm [MeasurableMul (infiniteAdelicUnitaryGroup E s)]
    [MeasurableInv (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk_meas : Measurable k) (hk_int : HasFiniteIntegral k μ)
    (hk_conv : ∀ y : infiniteAdelicUnitaryGroup E s, ∫ h, k h * k (h⁻¹ * y) ∂μ = k y)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    {g x : adelicUnitaryGroup E s} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ᵐ h ∂μ,
      ∑' γ : unitaryGroupOf V.gram,
        ‖V.kernelTerm k φ a (g * adelicUnitaryGroup.ofInfinite E s h) γ x‖ₑ ≤ C) :
    ∫ h, k h * ∑' γ : unitaryGroupOf V.gram,
        V.kernelTerm k φ a (g * adelicUnitaryGroup.ofInfinite E s h) γ x ∂μ =
      ∑' γ : unitaryGroupOf V.gram, V.kernelTerm k φ a g γ x := by
  have hmeas (γ : unitaryGroupOf V.gram) :
      AEStronglyMeasurable
        (fun h ↦ k h * V.kernelTerm k φ a (g * adelicUnitaryGroup.ofInfinite E s h) γ x) μ := by
    simp_rw [V.mul_kernelTerm_mul_ofInfinite]
    exact (measurable_const.mul (hk_meas.mul (hk_meas.comp (measurable_inv.mul_const _))))
      |>.aestronglyMeasurable
  rw [TauCeti.integral_mul_tsum hk_int hC hmeas hbound]
  exact tsum_congr fun γ ↦ V.integral_mul_kernelTerm hk_conv φ a g γ x

/-- If `k` is measurable, has finite integral for `μ`, and is idempotent under convolution, and
the `enorm`-sum of the terms in `V.partialKernel k φ Z (g * ofInfinite h) x` is bounded almost
everywhere by some `C ≠ ⊤`, then `V.partialKernel k φ Z · x` is fixed at `g` by right convolution
with `k`. -/
theorem integral_mul_partialKernel [MeasurableMul (infiniteAdelicUnitaryGroup E s)]
    [MeasurableInv (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk_meas : Measurable k) (hk_int : HasFiniteIntegral k μ)
    (hk_conv : ∀ y : infiniteAdelicUnitaryGroup E s, ∫ h, k h * k (h⁻¹ * y) ∂μ = k y)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {Z : Set (unitaryGroupOf V.gram)}
    {g x : adelicUnitaryGroup E s} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ᵐ h ∂μ,
      ∑' γ : unitaryGroupOf V.gram,
        ‖V.kernelTerm k φ (Z.indicator 1) (g * adelicUnitaryGroup.ofInfinite E s h) γ x‖ₑ ≤ C) :
    ∫ h, k h * V.partialKernel k φ Z (g * adelicUnitaryGroup.ofInfinite E s h) x ∂μ =
      V.partialKernel k φ Z g x :=
  V.integral_mul_tsum_kernelTerm hk_meas hk_int hk_conv φ (Z.indicator 1) hC hbound

end Convolution

end TauCeti.FramedHermitianSpace
