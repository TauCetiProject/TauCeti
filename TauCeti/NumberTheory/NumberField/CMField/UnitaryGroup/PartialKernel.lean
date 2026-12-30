/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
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

It also proves that the partial kernel is homogeneous in `φ` (`partialKernel_const_smul`) and
additive in `φ` where the kernel sums converge (`partialKernel_add`), its behaviour under
translations of both variables (`kernelTerm_rationalEmbedding_mul_mul`,
`partialKernel_rationalEmbedding_mul_mul`, `partialKernel_comp_inv_mul_mul`), that a common left
translation by `x` of both variables gives the partial kernel of the moved space `V · x`
(`partialKernel_mul_mul_eq_smul`), that conjugating it exchanges the two variables
(`conj_partialKernel`), and that, where the kernel sum converges, it is the sum of the partial
kernels over the fibres of a function on the rational points
(`hasSum_partialKernel_inter_preimage`), in particular over `Z ∩ T` and `Z \ T`
(`partialKernel_eq_inter_add_sdiff`), that it is bounded by any bound of the sum of the norms of
its terms (`norm_partialKernel_le`), and that it is measurable in its first variable for continuous
`k` and `φ` (`measurable_partialKernel`).

## Attribution

The definitions and invariance / convolution-reproducing lemmas follow `[ShortProof]`,
`src/Lib/Adelic/TraceFormula/Convergence.lean` (`New.Space.kernelTerm`, `New.Space.partialKernel`,
`New.Space.partialKernel_ratEmbed_mul`, `New.Space.hasLevel_partialKernel`,
`New.Space.integral_mul_kernelTerm`, `New.Space.realConv_partialKernel`) in `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`); the
formalization here is independent of that code and drops unnecessary hypotheses on `φ` and `μ`.
The behaviour in `φ`, the translations of both variables and the sum over fibres are adapted from
`New.Space.partialKernelLinear` in `src/Lib/Adelic/TraceFormula/Convergence.lean`, and from
`New.Space.tsum_polyTerm_ratEmbed_mul`, `New.Space.geometricSide_translate` and
`New.Space.tendsto_tsum_polyTerm` in `src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean`, both
files of https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0).
-/

public noncomputable section

open Matrix MeasureTheory NumberField
open scoped ComplexConjugate ENNReal Pointwise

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

/-- A bound for the sum of the norms of the terms bounds the partial kernel. -/
theorem norm_partialKernel_le {k : infiniteAdelicUnitaryGroup E s → ℂ}
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} {Z : Set (unitaryGroupOf V.gram)}
    {g x : adelicUnitaryGroup E s} {C : ℝ}
    (h : Summable (fun γ ↦ ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖) ∧
      ∑' γ, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤ C) :
    ‖V.partialKernel k φ Z g x‖ ≤ C := by
  rw [partialKernel_def]
  exact (norm_tsum_le_tsum_norm h.1).trans h.2

/-- The partial kernel of continuous `k` and `φ`, as a function of its first point, is
measurable. -/
theorem measurable_partialKernel [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : Continuous k) {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Continuous φ)
    (Z : Set (unitaryGroupOf V.gram)) (h : adelicUnitaryGroup E s) :
    Measurable (V.partialKernel k φ Z · h) := by
  have h_meas (γ : unitaryGroupOf V.gram) :
      Measurable fun g ↦ V.kernelTerm k φ (Z.indicator 1) g γ h := by
    simp only [kernelTerm_def]
    have := adelicUnitaryGroup.continuous_infinitePart (E := E) s
    have := adelicUnitaryGroup.continuous_finitePart (E := E) s
    exact Continuous.measurable (by fun_prop)
  simp only [partialKernel_def]
  fun_prop

/-- The partial kernel over `Z` is the sum of the kernel terms of weight one over the points of
`Z`. -/
theorem partialKernel_eq_tsum_subtype (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z : Set (unitaryGroupOf V.gram))
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z g x = ∑' γ : Z, V.kernelTerm k φ 1 g γ x := by
  classical
  rw [partialKernel_def, tsum_subtype Z fun γ ↦ V.kernelTerm k φ 1 g γ x]
  refine tsum_congr fun γ ↦ ?_
  by_cases hγ : γ ∈ Z <;> simp [kernelTerm_def, hγ]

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

/-- Translating `φ` on both sides by finite adelic points amounts to translating the two variables
of the partial kernel on the right. -/
theorem partialKernel_comp_inv_mul_mul (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a b : finiteAdelicUnitaryGroup E ι)
    (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) :
    V.partialKernel k (fun y ↦ φ (a⁻¹ * y * b)) Z g x =
      V.partialKernel k φ Z (g * adelicUnitaryGroup.ofFinite E s a)
        (x * adelicUnitaryGroup.ofFinite E s b) := by
  rw [partialKernel_def, partialKernel_def]
  refine tsum_congr fun γ ↦ ?_
  have hpt : (g * adelicUnitaryGroup.ofFinite E s a)⁻¹ * V.rationalEmbedding γ *
      (x * adelicUnitaryGroup.ofFinite E s b) = adelicUnitaryGroup.ofFinite E s a⁻¹ *
        (g⁻¹ * V.rationalEmbedding γ * x) * adelicUnitaryGroup.ofFinite E s b := by
    simp [mul_assoc]
  rw [kernelTerm_def, kernelTerm_def, hpt]
  simp only [map_mul, adelicUnitaryGroup.infinitePart_ofFinite, one_mul, mul_one,
    adelicUnitaryGroup.finitePart_ofFinite]

/-- **The conjugate of the kernel.** Conjugating the kernel of `k ⊗ φ` over `Z` exchanges its two
variables and replaces `k`, `φ` and `Z` by `z ↦ conj k(z⁻¹)`, `y ↦ conj φ(y⁻¹)` and `Z⁻¹`. -/
theorem conj_partialKernel (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z : Set (unitaryGroupOf V.gram))
    (g x : adelicUnitaryGroup E s) :
    conj (V.partialKernel k φ Z g x) =
      V.partialKernel (fun z ↦ conj (k z⁻¹)) (fun y ↦ conj (φ y⁻¹)) Z⁻¹ x g := by
  classical
  rw [partialKernel_def, partialKernel_def, Complex.conj_tsum, ← (Equiv.inv _).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  have hpt : g⁻¹ * V.rationalEmbedding γ⁻¹ * x = (x⁻¹ * V.rationalEmbedding γ * g)⁻¹ := by
    simp [mul_assoc]
  rw [Equiv.inv_apply, kernelTerm_def, kernelTerm_def, hpt, map_inv, map_inv, map_mul, map_mul]
  by_cases hγ : γ⁻¹ ∈ Z <;> simp [Set.indicator, hγ]

/-- If `φ` is left invariant under `u⁻¹`, then the partial kernel is right invariant in `g` under
`adelicUnitaryGroup.ofFinite E s u`. -/
theorem partialKernel_mul_ofFinite (k : infiniteAdelicUnitaryGroup E s → ℂ)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} {u : finiteAdelicUnitaryGroup E ι}
    (hu : ∀ y : finiteAdelicUnitaryGroup E ι, φ (u⁻¹ * y) = φ y)
    (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z (g * adelicUnitaryGroup.ofFinite E s u) x =
      V.partialKernel k φ Z g x := by
  simpa only [mul_one, map_one, hu] using
    (V.partialKernel_comp_inv_mul_mul k φ u 1 Z g x).symm

/-- The partial kernel summed over `Z` vanishes at `(g, x)` if `φ` vanishes at the finite component
of `g⁻¹ γ x` for every `γ ∈ Z`. -/
theorem partialKernel_eq_zero_of_forall (k : infiniteAdelicUnitaryGroup E s → ℂ)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} {Z : Set (unitaryGroupOf V.gram)}
    {g x : adelicUnitaryGroup E s}
    (h : ∀ γ ∈ Z, φ (adelicUnitaryGroup.finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) = 0) :
    V.partialKernel k φ Z g x = 0 := by
  rw [partialKernel_def]
  refine (tsum_congr fun γ ↦ ?_).trans tsum_zero
  by_cases hγ : γ ∈ Z
  · rw [kernelTerm_def, h γ hγ, mul_zero, mul_zero]
  · rw [kernelTerm_def, Set.indicator_of_notMem hγ, zero_mul]

/-- The partial kernel is additive in `φ` where both kernel sums converge. -/
theorem partialKernel_add {k : infiniteAdelicUnitaryGroup E s → ℂ}
    {φ ψ : finiteAdelicUnitaryGroup E ι → ℂ} {Z : Set (unitaryGroupOf V.gram)}
    {g x : adelicUnitaryGroup E s}
    (hφ : Summable fun γ ↦ V.kernelTerm k φ (Z.indicator 1) g γ x)
    (hψ : Summable fun γ ↦ V.kernelTerm k ψ (Z.indicator 1) g γ x) :
    V.partialKernel k (φ + ψ) Z g x = V.partialKernel k φ Z g x + V.partialKernel k ψ Z g x := by
  simp only [partialKernel_def, ← hφ.tsum_add hψ]
  exact tsum_congr fun γ ↦ by simp only [kernelTerm_def, Pi.add_apply, mul_add]

/-- The partial kernel commutes with scalar multiplication of `φ`. -/
theorem partialKernel_const_smul (c : ℂ) (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z : Set (unitaryGroupOf V.gram))
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k (c • φ) Z g x = c * V.partialKernel k φ Z g x := by
  simp only [partialKernel_def, ← tsum_mul_left]
  exact tsum_congr fun γ ↦ by simp only [kernelTerm_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Translating both variables on the left by a rational point `δ` and conjugating `γ` by `δ` only
conjugates the argument of the weight. -/
theorem kernelTerm_rationalEmbedding_mul_mul (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (a : unitaryGroupOf V.gram → ℂ)
    (δ γ : unitaryGroupOf V.gram) (g x : adelicUnitaryGroup E s) :
    V.kernelTerm k φ a (V.rationalEmbedding δ * g) (δ * γ * δ⁻¹) (V.rationalEmbedding δ * x) =
      V.kernelTerm k φ (fun γ ↦ a (δ * γ * δ⁻¹)) g γ x := by
  have hpt : (V.rationalEmbedding δ * g)⁻¹ * V.rationalEmbedding (δ * γ * δ⁻¹) *
      (V.rationalEmbedding δ * x) = g⁻¹ * V.rationalEmbedding γ * x := by
    simp [mul_assoc]
  simp only [kernelTerm_def, hpt]

/-- The kernel is invariant under a simultaneous left translation of both variables by a rational
point `δ` whose conjugation preserves `Z`. -/
theorem partialKernel_rationalEmbedding_mul_mul (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {Z : Set (unitaryGroupOf V.gram)}
    {δ : unitaryGroupOf V.gram} (hδ : ∀ γ : unitaryGroupOf V.gram, δ * γ * δ⁻¹ ∈ Z ↔ γ ∈ Z)
    (g x : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z (V.rationalEmbedding δ * g) (V.rationalEmbedding δ * x) =
      V.partialKernel k φ Z g x := by
  classical
  rw [partialKernel_def, partialKernel_def, ← (MulAut.conj δ).toEquiv.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
    kernelTerm_rationalEmbedding_mul_mul]
  simp only [kernelTerm_def, Set.indicator, hδ, Pi.one_apply]

/-- The partial kernel of `V` at `(x g, x h)` is that of the moved space `V · x` at `(g, h)`. -/
theorem partialKernel_mul_mul_eq_smul (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z : Set (unitaryGroupOf V.gram))
    (x g h : adelicUnitaryGroup E s) :
    V.partialKernel k φ Z (x * g) (x * h) =
      (MulOpposite.op x • V).partialKernel k φ Z g h := by
  simp only [partialKernel_def, kernelTerm_def, rationalEmbedding_smul, MulAut.conj_apply,
    MulOpposite.unop_op, inv_inv, _root_.mul_inv_rev, mul_assoc]
  -- `V · x` has the Gram matrix and the rational points of `V`.
  rfl

/-- **Splitting a partial kernel along a function.** Where the sum over `Z` converges, it is the
sum over the values `r` of a function `c` on the rational points of the partial kernels over the
points of `Z` with `c γ = r`. -/
theorem hasSum_partialKernel_inter_preimage {k : infiniteAdelicUnitaryGroup E s → ℂ}
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} {Z : Set (unitaryGroupOf V.gram)}
    {g x : adelicUnitaryGroup E s} {κ : Type*} (c : unitaryGroupOf V.gram → κ)
    (h : Summable fun γ ↦ V.kernelTerm k φ (Z.indicator 1) g γ x) :
    HasSum (fun r ↦ V.partialKernel k φ (Z ∩ c ⁻¹' {r}) g x) (V.partialKernel k φ Z g x) := by
  classical
  rw [V.partialKernel_def k φ Z]
  convert h.hasSum.tsum_fiberwise c using 2 with r
  rw [partialKernel_def, tsum_subtype (c ⁻¹' {r}) fun γ ↦ V.kernelTerm k φ (Z.indicator 1) g γ x]
  refine tsum_congr fun γ ↦ ?_
  by_cases hγ : γ ∈ c ⁻¹' {r} <;> by_cases hZ : γ ∈ Z <;> simp [kernelTerm_def, hγ, hZ]

/-- **Splitting a partial kernel along a set.** Where the two sums converge, the partial kernel
over `Z` is the sum of those over `Z ∩ T` and `Z \ T`. -/
theorem partialKernel_eq_inter_add_sdiff (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (Z T : Set (unitaryGroupOf V.gram))
    {g x : adelicUnitaryGroup E s}
    (h₁ : Summable fun γ ↦ V.kernelTerm k φ ((Z ∩ T).indicator 1) g γ x)
    (h₂ : Summable fun γ ↦ V.kernelTerm k φ ((Z \ T).indicator 1) g γ x) :
    V.partialKernel k φ Z g x =
      V.partialKernel k φ (Z ∩ T) g x + V.partialKernel k φ (Z \ T) g x := by
  simp only [partialKernel_def]
  rw [← h₁.tsum_add h₂]
  exact tsum_congr fun γ ↦ by
    by_cases hγ : γ ∈ T <;> by_cases hZ : γ ∈ Z <;> simp [kernelTerm_def, Set.indicator, hγ, hZ]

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
the `enorm`-sum of the terms in `V.partialKernel k φ Z (g * ofInfinite h) x` is bounded uniformly
in `h` by some `C ≠ ⊤`, then `V.partialKernel k φ Z · x` is fixed at `g` by right convolution
with `k`. -/
theorem integral_mul_partialKernel [MeasurableMul (infiniteAdelicUnitaryGroup E s)]
    [MeasurableInv (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk_meas : Measurable k) (hk_int : HasFiniteIntegral k μ)
    (hk_conv : ∀ y : infiniteAdelicUnitaryGroup E s, ∫ h, k h * k (h⁻¹ * y) ∂μ = k y)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {Z : Set (unitaryGroupOf V.gram)}
    {g x : adelicUnitaryGroup E s} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ h : infiniteAdelicUnitaryGroup E s,
      ∑' γ : unitaryGroupOf V.gram,
        ‖V.kernelTerm k φ (Z.indicator 1) (g * adelicUnitaryGroup.ofInfinite E s h) γ x‖ₑ ≤ C) :
    ∫ h, k h * V.partialKernel k φ Z (g * adelicUnitaryGroup.ofInfinite E s h) x ∂μ =
      V.partialKernel k φ Z g x := by
  let term (γ : unitaryGroupOf V.gram) (h : infiniteAdelicUnitaryGroup E s) : ℂ :=
    k h * V.kernelTerm k φ (Z.indicator 1) (g * adelicUnitaryGroup.ofInfinite E s h) γ x
  have hmeas (γ : unitaryGroupOf V.gram) : Measurable (term γ) := by
    simp_rw [term, V.mul_kernelTerm_mul_ofInfinite]
    exact measurable_const.mul (hk_meas.mul (hk_meas.comp (measurable_inv.mul_const _)))
  have hsum_ne_top : ∑' γ : unitaryGroupOf V.gram, ∫⁻ h, ‖term γ h‖ₑ ∂μ ≠ ⊤ := by
    rw [← lintegral_tsum fun γ ↦ (hmeas γ).eNorm.aemeasurable]
    refine ne_of_lt <| lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hk_int hC.lt_top)
    calc ∫⁻ h, ∑' γ, ‖term γ h‖ₑ ∂μ
        ≤ ∫⁻ h, ‖k h‖ₑ * C ∂μ := by
          simp only [term, eNorm_mul, ENNReal.tsum_mul_left]
          exact lintegral_mono fun h ↦ mul_le_mul_right (hbound h) _
      _ = (∫⁻ h, ‖k h‖ₑ ∂μ) * C := lintegral_mul_const' _ _ hC
  simp only [partialKernel, ← tsum_mul_left]
  rw [integral_tsum (fun γ ↦ (hmeas γ).aestronglyMeasurable) hsum_ne_top]
  exact tsum_congr fun γ ↦ V.integral_mul_kernelTerm hk_conv φ (Z.indicator 1) g γ x

end Convolution

end TauCeti.FramedHermitianSpace
