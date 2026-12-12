/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# Cusp kernels on the archimedean unitary group

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector and `G_∞(s)` the archimedean adelic unitary group
(`TauCeti.infiniteAdelicUnitaryGroup`), and `‖x‖ = ∏_w ‖x_w‖` the size of `x ∈ G_∞(s)`
(`TauCeti.infiniteAdelicUnitaryGroup.size`), which is at least `1` for `ι` nonempty.

A *cusp kernel of order `B`* on `G_∞(s)` for a measure `μ` (`TauCeti.IsCuspKernel`) is an
idempotent kernel `e` (`TauCeti.IsIdempotentKernel`) such that `|e(x)| ‖x‖ ^ (B + 1)` is
integrable, `|e(x)| ‖x‖ ^ B` is bounded, and `α ∗ e = e`, that is
`∫ α(x) e(x⁻¹ y) dμ(x) = e(y)` for all `y`, for some continuous compactly supported `α`.

For `ι` nonempty the size is at least `1`, so a cusp kernel of order `B` is one of every order
`B' ≤ B` (`TauCeti.IsCuspKernel.of_le`), and it decays like `‖x‖ ^ (-B)`
(`TauCeti.IsCuspKernel.exists_norm_le_div`). The complex conjugate of a cusp kernel is one of the
same order (`TauCeti.IsCuspKernel.star`), by `TauCeti.IsIdempotentKernel.star`. When `G_∞(s)` is
compact, as it is for definite signs, the constant `μ(G_∞(s))⁻¹` is a cusp kernel of every order
for every finite nonzero measure `μ` (`TauCeti.IsCuspKernel.const`), by
`TauCeti.IsIdempotentKernel.const`.

## Main definitions

* `TauCeti.IsCuspKernel μ B e`: `e` is a cusp kernel of order `B` on `G_∞(s)` for `μ`.

## Main results

* `TauCeti.IsCuspKernel.of_le`: a cusp kernel of order `B` is one of order `B' ≤ B`.
* `TauCeti.IsCuspKernel.exists_norm_le_div`: `|e(x)| ≤ C / ‖x‖ ^ B`.
* `TauCeti.IsCuspKernel.star`: the conjugate of a cusp kernel is a cusp kernel of the same order.
* `TauCeti.IsCuspKernel.const`: on a compact `G_∞(s)`, the normalized constant is a cusp kernel.

## Provenance

`New.IsCuspKernel` and `New.IsCuspKernel.star` in
[`Lib/Adelic/AutomorphicForms/RealConvolution.lean`][conv] of grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC). There `G_∞(s)` is the product over the infinite places of the complex unitary
groups and carries its Haar measure; here it is `TauCeti.infiniteAdelicUnitaryGroup`, whose
components are `TauCeti.infiniteAdelicUnitaryGroup.proj`, and the measure is a parameter, as in
`TauCeti.IsIdempotentKernel`. The size `‖x‖` is the named definition
`TauCeti.infiniteAdelicUnitaryGroup.size`.

[conv]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix CompactlySupported
open scoped ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

open infiniteAdelicUnitaryGroup

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- A cusp kernel of order `B` on `G_∞(s)` for the measure `μ`: an idempotent kernel `e` such that,
for the size `‖x‖ = ∏_w ‖x_w‖`, the function `|e(x)| ‖x‖ ^ (B + 1)` is integrable, the function
`|e(x)| ‖x‖ ^ B` is bounded, and `α ∗ e = e` for some continuous compactly supported `α`. -/
structure IsCuspKernel (μ : Measure (infiniteAdelicUnitaryGroup E s)) (B : ℕ)
    (e : infiniteAdelicUnitaryGroup E s → ℂ) : Prop extends IsIdempotentKernel e μ where
  /-- The moment of order `B + 1`: `|e(x)| ‖x‖ ^ (B + 1)` is integrable. -/
  integrable_mul_size_pow : Integrable (fun x ↦ ‖e x‖ * size x ^ (B + 1)) μ
  /-- Some continuous compactly supported `α` reproduces `e`: `∫ α(x) e(x⁻¹ y) dμ(x) = e(y)`. -/
  exists_integral_mul_eq :
    ∃ α : C_c(infiniteAdelicUnitaryGroup E s, ℂ), ∀ y, ∫ x, α x * e (x⁻¹ * y) ∂μ = e y
  /-- The decay of order `B`: `|e(x)| ‖x‖ ^ B` is bounded. -/
  exists_mul_size_pow_le : ∃ C : ℝ, ∀ x, ‖e x‖ * size x ^ B ≤ C

namespace IsCuspKernel

variable {μ : Measure (infiniteAdelicUnitaryGroup E s)} {B B' : ℕ}
  {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- A cusp kernel of order `B` decays like `‖x‖ ^ (-B)`: `|e(x)| ≤ C / ‖x‖ ^ B` for some `C`. -/
theorem exists_norm_le_div [Nonempty ι] (he : IsCuspKernel μ B e) :
    ∃ C : ℝ, ∀ x, ‖e x‖ ≤ C / size x ^ B := by
  obtain ⟨C, hC⟩ := he.exists_mul_size_pow_le
  exact ⟨C, fun x ↦ (le_div_iff₀ (pow_pos (one_pos.trans_le (one_le_size x)) B)).2 (hC x)⟩

variable [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- A cusp kernel of order `B` is a cusp kernel of every order `B' ≤ B`: the size is at least `1`,
so the moment and the decay of order `B'` are dominated by those of order `B`. -/
theorem of_le [Nonempty ι] (he : IsCuspKernel μ B e) (hB : B' ≤ B) : IsCuspKernel μ B' e where
  toIsIdempotentKernel := he.toIsIdempotentKernel
  integrable_mul_size_pow := by
    refine he.integrable_mul_size_pow.mono
      ((continuous_norm.comp he.continuous).mul
        (continuous_size.pow _)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have h1 := one_le_size x
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (norm_nonneg _)
  exists_integral_mul_eq := he.exists_integral_mul_eq
  exists_mul_size_pow_le := by
    obtain ⟨C, hC⟩ := he.exists_mul_size_pow_le
    exact ⟨C, fun x ↦ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_size x) hB) (norm_nonneg _)).trans (hC x)⟩

omit [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- The complex conjugate of a cusp kernel of order `B` is a cusp kernel of order `B`. -/
theorem star (he : IsCuspKernel μ B e) : IsCuspKernel μ B (star e) where
  toIsIdempotentKernel := he.toIsIdempotentKernel.star
  integrable_mul_size_pow := by simpa using he.integrable_mul_size_pow
  exists_integral_mul_eq := he.exists_integral_mul_eq.elim fun α hα ↦
    -- conjugate the identity `α ∗ e = e`
    ⟨Star.star α, fun y ↦ by simpa [← integral_conj] using congrArg conj (hα y)⟩
  exists_mul_size_pow_le := by simpa using he.exists_mul_size_pow_le

/-- On a compact `G_∞(s)` with a finite nonzero measure `μ`, the constant `μ(G_∞(s))⁻¹` is a cusp
kernel of every order: the size is bounded, and the constant reproduces itself under convolution
with itself. -/
theorem const [CompactSpace (infiniteAdelicUnitaryGroup E s)] [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (B : ℕ) : IsCuspKernel μ B fun _ ↦ ((μ.real Set.univ)⁻¹ : ℂ) := by
  have hk := IsIdempotentKernel.const hμ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_size (E := E) (s := s)).continuousOn
  have hbound (n : ℕ) (x : infiniteAdelicUnitaryGroup E s) :
      ‖((μ.real Set.univ)⁻¹ : ℂ)‖ * size x ^ n ≤ ‖((μ.real Set.univ)⁻¹ : ℂ)‖ * |M| ^ n := by
    have hx := (Real.norm_of_nonneg (size_nonneg x)).symm.trans_le (hM x (Set.mem_univ x))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg x) (hx.trans (le_abs_self M)) n)
      (norm_nonneg _)
  refine
    { toIsIdempotentKernel := hk
      integrable_mul_size_pow := Integrable.of_bound
        ((continuous_const.mul (continuous_size.pow _)).aestronglyMeasurable) _
        (.of_forall fun x ↦ (Real.norm_of_nonneg
          (mul_nonneg (norm_nonneg _) (pow_nonneg (size_nonneg x) _))).trans_le (hbound (B + 1) x))
      exists_integral_mul_eq := ⟨⟨ContinuousMap.const _ ((μ.real Set.univ)⁻¹ : ℂ),
        HasCompactSupport.of_compactSpace _⟩, fun y ↦ ?_⟩
      exists_mul_size_pow_le := ⟨_, hbound B⟩ }
  simpa only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.const_apply] using
    hk.integral_mul_inv_mul y

end IsCuspKernel

end TauCeti
