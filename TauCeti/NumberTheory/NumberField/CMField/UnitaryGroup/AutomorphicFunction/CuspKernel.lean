/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# Cusp kernels on the archimedean unitary group

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector and `G_∞(s)` the archimedean adelic unitary group
(`TauCeti.infiniteAdelicUnitaryGroup`). The *size* `‖x‖ = ∏_w ‖x_w‖` of `x ∈ G_∞(s)` is the product
over the infinite places of the operator norms of its components
(`TauCeti.infiniteAdelicUnitaryGroup.size`); for `ι` nonempty every factor is at least `1`, so the
size is at least `1` (`TauCeti.infiniteAdelicUnitaryGroup.one_le_size`).

A *cusp kernel of order `B`* on `G_∞(s)` for a measure `μ` (`TauCeti.IsCuspKernel`) is an
idempotent kernel `e` (`TauCeti.IsIdempotentKernel`) such that `|e(x)| ‖x‖ ^ (B + 1)` is
integrable, `|e(x)| ‖x‖ ^ B` is bounded, and `α ∗ e = e`, that is
`∫ α(x) e(x⁻¹ y) dμ(x) = e(y)` for all `y`, for some continuous compactly supported `α`.

For `ι` nonempty the size is at least `1`, so a cusp kernel of order `B` is one of every order
`B' ≤ B` (`TauCeti.IsCuspKernel.mono`), and it decays like `‖x‖ ^ (-B)`
(`TauCeti.IsCuspKernel.exists_norm_le_div`). The complex conjugate of a cusp kernel is one of the
same order (`TauCeti.IsCuspKernel.star`). When `G_∞(s)` is compact, as it is for definite signs,
the constant `μ(G_∞(s))⁻¹` is a cusp kernel of every order for every finite nonzero measure `μ`
(`TauCeti.IsCuspKernel.const`).

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.size`: the size `∏_w ‖x_w‖` of `x ∈ G_∞(s)`.
* `TauCeti.IsCuspKernel μ B e`: `e` is a cusp kernel of order `B` on `G_∞(s)` for `μ`.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.one_le_size`, `continuous_size`: the size is continuous and
  at least `1`.
* `TauCeti.IsCuspKernel.mono`: a cusp kernel of order `B` is one of order `B' ≤ B`.
* `TauCeti.IsCuspKernel.exists_norm_le_div`: `|e(x)| ≤ C / ‖x‖ ^ B`.
* `TauCeti.IsCuspKernel.star`: the conjugate of a cusp kernel is a cusp kernel of the same order.
* `TauCeti.IsCuspKernel.const`: on a compact `G_∞(s)`, the normalized constant is a cusp kernel.

## Provenance

`New.IsCuspKernel`, `New.IsCuspKernel.star` and `New.le_prod_opNorm` (for `one_le_size`) in
[`Lib/Adelic/AutomorphicForms/RealConvolution.lean`][conv] of grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC). There `G_∞(s)` is the product over the infinite places of the complex unitary
groups and carries its Haar measure; here it is main's `TauCeti.infiniteAdelicUnitaryGroup`, whose
components are main's `TauCeti.infiniteAdelicUnitaryGroup.proj`, and the measure is a parameter,
as in main's `TauCeti.IsIdempotentKernel`. The size `‖x‖` is a named definition here.

[conv]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix CompactlySupported
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

namespace infiniteAdelicUnitaryGroup

/-- The size `‖x‖ = ∏_w ‖x_w‖` of `x ∈ G_∞(s)`: the product over the infinite places of the
operator norms of the components of `x`. -/
def size (x : infiniteAdelicUnitaryGroup E s) : ℝ :=
  ∏ w : InfinitePlace E, ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖

/-- The defining formula of `TauCeti.infiniteAdelicUnitaryGroup.size`. -/
theorem size_def (x : infiniteAdelicUnitaryGroup E s) :
    size x = ∏ w : InfinitePlace E, ‖((proj s w x : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
  -- unfolds the definition
  (rfl)

/-- The size of an element of `G_∞(s)` is nonnegative. -/
theorem size_nonneg (x : infiniteAdelicUnitaryGroup E s) : 0 ≤ size x :=
  Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

/-- For `ι` nonempty, the size of an element of `G_∞(s)` is at least `1`: each component is a
unitary matrix for `diag s`, of operator norm at least `1`. -/
theorem one_le_size [Nonempty ι] (x : infiniteAdelicUnitaryGroup E s) : 1 ≤ size x := by
  have hd : diagonal (fun i ↦ ((s i : ℤ) : ℂ)) ∈ unitary (Matrix ι ι ℂ) := by
    rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, Unitary.mem_iff]
  exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl
    fun w _ ↦ one_le_norm_val_of_mem_unitaryGroupOf hd (proj s w x).property

/-- The size is continuous on `G_∞(s)`. -/
theorem continuous_size : Continuous (size (E := E) (s := s)) :=
  continuous_finsetProd _ fun w _ ↦ continuous_norm.comp <|
    Units.continuous_val.comp <| continuous_subtypeVal.comp (continuous_proj w)

end infiniteAdelicUnitaryGroup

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
theorem mono [Nonempty ι] (he : IsCuspKernel μ B e) (hB : B' ≤ B) : IsCuspKernel μ B' e where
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
  continuous := he.continuous.star
  integrable := (starL' ℝ).integrable_comp_iff.2 he.integrable
  apply_inv g := by simp [he.apply_inv]
  apply_one_ne_zero := by simpa using he.apply_one_ne_zero
  integral_mul_mul_inv_mul x y := by
    simpa [← integral_conj] using congrArg conj (he.integral_mul_mul_inv_mul x y)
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
  have hpos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top μ _)
  have hc : ((μ.real Set.univ : ℂ)⁻¹ * (μ.real Set.univ : ℂ)) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne')
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_size (E := E) (s := s)).continuousOn
  have hbound (n : ℕ) (x : infiniteAdelicUnitaryGroup E s) :
      ‖((μ.real Set.univ)⁻¹ : ℂ)‖ * size x ^ n ≤ ‖((μ.real Set.univ)⁻¹ : ℂ)‖ * |M| ^ n := by
    have hx := (Real.norm_of_nonneg (size_nonneg x)).symm.trans_le (hM x (Set.mem_univ x))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg x) (hx.trans (le_abs_self M)) n)
      (norm_nonneg _)
  refine
    { continuous := continuous_const
      integrable := integrable_const _
      apply_inv := fun _ ↦ by simp [Complex.conj_ofReal]
      apply_one_ne_zero := inv_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne')
      integral_mul_mul_inv_mul := fun _ _ ↦ ?_
      integrable_mul_size_pow := ?_
      exists_integral_mul_eq := ⟨CompactlySupportedContinuousMap.continuousMapEquiv
        (ContinuousMap.const _ ((μ.real Set.univ)⁻¹ : ℂ)), fun _ ↦ ?_⟩
      exists_mul_size_pow_le := ⟨_, hbound B⟩ }
  · rw [integral_const, Complex.real_smul,
      div_self (inv_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne'))]
    linear_combination (μ.real Set.univ : ℂ)⁻¹ * hc
  · exact Integrable.of_bound
      ((continuous_const.mul (continuous_size.pow _)).aestronglyMeasurable) _
      (.of_forall fun x ↦ (Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (pow_nonneg (size_nonneg x) _))).trans_le (hbound (B + 1) x))
  · -- the compactly supported map is the constant `μ(G_∞(s))⁻¹` by definition (defeq)
    change ∫ _, ((μ.real Set.univ)⁻¹ : ℂ) * ((μ.real Set.univ)⁻¹ : ℂ) ∂μ = _
    rw [integral_const, Complex.real_smul]
    linear_combination (μ.real Set.univ : ℂ)⁻¹ * hc

end IsCuspKernel

end TauCeti
