/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The `Lᵖ` seminorm of pointwise norms

Passing from an almost everywhere strongly measurable function `f` to its pointwise norms
`x ↦ ‖f x‖` does not change the `Lᵖ` seminorm, for values in any seminormed additive group
(`MeasureTheory.eLpNorm_norm_of_seminormedAddGroup`). Mathlib's `MeasureTheory.eLpNorm_norm`
states this for normed additive commutative groups only. Similarly, the `Lᵖ` seminorm of a finite
sum of almost everywhere nonnegative real functions is that of the sum of their `ℝ≥0∞`-valued
versions (`MeasureTheory.eLpNorm_sum_ofReal`), a finite-sum form of Mathlib's
`MeasureTheory.eLpNorm_ofReal`. Multiplying the summands by vectors of extended norm one
almost everywhere does not change the `Lᵖ` seminorm of the sum of pointwise extended norms
(`MeasureTheory.eLpNorm_sum_eNorm_smul_of_eNorm_eq_one`). The `L^(q / t)` seminorm of `‖f‖ ^ t` is
at most the `t`-th power of the `L^q` seminorm of `f`, including for `t = 0`
(`MeasureTheory.eLpNorm_norm_rpow_le`).

For a nonzero measure, a function whose values almost everywhere have norm `c` has the `Lᵖ`
seminorm of the constant function `c` for every `p ≠ 0`
(`MeasureTheory.eLpNorm_eq_ofReal_of_ae_norm_eq`). A function whose values almost everywhere have
norm `1` is almost everywhere nonzero (`MeasureTheory.ae_ne_zero_of_ae_norm_eq_one`) and
essentially bounded (`MeasureTheory.memLp_top_of_ae_norm_eq_one`), and so is its inverse when it
takes values in a normed division ring (`MeasureTheory.memLp_top_inv_of_ae_norm_eq_one`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [SeminormedAddGroup E]

/-- Passing to pointwise norms does not change the `Lᵖ` seminorm of an almost everywhere strongly
measurable function with values in a seminormed additive group. This generalizes Mathlib's
`MeasureTheory.eLpNorm_norm` from normed additive commutative groups. The measurability hypothesis
is needed because `eLpNorm` is `∞` on functions that are not almost everywhere strongly
measurable, while `x ↦ ‖f x‖` may still be. -/
@[simp]
theorem eLpNorm_norm_of_seminormedAddGroup (f : α → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x => ‖f x‖) p μ = eLpNorm f p μ :=
  eLpNorm_congr_eNorm_ae (continuous_norm.comp_aestronglyMeasurable hf) hf
    (.of_forall fun _ => eNorm_eq_iff_norm_eq.2 (Real.norm_of_nonneg (norm_nonneg _)))

/-- For `0 ≤ t` and `0 < q`, the `L^(q / t)` seminorm of `‖f‖ ^ t` is at most the `t`-th power of
the `L^q` seminorm of `f`. For `0 < t` and almost everywhere strongly measurable `f` this is an
equality, a case of Mathlib's `MeasureTheory.eLpNorm_norm_rpow`; for `t = 0` the left side is the
`L^∞` seminorm of the constant `1`, which vanishes if `μ = 0`. -/
theorem eLpNorm_norm_rpow_le (f : α → E) {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    eLpNorm (fun x ↦ ‖f x‖ ^ t) (ENNReal.ofReal (t / q))⁻¹ μ ≤
      eLpNorm f (ENNReal.ofReal q) μ ^ t := by
  by_cases hf : AEStronglyMeasurable f μ
  · have hf' := continuous_norm.comp_aestronglyMeasurable hf
    rw [← eLpNorm_norm_of_seminormedAddGroup f hf]
    refine TauCeti.eLpNorm_le_eLpNorm_rpow ht (hf'.aemeasurable.pow_const t).aestronglyMeasurable
      (by rw [inv_inv, ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv]) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg _)]
  rcases ht.eq_or_lt with rfl | ht
  · simp only [Real.rpow_zero, ENNReal.rpow_zero]
    exact (eLpNorm_le_of_ae_bound (C := 1) aestronglyMeasurable_const
      (.of_forall fun _ ↦ by simp)).trans (by simp)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_rpow_of_pos ht]
    exact le_top

/-- For a nonzero measure, a function whose values almost everywhere have norm `c` has the
same `Lᵖ` seminorm as the constant function `c`, for every `p ≠ 0`. This is the almost everywhere
norm version of Mathlib's `MeasureTheory.eLpNorm_const`. -/
theorem eLpNorm_eq_ofReal_of_ae_norm_eq {f : α → E} (hf : AEStronglyMeasurable f μ) {c : ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ = c) (hp : p ≠ 0) (hμ : μ ≠ 0) :
    eLpNorm f p μ = ENNReal.ofReal c * μ Set.univ ^ (1 / p.toReal) := by
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨x, hx⟩ := h.exists
  have hc : 0 ≤ c := hx ▸ norm_nonneg _
  rw [eLpNorm_congr_eNorm_ae (g := fun _ : α => c) hf aestronglyMeasurable_const
      (h.mono fun x hx => eNorm_eq_iff_norm_eq.2 (by rw [hx, Real.norm_of_nonneg hc])),
    eLpNorm_const _ hp hμ, Real.eNorm_eq_ofReal hc]

/-- The `Lᵖ` seminorm of a finite sum of almost everywhere nonnegative real functions is that of the
sum of their `ℝ≥0∞`-valued versions. This is the finite-sum form of Mathlib's
`MeasureTheory.eLpNorm_ofReal`. -/
theorem eLpNorm_sum_ofReal {ι : Type*} {s : Finset ι} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ᵐ[μ] f i) :
    eLpNorm (fun x ↦ ∑ i ∈ s, ENNReal.ofReal (f i x)) p μ =
      eLpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  have hf' : ∀ᵐ x ∂μ, ∀ i ∈ s, 0 ≤ f i x := (Filter.eventually_all_finset s).2 hf
  rw [← eLpNorm_ofReal _ (hf'.mono fun x hx ↦ Finset.sum_nonneg hx)]
  exact eLpNorm_congr_ae (hf'.mono fun x hx ↦ (ENNReal.ofReal_sum_of_nonneg hx).symm)

/-- Multiplying the summands by vectors of extended norm one almost everywhere does not change
the `Lᵖ` seminorm of the sum of pointwise extended norms. For instance, real functions `a i`
times unit vectors `e_(U i)` of `ℓ¹` have the mixed norms of the `a i`. -/
theorem eLpNorm_sum_eNorm_smul_of_eNorm_eq_one {ι 𝕜 F : Type*} [ENorm 𝕜] [ENorm F] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] {s : Finset ι} (a : ι → α → 𝕜) {g : ι → α → F}
    (hg : ∀ i ∈ s, ∀ᵐ x ∂μ, ‖g i x‖ₑ = 1) :
    eLpNorm (fun x ↦ ∑ i ∈ s, ‖a i x • g i x‖ₑ) p μ = eLpNorm (fun x ↦ ∑ i ∈ s, ‖a i x‖ₑ) p μ := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [(Filter.eventually_all_finset s).2 hg] with x hx
  exact Finset.sum_congr rfl fun i hi ↦ by rw [eNorm_smul, hx i hi, mul_one]

/-- A function whose values almost everywhere have norm `1` is almost everywhere nonzero. -/
theorem ae_ne_zero_of_ae_norm_eq_one {u : α → E} (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    ∀ᵐ x ∂μ, u x ≠ 0 :=
  h1.mono fun x hx h0 ↦ by simp [h0] at hx

/-- An almost everywhere strongly measurable function whose values almost everywhere have norm `1`
is essentially bounded. -/
theorem memLp_top_of_ae_norm_eq_one {u : α → E} (hu : AEStronglyMeasurable u μ)
    (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) : MemLp u ∞ μ :=
  memLp_top_of_bound_eNorm hu 1 (h1.mono fun x hx ↦ by simp [← ofReal_norm, hx])

/-- The inverse of an almost everywhere strongly measurable function whose values almost
everywhere have norm `1` is essentially bounded. -/
theorem memLp_top_inv_of_ae_norm_eq_one {𝕜 : Type*} [NormedDivisionRing 𝕜] {u : α → 𝕜}
    (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) : MemLp u⁻¹ ∞ μ :=
  memLp_top_of_ae_norm_eq_one hu.inv₀ (h1.mono fun x hx ↦ by simp [hx])

end MeasureTheory
