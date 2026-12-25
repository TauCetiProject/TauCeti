/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.AtomicNorm
import TauCeti.MeasureTheory.Function.AEEqOfSuperlevel
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.DominatedSeries
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Operators of weak type `(1, 1)` bounded on atoms are bounded from the atomic Hardy space to `L¹`

Let `T` send functions `X → 𝕜` to functions `Y → F`, where `X` and `Y` carry measures `μ` and `ν`,
be additive and homogeneous almost everywhere on integrable functions, and satisfy a weak-type
`(1, 1)` bound with finite constant `C₁`. If `‖T a‖₁ ≤ C_at` for every `(1, q)`-atom `a`, then
`‖T f‖₁ ≤ C_at * eAtomicNorm f q μ` for every `f` with finite atomic norm
(`TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`). This is the passage from atoms to `H¹_q`
in Coifman and Weiss (1977).

For a representation `f = ∑ c n • a n` with summable coefficients, the partial sums converge to
`f` in `L¹`, so their images converge to `T f` in measure by the weak-type bound. The image of
each partial sum has `L¹` seminorm at most `C_at` times the sum of the `‖c n‖ₑ`, and this
bound passes to the limit in measure.

## Main declarations

* `TauCeti.eLpNorm_one_le_mul_eAtomicNorm_of_weakType`: the bound
  `eLpNorm (T f) 1 ν ≤ C_at * eAtomicNorm f q μ` for `eAtomicNorm f q μ ≠ ∞`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {X Y 𝕜 F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]
  [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {μ : Measure X} {ν : Measure Y} {q : ℝ≥0∞}
  {T : (X → 𝕜) → Y → F} {C₁ C_at : ℝ≥0∞}

/-- The bound for one representation `f = ∑ c n • a n` with summable coefficients. -/
private theorem eLpNorm_one_le_of_representation
    (hC₁ : C₁ ≠ ∞) (hCat : C_at ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[ν] T f + T g)
    (hsmul : ∀ (c : 𝕜) f, Integrable f μ → T (c • f) =ᵐ[ν] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * ν {y | t < ‖T f y‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 ν ≤ C_at)
    {f : X → 𝕜} {c : ℕ → 𝕜} {a : ℕ → X → 𝕜} (ha : ∀ n, IsHardyAtom (a n) q μ)
    (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) (hfin : ∑' n, ‖c n‖ₑ ≠ ∞) :
    eLpNorm (T f) 1 ν ≤ C_at * ∑' n, ‖c n‖ₑ := by
  let u : ℕ → X → 𝕜 := fun n ↦ c n • a n
  have hu : ∀ n, Integrable (u n) μ := fun n ↦ (ha n).integrable.smul (c n)
  have hu1 : ∀ n, eLpNorm (u n) 1 μ ≤ ‖c n‖ₑ := fun n ↦
    (eLpNorm_const_smul (c n) (a n) 1 μ).trans_le
      (mul_le_of_le_one_right' (ha n).eLpNorm_one_le_one)
  have hsumu : ∀ᵐ x ∂μ, HasSum (fun n ↦ u n x) (f x) := by
    simpa only [u, Pi.smul_apply, smul_eq_mul] using hsum
  have hf : Integrable f μ :=
    memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_pos zero_lt_one).2 <|
      (eLpNorm_one_le_eAtomicNorm.trans (eAtomicNorm_le ha hsum)).trans_lt hfin.lt_top
  -- The images of the terms.
  have hTu : ∀ n, eLpNorm (T (u n)) 1 ν ≤ C_at * ‖c n‖ₑ := fun n ↦ by
    have h1 : T (u n) =ᵐ[ν] c n • T (a n) := hsmul (c n) (a n) (ha n).integrable
    rw [eLpNorm_congr_ae h1, eLpNorm_const_smul, mul_comm]
    exact mul_le_mul_left (hatom _ (ha n)) _
  -- The images of the partial sums are bounded in `L¹` by `C_at * ∑' n, ‖c n‖ₑ`.
  have hbound : ∀ N, eLpNorm (T (∑ n ∈ Finset.range N, u n)) 1 ν ≤ C_at * ∑' n, ‖c n‖ₑ :=
    fun N ↦ by
    rw [eLpNorm_congr_ae (apply_finsetSum_ae_eq_sum_of_ae_additive hadd _ fun n _ ↦ hu n)]
    refine (eLpNorm_sum_le le_rfl).trans ?_
    calc ∑ n ∈ Finset.range N, eLpNorm (T (u n)) 1 ν
        ≤ ∑ n ∈ Finset.range N, C_at * ‖c n‖ₑ := Finset.sum_le_sum fun n _ ↦ hTu n
      _ = C_at * ∑ n ∈ Finset.range N, ‖c n‖ₑ := by rw [Finset.mul_sum]
      _ ≤ C_at * ∑' n, ‖c n‖ₑ := by gcongr; exact sum_le_tsum _
  -- The partial sums converge to `f` in `L¹`, so their images converge to `T f` in measure.
  have hL1 : Tendsto (fun N ↦ eLpNorm ((∑ n ∈ Finset.range N, u n) - f) 1 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_sum_range_sub le_rfl hsumu (ne_top_of_le_ne_top hfin (tsum_le_tsum hu1))
  have hTIM := tendstoInMeasure_of_weakType_of_tendsto_eLpNorm
    (g := fun N ↦ ∑ n ∈ Finset.range N, u n)
    hC₁ hadd hweak (fun N ↦ integrable_finsetSum' _ fun n _ ↦ hu n) hf hL1
  have hTmeas : ∀ N, AEStronglyMeasurable (T (∑ n ∈ Finset.range N, u n)) ν := fun N ↦
    aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hCat hfin) (hbound N))
  exact eLpNorm_le_of_tendstoInMeasure (.of_forall hbound) hTIM hTmeas

/-- **Operators of weak type `(1, 1)` bounded on atoms are bounded from `H¹_q` to `L¹`.** Let
`T` send functions `X → 𝕜` to functions `Y → F`, where `X` and `Y` carry measures `μ` and
`ν`, be additive and homogeneous almost everywhere on integrable functions, and satisfy a
weak-type `(1, 1)` bound with finite constant `C₁`. If
`eLpNorm (T a) 1 ν ≤ C_at` for every `(1, q)`-atom `a`, then
`eLpNorm (T f) 1 ν ≤ C_at * eAtomicNorm f q μ` whenever `eAtomicNorm f q μ ≠ ∞`. -/
theorem eLpNorm_one_le_mul_eAtomicNorm_of_weakType
    (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[ν] T f + T g)
    (hsmul : ∀ (c : 𝕜) f, Integrable f μ → T (c • f) =ᵐ[ν] c • T f)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * ν {y | t < ‖T f y‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hatom : ∀ a, IsHardyAtom a q μ → eLpNorm (T a) 1 ν ≤ C_at)
    {f : X → 𝕜} (hf : eAtomicNorm f q μ ≠ ∞) :
    eLpNorm (T f) 1 ν ≤ C_at * eAtomicNorm f q μ := by
  -- A representation with finite coefficient sum exists.
  obtain ⟨c₀, a₀, ha₀, hsum₀, hlt₀⟩ := eAtomicNorm_lt_iff.1 hf.lt_top
  by_cases hCat : C_at = ∞
  · by_cases hf0 : eAtomicNorm f q μ = 0
    · have hf0' : f =ᵐ[μ] 0 := (eAtomicNorm_eq_zero_iff (ha₀ 0).one_le).1 hf0
      rw [hCat, eLpNorm_congr_ae (ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral
        (A := C₁) (f := f) (fun t _ ↦ hweak f ((integrable_zero _ _ _).congr hf0'.symm) t) hf0'),
        eLpNorm_zero]
      exact zero_le
    · rw [hCat, ENNReal.top_mul hf0]
      exact le_top
  have hrep := fun {c : ℕ → 𝕜} {a : ℕ → X → 𝕜} (ha : ∀ n, IsHardyAtom (a n) q μ)
    (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ c n * a n x) (f x)) (hfin : ∑' n, ‖c n‖ₑ ≠ ∞) ↦
    eLpNorm_one_le_of_representation (T := T) hC₁ hCat hadd hsmul hweak hatom ha hsum hfin
  by_cases hCat0 : C_at = 0
  · rw [hCat0, zero_mul]
    exact (hrep ha₀ hsum₀ hlt₀.ne).trans (by rw [hCat0, zero_mul])
  · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat), le_eAtomicNorm_iff]
    intro c a ha hsum
    rw [ENNReal.div_le_iff_le_mul (Or.inl hCat0) (Or.inl hCat), mul_comm]
    by_cases hfin : ∑' n, ‖c n‖ₑ = ∞
    · rw [hfin, ENNReal.mul_top hCat0]
      exact le_top
    · exact hrep ha hsum hfin

end TauCeti
