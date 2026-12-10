/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Bochner
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Averaging over a set in the Bochner couple

Let `(X₀, X₁)` be a compatible couple of Banach spaces and `1 ≤ p₀, p₁ ≤ ∞`. The Bochner couple
has the endpoints `L^{p₀}(μ; X₀)` and `TauCeti.bochnerUpperEndpoint`, which is all of
`L^{p₁}(μ; X₁)` for `p₁ < ∞` but only its classes of σ-finite support for `p₁ = ∞`. For a set `s`
of finite measure, averaging over `s`, `f ↦ ⨍_s f`, maps `L^{p₀}(μ; X₀)` to `X₀` and the upper
endpoint to `X₁`. The two maps agree on the intersection of the Bochner couple
(`TauCeti.CompatibleCouple.fstToSum_setAverage_interFst`), so they form a map of couples from the
Bochner couple to `(X₀, X₁)`. It induces maps on the sums and on the intersections.

Averaging over `s` the indicator `𝟙_t x` of a measurable set `t` of finite measure, with
`x ∈ X₀ + X₁`, gives `(μ.real s)⁻¹ μ.real (t ∩ s) x`
(`TauCeti.CompatibleCouple.bochnerSetAverage_bochnerIndicator`). Hence on a simple function
`∑ j, 𝟙_{A j} x j` over pairwise disjoint measurable cells of finite measure, averaging over a cell
`A i` of positive measure recovers `x i`
(`TauCeti.CompatibleCouple.bochnerSetAverage_sum_bochnerIndicator`).

## Main definitions

* `TauCeti.CompatibleCouple.bochnerSetAverage`: averaging over `s`, from the sum of the Bochner
  couple `(L^{p₀}(μ; X₀), bochnerUpperEndpoint 𝕜 X₁ p₁ μ)` to `X₀ + X₁`.
* `TauCeti.CompatibleCouple.interSetAverage`: averaging over `s`, from the intersection of the
  Bochner couple `(L^{p₀}(μ; X₀), bochnerUpperEndpoint 𝕜 X₁ p₁ μ)` to `X₀ ∩ X₁`.

## Main statements

* `TauCeti.CompatibleCouple.bochnerSetAverage_bochnerIndicator`: the average over `s` of an
  indicator `𝟙_t x`.
* `TauCeti.CompatibleCouple.bochnerSetAverage_sum_bochnerIndicator`: averaging a simple function
  over one of its cells of positive measure gives its value on that cell.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V α : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace X₀] [CompleteSpace X₁]
  {mα : MeasurableSpace α} {μ : Measure α} (C : CompatibleCouple 𝕜 X₀ X₁ V)
  {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {s : Set α}

/-- For an element of the intersection of the Bochner couple, its two components have the same
average over any set, as elements of `X₀ + X₁`. -/
theorem fstToSum_setAverage_interFst (s : Set α) (x : (C.bochnerCouple p₀ p₁ μ).inter) :
    C.fstToSum (⨍ a in s, (C.bochnerCouple p₀ p₁ μ).interFst x a ∂μ) =
      C.sndToSum (⨍ a in s, ((C.bochnerCouple p₀ p₁ μ).interSnd x : Lp X₁ p₁ μ) a ∂μ) := by
  rcases eq_or_ne (μ s) ∞ with hμs | hμs
  · simp [setAverage_eq, Measure.real, hμs]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  have hfg : ∀ᵐ a ∂μ, C.fstToSum (x.val.1 a) = C.sndToSum ((x.val.2 : Lp X₁ p₁ μ) a) := by
    filter_upwards [C.mem_bochnerCouple_inter_iff.1 x.property] with a ha
    exact C.sumSpace_ext (by rwa [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum])
  have h₀ := (C.fstToSum.restrictScalars ℝ).average_comp_comm
    (((Lp.memLp x.val.1).restrict s).integrable Fact.out)
  have h₁ := (C.sndToSum.restrictScalars ℝ).average_comp_comm
    (((Lp.memLp (x.val.2 : Lp X₁ p₁ μ)).restrict s).integrable Fact.out)
  simp only [ContinuousLinearMap.coe_restrictScalars'] at h₀ h₁
  rw [interFst_apply, interSnd_apply, ← h₀, ← h₁]
  exact average_congr (ae_restrict_of_ae hfg)

variable (p₀ p₁) in
/-- Averaging over a set `s` of finite measure, as a map from the sum of the Bochner couple
`(L^{p₀}(μ; X₀), bochnerUpperEndpoint 𝕜 X₁ p₁ μ)` to `X₀ + X₁`. It is induced by averaging on each
endpoint (`bochnerSetAverage_fstToSum`, `bochnerSetAverage_sndToSum`). -/
def bochnerSetAverage (hμs : μ s ≠ ∞) : (C.bochnerCouple p₀ p₁ μ).SumSpace →L[𝕜] C.SumSpace :=
  (C.bochnerCouple p₀ p₁ μ).sumLift
    (C.fstToSum.comp (Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top))
    (C.sndToSum.comp ((Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top).comp
      (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL))
    fun x ↦ by simpa using C.fstToSum_setAverage_interFst s x

/-- `bochnerSetAverage` is the map of sums induced by averaging over `s` on each endpoint. -/
theorem bochnerSetAverage_def (hμs : μ s ≠ ∞) :
    C.bochnerSetAverage p₀ p₁ hμs = (C.bochnerCouple p₀ p₁ μ).sumLift
      (C.fstToSum.comp (Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top))
      (C.sndToSum.comp ((Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top).comp
        (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL))
      (fun x ↦ by simpa using C.fstToSum_setAverage_interFst s x) :=
  (rfl)

/-- On the lower endpoint, `bochnerSetAverage` is the average over `s`. -/
@[simp]
theorem bochnerSetAverage_fstToSum (hμs : μ s ≠ ∞) (f : Lp X₀ p₀ μ) :
    C.bochnerSetAverage p₀ p₁ hμs ((C.bochnerCouple p₀ p₁ μ).fstToSum f) =
      C.fstToSum (⨍ a in s, f a ∂μ) := by
  simp [bochnerSetAverage]

/-- On the upper endpoint, `bochnerSetAverage` is the average over `s`. -/
@[simp]
theorem bochnerSetAverage_sndToSum (hμs : μ s ≠ ∞) (g : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    C.bochnerSetAverage p₀ p₁ hμs ((C.bochnerCouple p₀ p₁ μ).sndToSum g) =
      C.sndToSum (⨍ a in s, (g : Lp X₁ p₁ μ) a ∂μ) := by
  simp [bochnerSetAverage]

/-- Averaging over `s` the indicator `𝟙_t x` of a measurable set `t` of finite measure, with
`x ∈ X₀ + X₁`, gives `(μ.real s)⁻¹ μ.real (t ∩ s) x`, the real scalar acting through `𝕜`. -/
theorem bochnerSetAverage_bochnerIndicator (hμs : μ s ≠ ∞) {t : Set α} (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) (x : C.SumSpace) :
    C.bochnerSetAverage p₀ p₁ hμs (C.bochnerIndicator p₀ p₁ ht hμt x) =
      algebraMap ℝ 𝕜 ((μ.real s)⁻¹ * μ.real (t ∩ s)) • x := by
  obtain ⟨y₀, y₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq x
  simp only [map_add, bochnerIndicator_fstToSum, bochnerIndicator_sndToSum,
    bochnerSetAverage_fstToSum, bochnerSetAverage_sndToSum, coe_bochnerUpperIndicatorL_apply,
    setAverage_indicatorConstLp, smul_add, ← map_smul, algebraMap_smul, smul_smul]

/-- Averaging the simple function `∑ j, 𝟙_{A j} x j` over pairwise disjoint measurable cells of
finite measure over a cell `A i` of positive measure gives its value `x i` on that cell. -/
theorem bochnerSetAverage_sum_bochnerIndicator {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {i : ι} (hi : μ (A i) ≠ 0)
    (x : ι → C.SumSpace) :
    C.bochnerSetAverage p₀ p₁ (hμA i)
      (∑ j, C.bochnerIndicator p₀ p₁ (hA j) (hμA j) (x j)) = x i := by
  classical
  have hi' : μ.real (A i) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hi, hμA i⟩
  have h (j : ι) (u : C.SumSpace) :
      C.bochnerSetAverage p₀ p₁ (hμA i) (C.bochnerIndicator p₀ p₁ (hA j) (hμA j) u) =
        if j = i then u else 0 := by
    rw [bochnerSetAverage_bochnerIndicator]
    split_ifs with hji
    · subst hji
      rw [inter_self, inv_mul_cancel₀ hi', map_one, one_smul]
    · simp [(hd hji).inter_eq]
  simp [map_sum, h]

variable (p₀ p₁) in
/-- Averaging over a set `s` of finite measure, as a map from the intersection of the Bochner
couple `(L^{p₀}(μ; X₀), bochnerUpperEndpoint 𝕜 X₁ p₁ μ)` to `X₀ ∩ X₁` (`coe_interSetAverage_fst`,
`coe_interSetAverage_snd`). -/
def interSetAverage (hμs : μ s ≠ ∞) : (C.bochnerCouple p₀ p₁ μ).inter →L[𝕜] C.inter :=
  (C.bochnerCouple p₀ p₁ μ).interMap (Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top)
    ((Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top).comp (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL)
    fun x ↦ by simpa using C.fstToSum_setAverage_interFst s x

/-- `interSetAverage` is the map of intersections induced by averaging over `s` on each
endpoint. -/
theorem interSetAverage_def (hμs : μ s ≠ ∞) :
    C.interSetAverage p₀ p₁ hμs = (C.bochnerCouple p₀ p₁ μ).interMap
      (Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top)
      ((Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top).comp (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL)
      (fun x ↦ by simpa using C.fstToSum_setAverage_interFst s x) :=
  (rfl)

/-- The `X₀`-component of `interSetAverage` is the average of the first component. -/
@[simp]
theorem coe_interSetAverage_fst (hμs : μ s ≠ ∞) (y : (C.bochnerCouple p₀ p₁ μ).inter) :
    (C.interSetAverage p₀ p₁ hμs y).val.1 = ⨍ a in s, y.val.1 a ∂μ := by
  simp [interSetAverage]

/-- The `X₁`-component of `interSetAverage` is the average of the second component. -/
@[simp]
theorem coe_interSetAverage_snd (hμs : μ s ≠ ∞) (y : (C.bochnerCouple p₀ p₁ μ).inter) :
    (C.interSetAverage p₀ p₁ hμs y).val.2 = ⨍ a in s, (y.val.2 : Lp X₁ p₁ μ) a ∂μ := by
  simp [interSetAverage]

end TauCeti.CompatibleCouple
