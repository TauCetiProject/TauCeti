/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Kernel.Composition.Swap
public import TauCeti.Probability.Kernel.Stieltjes
public import TauCeti.Probability.Process.Predictable.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Martingale.Basic

/-!
# The Doléans measure of an increasing process

Let `A : ι → Ω → ℝ` be a process with nondecreasing right-continuous paths, and `P` a measure on
`Ω`. Each path has a Stieltjes measure `dA(ω)` on `ι`. The *Doléans measure* of `A` is the measure
`C ↦ E[∫ 1_C(t, ω) dA_t(ω)]` on `ι × Ω`. The time index may have gaps, as `ℕ` has.

The Doléans measure of the predictable quadratic variation of a square-integrable martingale is the
measure whose `L²` space contains the integrands of the isometric stochastic integral. The Doléans
measure is also the tool for the uniqueness of the Doob–Meyer decomposition: if two integrable
increasing processes differ by a martingale, their Doléans measures agree on predictable sets.

## Main definitions

* `MeasureTheory.Measure.doleansMeasureOfMono P A`: the Doléans measure of `A` under `P`. It is
  defined for every process, and the formula above holds when `P` is s-finite and
  `ω ↦ dA(ω)` is measurable; otherwise the measure is `0`. If the closed intervals of `ι` are
  compact (`CompactIccSpace`), then `ω ↦ dA(ω)` is measurable when every `A t` is measurable and the
  paths are nondecreasing and right-continuous (`TauCeti.measurable_stieltjesMeasureOfMono`).

## Main statements

* `MeasureTheory.Measure.doleansMeasureOfMono_apply`, `lintegral_doleansMeasureOfMono`,
  `integral_doleansMeasureOfMono`: the Doléans measure of a set, and the integral of a function for
  the Doléans measure, are iterated integrals.
* `AEMeasurable.lintegral_stieltjesMeasureOfMono`: the inner integrals of these iterated integrals
  are almost everywhere measurable functions of `ω`.
* `MeasureTheory.Measure.doleansMeasureOfMono_mono`,
  `MeasureTheory.Measure.doleansMeasureOfMono_smul_left`,
  `MeasureTheory.Measure.doleansMeasureOfMono_const_mul`: the Doléans measure is monotone in `P` and
  in `dA`, if the larger measure on `Ω` is s-finite and the larger family of Stieltjes measures is
  measurable. It is multiplied by `c` when `P` is, for `c < ∞`, or when `A` is, for `c ≥ 0`.
* `MeasureTheory.Measure.doleansMeasureOfMono_Ioc_prod`: if `a ≤ b` and `A b - A a` is integrable
  on `F`, the mass of `(a, b] × F` is `E[1_F (A b - A a)]`, with variants for `[⊥, b] × F` and
  `(a, ⊤] × F`.
* `MeasureTheory.Measure.doleansMeasureOfMono_univ_eq_iSup`,
  `isFiniteMeasure_doleansMeasureOfMono_of_integral_le`: the total mass is the supremum of the
  expectations of `A t - A ⊥`, so the measure is finite if these are bounded.
* `MeasureTheory.Martingale.trim_doleansMeasureOfMono_eq`, `Martingale.doleansMeasureOfMono_eq`: if
  `A` and `B` have nondecreasing right-continuous paths, the increments `A t - A ⊥` are integrable
  and `A - B` is a martingale for a σ-finite filtration, then the Doléans measures of `A` and `B`
  agree on predictable sets. Here `ι` has a bottom element and compact closed intervals.
  Hence `E[∫ H dA] = E[∫ H dB]` for predictable `H`, nonnegative
  (`Martingale.lintegral_lintegral_stieltjesMeasureOfMono_eq`) or integrable
  (`Martingale.integral_integral_stieltjesMeasureOfMono_eq`).

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoleansMeasureOfMono.lean` by Rémy Degenne, declaration
`doleansMeasureOfMono` and the lemmas about it. There the agreement on the whole predictable
σ-algebra is proved for an index with a last time. Here no last time is required, because countably
many elementary predictable sets of finite mass cover `ι × Ω`. The other hypotheses on the index, on
the filtration and on the increments of `A` are those listed above.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §13.
* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, Science Press and CRC
  Press, 1992, Chapter V.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {P : Measure Ω} {A B : ι → Ω → ℝ}

namespace Measure

/-- The **Doléans measure** `C ↦ E[∫ 1_C(t, ω) dA_t(ω)]` on `ι × Ω` of a process `A`, where `dA(ω)`
is the Stieltjes measure of the path of `A`. The formula holds if `P` is s-finite and `ω ↦ dA(ω)` is
measurable (`doleansMeasureOfMono_apply`); otherwise the measure is `0`
(`doleansMeasureOfMono_of_not_sfinite`, `doleansMeasureOfMono_of_not_measurable`). -/
def doleansMeasureOfMono (P : Measure Ω) (A : ι → Ω → ℝ) : Measure (ι × Ω) :=
  P.swapCompProd (stieltjesKernelOfMono A)

/-- The Doléans measure is the image by `Prod.swap` of the composition-product of `P` with the
kernel of the Stieltjes measures of the paths. -/
theorem doleansMeasureOfMono_def (P : Measure Ω) (A : ι → Ω → ℝ) :
    P.doleansMeasureOfMono A = (P ⊗ₘ stieltjesKernelOfMono A).map Prod.swap := by
  rw [doleansMeasureOfMono, swapCompProd_def]

/-- The Doléans measure is `0` if `P` is not s-finite. -/
@[simp]
theorem doleansMeasureOfMono_of_not_sfinite (A : ι → Ω → ℝ) (hP : ¬ SFinite P) :
    P.doleansMeasureOfMono A = 0 := by
  rw [doleansMeasureOfMono_def, compProd_of_not_sfinite _ _ hP, Measure.map_zero]

/-- The Doléans measure is `0` if the Stieltjes measures of the paths of `A` do not form a
measurable family. -/
@[simp]
theorem doleansMeasureOfMono_of_not_measurable (P : Measure Ω)
    (hA : ¬ Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)) :
    P.doleansMeasureOfMono A = 0 := by
  rw [doleansMeasureOfMono_def, stieltjesKernelOfMono_of_not_measurable hA, compProd_zero_right,
    Measure.map_zero]

instance : SFinite (P.doleansMeasureOfMono A) := by
  rw [doleansMeasureOfMono_def]
  infer_instance

section Apply

variable [SFinite P] (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω))

include hA

/-- The integral of a nonnegative function for the Doléans measure is the iterated integral
`E[∫ f(t, ω) dA_t(ω)]`. -/
theorem lintegral_doleansMeasureOfMono {f : ι × Ω → ℝ≥0∞}
    (hf : AEMeasurable f (P.doleansMeasureOfMono A)) :
    ∫⁻ p, f p ∂P.doleansMeasureOfMono A
      = ∫⁻ ω, ∫⁻ t, f (t, ω) ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  rw [doleansMeasureOfMono, lintegral_swapCompProd _ _ hf]
  simp only [stieltjesKernelOfMono_apply hA]

/-- If `f` is almost everywhere measurable for the Doléans measure, then so is its integral
`ω ↦ ∫ f(t, ω) dA_t(ω)` over the paths for `P`. -/
theorem _root_.AEMeasurable.lintegral_stieltjesMeasureOfMono {f : ι × Ω → ℝ≥0∞}
    (hf : AEMeasurable f (P.doleansMeasureOfMono A)) :
    AEMeasurable (fun ω ↦ ∫⁻ t, f (t, ω) ∂stieltjesMeasureOfMono (A · ω)) P := by
  obtain ⟨g, hg, hfg⟩ := hf
  rw [doleansMeasureOfMono_def] at hfg
  simp only [← stieltjesKernelOfMono_apply hA]
  refine ⟨fun ω ↦ ∫⁻ t, g (t, ω) ∂stieltjesKernelOfMono A ω,
    (hg.comp measurable_swap).lintegral_kernel_prod_right', ?_⟩
  filter_upwards [ae_ae_of_ae_compProd (ae_of_ae_map measurable_swap.aemeasurable hfg)] with ω hω
  exact lintegral_congr_ae hω

/-- The Doléans measure of a measurable set is the expectation of the Stieltjes measures of its
sections. -/
theorem doleansMeasureOfMono_apply {C : Set (ι × Ω)} (hC : MeasurableSet C) :
    P.doleansMeasureOfMono A C
      = ∫⁻ ω, stieltjesMeasureOfMono (A · ω) ((fun t ↦ (t, ω)) ⁻¹' C) ∂P := by
  rw [doleansMeasureOfMono_def, map_apply measurable_swap hC, compProd_apply (measurable_swap hC)]
  simp only [stieltjesKernelOfMono_apply hA, ← preimage_comp, Function.comp_def, Prod.swap_prod_mk]

/-- The Doléans measure of a measurable rectangle. -/
theorem doleansMeasureOfMono_prod {s : Set ι} {F : Set Ω} (hs : MeasurableSet s)
    (hF : MeasurableSet F) :
    P.doleansMeasureOfMono A (s ×ˢ F) = ∫⁻ ω in F, stieltjesMeasureOfMono (A · ω) s ∂P := by
  rw [doleansMeasureOfMono, swapCompProd_prod _ _ hs hF]
  simp only [stieltjesKernelOfMono_apply hA]

/-- The integral of an integrable function for the Doléans measure is the iterated integral
`E[∫ f(t, ω) dA_t(ω)]`. -/
theorem integral_doleansMeasureOfMono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι × Ω → E} (hf : Integrable f (P.doleansMeasureOfMono A)) :
    ∫ p, f p ∂P.doleansMeasureOfMono A
      = ∫ ω, ∫ t, f (t, ω) ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  rw [doleansMeasureOfMono_def] at hf ⊢
  rw [integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable,
    integral_compProd (f := fun p ↦ f p.swap) (hf.comp_measurable measurable_swap)]
  simp only [stieltjesKernelOfMono_apply hA, Prod.swap_prod_mk]

end Apply

/-! ### Monotonicity and homogeneity -/

/-- The Doléans measure is monotone in the measure on `Ω` and in the Stieltjes measures of the
paths. Only the larger measure on `Ω` has to be s-finite, and only the larger family of Stieltjes
measures has to be measurable. -/
theorem doleansMeasureOfMono_mono {Q : Measure Ω} [SFinite Q]
    (hB : Measurable fun ω ↦ stieltjesMeasureOfMono (B · ω)) (hPQ : P ≤ Q)
    (hAB : ∀ᵐ ω ∂P, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (B · ω)) :
    P.doleansMeasureOfMono A ≤ Q.doleansMeasureOfMono B := by
  by_cases hP : SFinite P
  swap
  · simp [hP, Measure.zero_le]
  by_cases hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)
  swap
  · simp [hA, Measure.zero_le]
  refine Measure.le_iff.2 fun C hC ↦ ?_
  rw [doleansMeasureOfMono_apply hA hC, doleansMeasureOfMono_apply hB hC]
  exact (lintegral_mono_ae (hAB.mono fun ω hω ↦ hω _)).trans (lintegral_mono' hPQ le_rfl)

/-- The Doléans measure for `c P` is `c` times that for `P`, for `c < ∞`. -/
theorem doleansMeasureOfMono_smul_left {c : ℝ≥0∞} (hc : c ≠ ∞) (P : Measure Ω) (A : ι → Ω → ℝ) :
    (c • P).doleansMeasureOfMono A = c • P.doleansMeasureOfMono A := by
  by_cases hP : SFinite P
  · rw [doleansMeasureOfMono_def, doleansMeasureOfMono_def, compProd_smul_left,
      Measure.map_smul _ measurable_swap.aemeasurable]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [doleansMeasureOfMono_def]
  have hcP : ¬ SFinite (c • P) := fun h ↦ hP <| by
    rw [← one_smul ℝ≥0∞ P, ← ENNReal.inv_mul_cancel hc0 hc, mul_smul]
    infer_instance
  simp [hP, hcP]

/-- The Doléans measure of `c A` is `c` times that of `A`, for `c ≥ 0`. -/
theorem doleansMeasureOfMono_const_mul {c : ℝ} (hc : 0 ≤ c) (P : Measure Ω) (A : ι → Ω → ℝ) :
    P.doleansMeasureOfMono (fun t ω ↦ c * A t ω) = ENNReal.ofReal c • P.doleansMeasureOfMono A := by
  by_cases hP : SFinite P
  swap
  · simp [hP]
  have h_smul {c : ℝ} (hc : 0 ≤ c) {B : ι → Ω → ℝ}
      (hB : Measurable fun ω ↦ stieltjesMeasureOfMono (B · ω)) :
      Measurable fun ω ↦ stieltjesMeasureOfMono fun t ↦ c * B t ω := by
    simp only [stieltjesMeasureOfMono_const_mul hc]
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hs).comp hB).const_mul _
  by_cases hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)
  · ext C hC
    rw [doleansMeasureOfMono_apply (h_smul hc hA) hC, smul_apply, doleansMeasureOfMono_apply hA hC,
      smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [stieltjesMeasureOfMono_const_mul hc, smul_apply, smul_eq_mul]
  rcases hc.eq_or_lt with rfl | hc_pos
  · ext C hC
    rw [doleansMeasureOfMono_apply (by simp) hC]
    simp
  · have hcA : ¬ Measurable fun ω ↦ stieltjesMeasureOfMono fun t ↦ c * A t ω := fun h ↦ hA <| by
      simpa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne'] using h_smul (inv_nonneg.2 hc) h
    simp [hA, hcA]

/-! ### Null sets -/

/-- The Doléans measure gives no mass to `{⊥} × F`. -/
@[simp]
theorem doleansMeasureOfMono_singleton_bot_prod [OrderBot ι] (P : Measure Ω) (A : ι → Ω → ℝ)
    (F : Set Ω) : P.doleansMeasureOfMono A ({⊥} ×ˢ F) = 0 := by
  by_cases hP : SFinite P
  · refine measure_mono_null (prod_mono_right (subset_univ F)) ?_
    rw [doleansMeasureOfMono, swapCompProd_prod _ _ (measurableSet_singleton ⊥) .univ]
    simp
  · simp [hP]

/-- The Doléans measure gives no mass to `ι × N` when `N` is a null set. -/
theorem doleansMeasureOfMono_univ_prod_eq_zero (A : ι → Ω → ℝ) {N : Set Ω} (hN : P N = 0) :
    P.doleansMeasureOfMono A (univ ×ˢ N) = 0 := by
  rw [doleansMeasureOfMono_def, univ_prod]
  refine preimage_null_of_map_null measurable_snd.aemeasurable ?_
  rw [map_map measurable_snd measurable_swap]
  exact (P.quasiMeasurePreserving_fst_compProd (stieltjesKernelOfMono A)).absolutelyContinuous hN

/-! ### Masses of rectangles and total mass -/

section Mass

variable [CompactIccSpace ι] [SFinite P] (hA : ∀ t, Measurable (A t))
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))

include hA hA_mono hA_rc

/-- The Doléans measure of `(a, b] × F` is `E[1_F (A b - A a)]` if `a ≤ b`. If `b < a`, the
rectangle is empty and the expectation is nonpositive, so `ENNReal.ofReal` sends it to `0`. -/
theorem doleansMeasureOfMono_Ioc_prod {a b : ι} {F : Set Ω} (hF : MeasurableSet F)
    (hint : IntegrableOn (fun ω ↦ A b ω - A a ω) F P) :
    P.doleansMeasureOfMono A (Ioc a b ×ˢ F) = ENNReal.ofReal (∫ ω in F, (A b ω - A a ω) ∂P) := by
  rcases le_total a b with hab | hab
  · rw [doleansMeasureOfMono_prod (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
        measurableSet_Ioc hF,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA_mono ω hab))]
    simp only [(hA_mono _).stieltjesMeasureOfMono_Ioc (hA_rc _)]
  · rw [Ioc_eq_empty_of_le hab, empty_prod, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    exact integral_nonpos fun ω ↦ sub_nonpos.2 (hA_mono ω hab)

/-- The Doléans measure of `[⊥, b] × F` is `E[1_F (A b - A ⊥)]`. -/
theorem doleansMeasureOfMono_Iic_prod [OrderBot ι] {b : ι} {F : Set Ω} (hF : MeasurableSet F)
    (hint : IntegrableOn (fun ω ↦ A b ω - A ⊥ ω) F P) :
    P.doleansMeasureOfMono A (Iic b ×ˢ F) = ENNReal.ofReal (∫ ω in F, (A b ω - A ⊥ ω) ∂P) := by
  rw [← doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc hF hint, ← Icc_bot,
    ← insert_left_Ioc bot_le, insert_eq, union_prod]
  exact measure_congr (union_ae_eq_right_of_ae_eq_empty
    (ae_eq_empty.2 (doleansMeasureOfMono_singleton_bot_prod P A F)))

/-- With a last time `⊤`, the Doléans measure of `(a, ⊤] × F` is `E[1_F (A ⊤ - A a)]`. -/
theorem doleansMeasureOfMono_Ioi_prod [OrderTop ι] {a : ι} {F : Set Ω} (hF : MeasurableSet F)
    (hint : IntegrableOn (fun ω ↦ A ⊤ ω - A a ω) F P) :
    P.doleansMeasureOfMono A (Ioi a ×ˢ F) = ENNReal.ofReal (∫ ω in F, (A ⊤ ω - A a ω) ∂P) := by
  rw [← Ioc_top, doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc hF hint]

/-- With a last time `⊤`, the total mass of the Doléans measure is `E[A ⊤ - A ⊥]`. -/
theorem doleansMeasureOfMono_univ [BoundedOrder ι]
    (hint : Integrable (fun ω ↦ A ⊤ ω - A ⊥ ω) P) :
    P.doleansMeasureOfMono A univ = ENNReal.ofReal (∫ ω, (A ⊤ ω - A ⊥ ω) ∂P) := by
  rw [← univ_prod_univ, ← Iic_top,
    doleansMeasureOfMono_Iic_prod hA hA_mono hA_rc .univ hint.integrableOn, setIntegral_univ]

/-- The total mass of the Doléans measure is the supremum over `t` of the expectations of the
increments `A t - A ⊥`, which may be infinite. -/
theorem doleansMeasureOfMono_univ_eq_iSup [OrderBot ι] :
    P.doleansMeasureOfMono A univ = ⨆ t, ∫⁻ ω, ENNReal.ofReal (A t ω - A ⊥ ω) ∂P := by
  have h_mono : Monotone fun t : ι ↦ Iic t ×ˢ (univ : Set Ω) :=
    monotone_Iic.set_prod monotone_const
  rw [← univ_prod_univ, ← iUnion_Iic, iUnion_prod_const, h_mono.measure_iUnion]
  refine iSup_congr fun t ↦ ?_
  rw [doleansMeasureOfMono_prod (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
    measurableSet_Iic .univ, setLIntegral_univ]
  simp only [(hA_mono _).stieltjesMeasureOfMono_Iic (hA_rc _)]

/-- If the expectations of the increments `A t - A ⊥` are at most `C`, then so is the total mass of
the Doléans measure. -/
theorem doleansMeasureOfMono_univ_le [OrderBot ι]
    (hint : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P) {C : ℝ}
    (hC : ∀ t, ∫ ω, (A t ω - A ⊥ ω) ∂P ≤ C) :
    P.doleansMeasureOfMono A univ ≤ ENNReal.ofReal C := by
  rw [doleansMeasureOfMono_univ_eq_iSup hA hA_mono hA_rc]
  refine iSup_le fun t ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hint t)
    (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA_mono ω bot_le))]
  exact ENNReal.ofReal_le_ofReal (hC t)

/-- If the expectations of the increments `A t - A ⊥` are bounded, then the Doléans measure is
finite. -/
theorem isFiniteMeasure_doleansMeasureOfMono_of_integral_le [OrderBot ι]
    (hint : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P) {C : ℝ}
    (hC : ∀ t, ∫ ω, (A t ω - A ⊥ ω) ∂P ≤ C) :
    IsFiniteMeasure (P.doleansMeasureOfMono A) :=
  ⟨(doleansMeasureOfMono_univ_le hA hA_mono hA_rc hint hC).trans_lt ENNReal.ofReal_lt_top⟩

/-- With a last time `⊤`, the Doléans measure is finite if `A ⊤ - A ⊥` is integrable. -/
theorem isFiniteMeasure_doleansMeasureOfMono [BoundedOrder ι]
    (hint : Integrable (fun ω ↦ A ⊤ ω - A ⊥ ω) P) :
    IsFiniteMeasure (P.doleansMeasureOfMono A) :=
  ⟨(doleansMeasureOfMono_univ hA hA_mono hA_rc hint).trans_lt ENNReal.ofReal_lt_top⟩

end Mass

end Measure

/-! ### Processes which differ by a martingale -/

namespace Martingale

variable [OrderBot ι] [CompactIccSpace ι] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]

/-- If `A` and `B` have nondecreasing right-continuous paths, `A` has integrable increments and
`A - B` is a martingale, then the Doléans measures of `A` and `B` agree on the predictable
σ-algebra. -/
theorem trim_doleansMeasureOfMono_eq (hAB : Martingale (A - B) 𝓕 P)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hB (t : ι) : Measurable (B t) :=
    (hAB.stronglyMeasurable_of_sub (fun t ↦ (hA t).stronglyMeasurable) t).measurable
  have hA_int' (s t : ι) : Integrable (fun ω ↦ A t ω - A s ω) P := by
    refine ((hA_int t).sub (hA_int s)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  have hB_int (s t : ι) : Integrable (fun ω ↦ B t ω - B s ω) P := by
    refine ((hA_int' s t).sub ((hAB.integrable t).sub (hAB.integrable s))).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  -- both measures of `(s, t] × F` are computed by integrals, which agree by the martingale property
  have h_Ioc {s t : ι} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
      P.doleansMeasureOfMono A (Ioc s t ×ˢ F) = P.doleansMeasureOfMono B (Ioc s t ×ˢ F) := by
    rw [Measure.doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc (𝓕.le s F hF)
        (hA_int' s t).integrableOn,
      Measure.doleansMeasureOfMono_Ioc_prod hB hB_mono hB_rc (𝓕.le s F hF)
        (hB_int s t).integrableOn]
    congr 1
    rw [← sub_eq_zero, ← integral_sub (hA_int' s t).integrableOn (hB_int s t).integrableOn,
      ← sub_eq_zero.2 (hAB.setIntegral_eq hst hF).symm,
      ← integral_sub (hAB.integrable t).integrableOn (hAB.integrable s).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  -- so the measures agree on the elementary predictable sets, countably many of which cover `ι × Ω`
  obtain ⟨C, hC, hC_univ⟩ := 𝓕.isCountablySpanning_elementarySets
  have h_meas {u : Set (ι × Ω)} (hu : u ∈ 𝓕.elementarySets) : MeasurableSet[𝓕.predictable] u :=
    𝓕.measurableSet_predictable_of_mem_elementarySets hu
  refine @Measure.ext_of_generateFrom_of_iUnion _ 𝓕.predictable _ _ 𝓕.elementarySets C
    𝓕.predictable_eq_generateFrom_elementarySets 𝓕.isPiSystem_elementarySets hC_univ hC
    (fun n ↦ ?_) fun u hu ↦ ?_
  · rw [trim_measurableSet_eq _ (h_meas (hC n))]
    rcases (𝓕.mem_elementarySets_iff).1 (hC n) with ⟨F, -, h⟩ | ⟨s, t, F, hF, h⟩
    · simp [h]
    · rw [h, Measure.doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc (𝓕.le s F hF)
        (hA_int' s t).integrableOn]
      exact ENNReal.ofReal_ne_top
  · rw [trim_measurableSet_eq _ (h_meas hu), trim_measurableSet_eq _ (h_meas hu)]
    rcases (𝓕.mem_elementarySets_iff).1 hu with ⟨F, -, rfl⟩ | ⟨s, t, F, hF, rfl⟩
    · simp
    · rcases le_total s t with hst | hst
      · exact h_Ioc hst hF
      · simp [Ioc_eq_empty_of_le hst]

/-- If `A` and `B` have nondecreasing right-continuous paths, `A` has integrable increments and
`A - B` is a martingale, then the Doléans measures of `A` and `B` agree on every predictable set. -/
theorem doleansMeasureOfMono_eq (hAB : Martingale (A - B) 𝓕 P)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) {S : Set (ι × Ω)}
    (hS : MeasurableSet[𝓕.predictable] S) :
    P.doleansMeasureOfMono A S = P.doleansMeasureOfMono B S := by
  rw [← trim_measurableSet_eq 𝓕.predictable_le_prod hS,
    hAB.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hA_int hB_mono hB_rc,
    trim_measurableSet_eq _ hS]

/-- If `A` and `B` have nondecreasing right-continuous paths, `A` has integrable increments and
`A - B` is a martingale, then `E[∫ H dA] = E[∫ H dB]` for every nonnegative predictable `H`. Both
sides may be infinite. -/
theorem lintegral_lintegral_stieltjesMeasureOfMono_eq (hAB : Martingale (A - B) 𝓕 P)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) {H : ι → Ω → ℝ≥0∞}
    (hH : Measurable[𝓕.predictable] (Function.uncurry H)) :
    ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hB (t : ι) : Measurable (B t) :=
    (hAB.stronglyMeasurable_of_sub (fun t ↦ (hA t).stronglyMeasurable) t).measurable
  have hH' : Measurable (Function.uncurry H) := hH.mono 𝓕.predictable_le_prod le_rfl
  have hA' := Measure.lintegral_doleansMeasureOfMono (P := P)
    (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc) hH'.aemeasurable
  have hB' := Measure.lintegral_doleansMeasureOfMono (P := P)
    (measurable_stieltjesMeasureOfMono hB hB_mono hB_rc) hH'.aemeasurable
  rw [← lintegral_trim 𝓕.predictable_le_prod hH] at hA' hB'
  rw [hAB.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hA_int hB_mono hB_rc] at hA'
  simpa only [Function.uncurry_apply_pair] using hA'.symm.trans hB'

/-- If `A` and `B` have nondecreasing right-continuous paths, `A` has integrable increments and
`A - B` is a martingale, then `E[∫ H dA] = E[∫ H dB]` for every predictable `H` which is integrable
for the Doléans measure of `A`. If that measure is finite, for instance if the index has a last
time, this includes every bounded predictable `H` (`Integrable.of_bound`). -/
theorem integral_integral_stieltjesMeasureOfMono_eq (hAB : Martingale (A - B) 𝓕 P)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ι → Ω → E} (hH : IsStronglyPredictable 𝓕 H)
    (hH_int : Integrable (Function.uncurry H) (P.doleansMeasureOfMono A)) :
    ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hB (t : ι) : Measurable (B t) :=
    (hAB.stronglyMeasurable_of_sub (fun t ↦ (hA t).stronglyMeasurable) t).measurable
  have hH' := hH.stronglyMeasurable_uncurry
  have h_trim := hAB.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hA_int hB_mono hB_rc
  have hH_int' : Integrable (Function.uncurry H) (P.doleansMeasureOfMono B) :=
    integrable_of_integrable_trim 𝓕.predictable_le_prod
      (h_trim ▸ hH_int.trim 𝓕.predictable_le_prod hH')
  have hA' := Measure.integral_doleansMeasureOfMono
    (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc) hH_int
  have hB' := Measure.integral_doleansMeasureOfMono
    (measurable_stieltjesMeasureOfMono hB hB_mono hB_rc) hH_int'
  rw [integral_trim 𝓕.predictable_le_prod hH'] at hA' hB'
  rw [h_trim] at hA'
  simpa only [Function.uncurry_apply_pair] using hA'.symm.trans hB'

end Martingale

end MeasureTheory
