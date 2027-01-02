/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Kernel.Composition.Swap
public import TauCeti.Probability.Kernel.Stieltjes
public import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation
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
  `integral_doleansMeasureOfMono`, `setIntegral_doleansMeasureOfMono`: the Doléans measure of a
  set, and the integral of a function for the Doléans measure, are iterated integrals.
  `setLIntegral_doleansMeasureOfMono` is the version for the integral over a measurable rectangle.
* `AEMeasurable.lintegral_stieltjesMeasureOfMono`: the inner integrals of these iterated integrals
  are almost everywhere measurable functions of `ω`.
* `MeasureTheory.Measure.doleansMeasureOfMono_mono`,
  `MeasureTheory.Measure.doleansMeasureOfMono_smul_left`,
  `MeasureTheory.Measure.doleansMeasureOfMono_const_mul`: the Doléans measure is monotone in `P` and
  in `dA`, if the larger measure on `Ω` is s-finite and the larger family of Stieltjes measures is
  measurable. It is multiplied by `c` when `P` is, or when `A` is, for `c ≥ 0`.
* `MeasureTheory.Measure.doleansMeasureOfMono_Ioc_prod`: if `a ≤ b` and `A b - A a` is integrable
  on `F`, the mass of `(a, b] × F` is `E[1_F (A b - A a)]`, with variants for `[⊥, b] × F` and
  `(a, ⊤] × F`. The increment is integrable if and only if `(a, b] × Ω` has finite mass
  (`integrable_sub_iff_doleansMeasureOfMono_ne_top`).
* `MeasureTheory.Measure.doleansMeasureOfMono_sub_const`: the Doléans measure does not change when
  a process constant in time, for instance the initial value, is subtracted.
* `MeasureTheory.Measure.doleansMeasureOfMono_univ_eq_iSup`,
  `isFiniteMeasure_doleansMeasureOfMono_of_integral_le`: the total mass is the supremum of the
  expectations of `A t - A ⊥`, so the measure is finite if these are bounded.
* `MeasureTheory.Measure.doleansMeasureOfMono_univ_eq_lintegral_eVariationOn`: if the closed
  intervals of `ι` are compact, the total mass is the expected total variation of the paths, finite
  or not.
* `MeasureTheory.Measure.trim_doleansMeasureOfMono_le_iff_setIntegral_le`: if `A` and `B` have
  nondecreasing right-continuous paths and integrable increments, the Doléans measure of `A` is at
  most the one of `B` on predictable sets if and only if `E[1_F (A t - A s)] ≤ E[1_F (B t - B s)]`
  for all `s ≤ t` and `F` known at time `s`. For a σ-finite filtration, this is the case if `B - A`
  is a submartingale (`MeasureTheory.Submartingale.trim_doleansMeasureOfMono_le`).
  If `B - A` is almost surely nondecreasing, the measures are ordered on all measurable sets
  (`doleansMeasureOfMono_le_of_ae_monotone_sub`), without integrability of the increments.
* `MeasureTheory.Measure.trim_doleansMeasureOfMono_le_of_forall_Ioc_prod`: if the Doléans measure
  of `B` gives finite mass to the sets `(⊥, t] × Ω`, then the Doléans measure of `A` is at most the
  one of `B` on the predictable σ-algebra as soon as this holds for the masses of the rectangles
  `(s, t] × F` with `F` known at time `s`. Nothing is assumed about the paths of `A` and `B`.
* `MeasureTheory.Measure.lintegral_lintegral_stieltjesMeasureOfMono_le_of_trim_le`,
  `integral_integral_stieltjesMeasureOfMono_le_of_trim_le`: if the Doléans measures of `A` and `B`
  are ordered on predictable sets, then `E[∫ H dA] ≤ E[∫ H dB]` for every predictable `H` with
  values in `[0, ∞]`, where both sides may be infinite. For predictable `H` with values in an
  ordered normed space, this holds if `H` is almost everywhere nonnegative and integrable for the
  Doléans measure of `B`.
* `MeasureTheory.Martingale.trim_doleansMeasureOfMono_eq`, `Martingale.doleansMeasureOfMono_eq`: if
  `A` and `B` have nondecreasing right-continuous paths, the increments `A t - A ⊥` are integrable
  and `A - B` is a martingale for a σ-finite filtration, then the Doléans measures of `A` and `B`
  agree on predictable sets. Here `ι` has a bottom element and compact closed intervals.
  Hence `E[∫ H dA] = E[∫ H dB]` for predictable `H`, nonnegative
  (`Martingale.lintegral_lintegral_stieltjesMeasureOfMono_eq`) or integrable
  (`Martingale.integral_integral_stieltjesMeasureOfMono_eq`). For predictable `H`
  which is almost everywhere bounded on `(a, b] × Ω`, the integrals over `(a, b]` also have the same
  expectation (`Martingale.integral_setIntegral_Ioc_stieltjesMeasureOfMono_eq`).
* `MeasureTheory.StronglyAdapted.martingale_sub_iff_integrable_and_trim_doleansMeasureOfMono_eq`:
  conversely, if `A` and `B` are moreover adapted and `A ⊥ - B ⊥` is integrable, then `A - B` is a
  martingale as soon as the Doléans measures agree on predictable sets.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoleansMeasureOfMono.lean` by Rémy Degenne, declaration
`doleansMeasureOfMono` and the lemmas about it. There the agreement on the whole predictable
σ-algebra is proved for an index with a last time. Here no last time is required, because countably
many elementary predictable sets of finite mass cover `ι × Ω`. The other hypotheses on the index, on
the filtration and on the increments of `A` are those listed above.

`doleansMeasureOfMono_sub_const` and `martingale_sub_of_trim_doleansMeasureOfMono_eq` are adapted
from the file `BrownianMotion/Compensator/Doleans.lean` by Rémy Degenne in the same project, at the
same commit: declarations `doleansMeasureOfMono_sub_bot` and
`isLocalMartingale_sub_of_doleansMeasureOfMono_eq`. Here the integrability of the increments of `B`
is not assumed.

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

/-- The integral of a nonnegative function over a measurable rectangle `s × F` for the Doléans
measure is the iterated integral `E[1_F ∫_s f(t, ω) dA_t(ω)]`. -/
theorem setLIntegral_doleansMeasureOfMono {s : Set ι} {F : Set Ω} (hs : MeasurableSet s)
    (hF : MeasurableSet F) {f : ι × Ω → ℝ≥0∞}
    (hf : AEMeasurable f ((P.doleansMeasureOfMono A).restrict (s ×ˢ F))) :
    ∫⁻ p in s ×ˢ F, f p ∂P.doleansMeasureOfMono A
      = ∫⁻ ω in F, ∫⁻ t in s, f (t, ω) ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  rw [← lintegral_indicator (hs.prod hF), lintegral_doleansMeasureOfMono hA
    ((aemeasurable_indicator_iff (hs.prod hF)).2 hf), ← lintegral_indicator hF]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ F
  · rw [indicator_of_mem hω, ← lintegral_indicator hs]
    exact lintegral_congr fun t ↦ by by_cases ht : t ∈ s <;> simp [hω, ht]
  · simp [hω]

/-- If `f` is almost everywhere measurable for the Doléans measure, then so is its integral
`ω ↦ ∫ f(t, ω) dA_t(ω)` over the paths for `P`. -/
theorem _root_.AEMeasurable.lintegral_stieltjesMeasureOfMono {f : ι × Ω → ℝ≥0∞}
    (hf : AEMeasurable f (P.doleansMeasureOfMono A)) :
    AEMeasurable (fun ω ↦ ∫⁻ t, f (t, ω) ∂stieltjesMeasureOfMono (A · ω)) P := by
  rw [doleansMeasureOfMono] at hf
  simpa only [stieltjesKernelOfMono_apply hA] using hf.lintegral_swapCompProd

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

/-- If `f` is integrable for the Doléans measure, then its pathwise integrals `∫ f(t, ω) dA_t(ω)`
are integrable. -/
theorem _root_.MeasureTheory.Integrable.integral_doleansMeasureOfMono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι × Ω → E}
    (hf : Integrable f (P.doleansMeasureOfMono A)) :
    Integrable (fun ω ↦ ∫ t, f (t, ω) ∂stieltjesMeasureOfMono (A · ω)) P := by
  rw [doleansMeasureOfMono] at hf
  simpa only [stieltjesKernelOfMono_apply hA] using hf.integral_swapCompProd

/-- The integral of an integrable function for the Doléans measure is the iterated integral
`E[∫ f(t, ω) dA_t(ω)]`. -/
theorem integral_doleansMeasureOfMono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι × Ω → E} (hf : Integrable f (P.doleansMeasureOfMono A)) :
    ∫ p, f p ∂P.doleansMeasureOfMono A
      = ∫ ω, ∫ t, f (t, ω) ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  rw [doleansMeasureOfMono] at hf ⊢
  simp only [integral_swapCompProd hf, stieltjesKernelOfMono_apply hA]

/-- If `f` is integrable on a measurable set `C` for the Doléans measure, then its pathwise
integrals over the sections of `C` are integrable. -/
theorem _root_.MeasureTheory.IntegrableOn.integrable_setIntegral_doleansMeasureOfMono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι × Ω → E} {C : Set (ι × Ω)}
    (hf : IntegrableOn f C (P.doleansMeasureOfMono A)) (hC : MeasurableSet C) :
    Integrable (fun ω ↦
      ∫ t in (fun t ↦ (t, ω)) ⁻¹' C, f (t, ω) ∂stieltjesMeasureOfMono (A · ω)) P := by
  exact (((integrable_indicator_iff hC).2 hf).integral_doleansMeasureOfMono hA).congr
    (ae_of_all _ fun ω ↦ integral_indicator_prodMk_right (measurable_prodMk_right hC))

/-- If `f` is integrable on a measurable set `C` for the Doléans measure, then its integral over `C`
is the iterated integral `E[∫_{C_ω} f(t, ω) dA_t(ω)]` over the sections of `C`. -/
theorem setIntegral_doleansMeasureOfMono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι × Ω → E} {C : Set (ι × Ω)} (hC : MeasurableSet C)
    (hf : IntegrableOn f C (P.doleansMeasureOfMono A)) :
    ∫ p in C, f p ∂P.doleansMeasureOfMono A
      = ∫ ω, ∫ t in (fun t ↦ (t, ω)) ⁻¹' C, f (t, ω) ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  rw [← integral_indicator hC,
    integral_doleansMeasureOfMono hA ((integrable_indicator_iff hC).2 hf)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    integral_indicator_prodMk_right (measurable_prodMk_right hC))

end Apply

/-! ### Monotonicity and homogeneity -/

/-- The Doléans measure is monotone in the measure on `Ω` and in the Stieltjes measures of the
paths. Only the larger measure on `Ω` has to be s-finite, and only the larger family of Stieltjes
measures has to be measurable. -/
theorem doleansMeasureOfMono_mono {Q : Measure Ω} [SFinite Q]
    (hB : Measurable fun ω ↦ stieltjesMeasureOfMono (B · ω)) (hPQ : P ≤ Q)
    (hAB : ∀ᵐ ω ∂P, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (B · ω)) :
    P.doleansMeasureOfMono A ≤ Q.doleansMeasureOfMono B := by
  refine swapCompProd_mono hPQ (hAB.mono fun ω hω ↦ ?_)
  by_cases hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω)
  · rwa [stieltjesKernelOfMono_apply hA, stieltjesKernelOfMono_apply hB]
  · simp [stieltjesKernelOfMono_of_not_measurable hA, Measure.zero_le]

/-- The Doléans measure for `c P` is `c` times that for `P`. -/
theorem doleansMeasureOfMono_smul_left (c : ℝ≥0∞) (P : Measure Ω) (A : ι → Ω → ℝ) :
    (c • P).doleansMeasureOfMono A = c • P.doleansMeasureOfMono A :=
  swapCompProd_smul_left c P _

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

/-! ### Ordered Doléans measures on a σ-algebra -/

section TrimLe

variable {m : MeasurableSpace (ι × Ω)} [SFinite P]

/-- If the Doléans measure of `A` is at most the one of `B` on a σ-algebra `m`, then
`E[∫ H dA] ≤ E[∫ H dB]` for every nonnegative `m`-measurable `H`. Both sides may be infinite. -/
theorem lintegral_lintegral_stieltjesMeasureOfMono_le_of_trim_le
    (hm : m ≤ Prod.instMeasurableSpace)
    (h : (P.doleansMeasureOfMono A).trim hm ≤ (P.doleansMeasureOfMono B).trim hm)
    (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω))
    (hB : Measurable fun ω ↦ stieltjesMeasureOfMono (B · ω)) {H : ι → Ω → ℝ≥0∞}
    (hH : Measurable[m] (Function.uncurry H)) :
    ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      ≤ ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P := by
  have hH' : Measurable[Prod.instMeasurableSpace] (Function.uncurry H) := hH.mono hm le_rfl
  have hA' := lintegral_doleansMeasureOfMono (P := P) hA hH'.aemeasurable
  have hB' := lintegral_doleansMeasureOfMono (P := P) hB hH'.aemeasurable
  rw [← lintegral_trim hm hH] at hA' hB'
  exact hA'.symm.trans_le ((lintegral_mono' h le_rfl).trans_eq hB')

/-- If the Doléans measure of `A` is at most the one of `B` on a σ-algebra `m`, then
`E[∫ H dA] ≤ E[∫ H dB]` for every `m`-strongly measurable `H` with values in an ordered normed space
which is almost everywhere nonnegative and integrable for the Doléans measure of `B`. -/
theorem integral_integral_stieltjesMeasureOfMono_le_of_trim_le
    (hm : m ≤ Prod.instMeasurableSpace)
    (h : (P.doleansMeasureOfMono A).trim hm ≤ (P.doleansMeasureOfMono B).trim hm)
    (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω))
    (hB : Measurable fun ω ↦ stieltjesMeasureOfMono (B · ω))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [OrderClosedTopology E] {H : ι → Ω → E}
    (hH : StronglyMeasurable[m] (Function.uncurry H))
    (hH_nonneg : 0 ≤ᵐ[(P.doleansMeasureOfMono B).trim hm] Function.uncurry H)
    (hH_int : Integrable (Function.uncurry H) (P.doleansMeasureOfMono B)) :
    ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      ≤ ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P := by
  have hA' := integral_doleansMeasureOfMono hA (hH_int.of_trim_le_trim hH hm h)
  have hB' := integral_doleansMeasureOfMono hB hH_int
  rw [integral_trim hm hH] at hA' hB'
  exact hA'.symm.trans_le ((integral_mono_measure h hH_nonneg (hH_int.trim hm hH)).trans_eq hB')

end TrimLe

/-! ### Doléans measures which agree on a σ-algebra -/

section TrimEq

variable {m : MeasurableSpace (ι × Ω)} [SFinite P]

/-- If the Doléans measures of `A` and `B` agree on a σ-algebra `m`, then `E[∫ H dA] = E[∫ H dB]`
for every nonnegative `m`-measurable `H`. Both sides may be infinite. -/
theorem lintegral_lintegral_stieltjesMeasureOfMono_eq_of_trim_eq
    (hm : m ≤ Prod.instMeasurableSpace)
    (h : (P.doleansMeasureOfMono A).trim hm = (P.doleansMeasureOfMono B).trim hm)
    (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω))
    (hB : Measurable fun ω ↦ stieltjesMeasureOfMono (B · ω)) {H : ι → Ω → ℝ≥0∞}
    (hH : Measurable[m] (Function.uncurry H)) :
    ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫⁻ ω, ∫⁻ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P :=
  le_antisymm (lintegral_lintegral_stieltjesMeasureOfMono_le_of_trim_le hm h.le hA hB hH)
    (lintegral_lintegral_stieltjesMeasureOfMono_le_of_trim_le hm h.ge hB hA hH)

/-- If the Doléans measures of `A` and `B` agree on a σ-algebra `m`, then `E[∫ H dA] = E[∫ H dB]`
for every `m`-strongly measurable `H` which is integrable for the Doléans measure of `A`. -/
theorem integral_integral_stieltjesMeasureOfMono_eq_of_trim_eq
    (hm : m ≤ Prod.instMeasurableSpace)
    (h : (P.doleansMeasureOfMono A).trim hm = (P.doleansMeasureOfMono B).trim hm)
    (hA : Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω))
    (hB : Measurable fun ω ↦ stieltjesMeasureOfMono (B · ω))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ι → Ω → E} (hH : StronglyMeasurable[m] (Function.uncurry H))
    (hH_int : Integrable (Function.uncurry H) (P.doleansMeasureOfMono A)) :
    ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫ ω, ∫ t, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P := by
  have hH_int' : Integrable (Function.uncurry H) (P.doleansMeasureOfMono B) :=
    hH_int.of_trim_le_trim hH hm h.ge
  have hA' := integral_doleansMeasureOfMono hA hH_int
  have hB' := integral_doleansMeasureOfMono hB hH_int'
  rw [integral_trim hm hH] at hA' hB'
  rw [h] at hA'
  simpa only [Function.uncurry_apply_pair] using hA'.symm.trans hB'

end TrimEq

/-! ### Constant shifts -/

/-- Subtracting from `A` a process constant in time, for instance the initial value `A ⊥`, does not
change the Doléans measure. The random variable `c` need not be measurable. -/
@[simp]
theorem doleansMeasureOfMono_sub_const (P : Measure Ω) (A : ι → Ω → ℝ) (c : Ω → ℝ) :
    P.doleansMeasureOfMono (fun t ω ↦ A t ω - c ω) = P.doleansMeasureOfMono A := by
  rw [doleansMeasureOfMono_def, doleansMeasureOfMono_def, stieltjesKernelOfMono_sub_const]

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

/-- To compare the Doléans measures of `A` and `B` on the predictable σ-algebra, it is enough to
compare them on the rectangles `(s, t] × F` with `F ∈ 𝓕 s`, if the Doléans measure of `B` gives
finite mass to the sets `(⊥, t] × Ω`. -/
theorem trim_doleansMeasureOfMono_le_of_forall_Ioc_prod [OrderBot ι] {𝓕 : Filtration ι mΩ}
    (hB : ∀ t, P.doleansMeasureOfMono B (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (h : ∀ ⦃s t : ι⦄, s ≤ t → ∀ ⦃F : Set Ω⦄, MeasurableSet[𝓕 s] F →
      P.doleansMeasureOfMono A (Ioc s t ×ˢ F) ≤ P.doleansMeasureOfMono B (Ioc s t ×ˢ F)) :
    (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod := by
  -- countably many elementary predictable sets, all of finite mass, cover `ι × Ω`
  obtain ⟨C, hC, hC_univ⟩ := 𝓕.isCountablySpanning_elementarySets
  have h_meas {u : Set (ι × Ω)} (hu : u ∈ 𝓕.elementarySets) : MeasurableSet[𝓕.predictable] u :=
    𝓕.measurableSet_predictable_of_mem_elementarySets hu
  refine @le_of_generateFrom_isSetSemiring _ 𝓕.predictable _ _ _ C 𝓕.isSetSemiring_elementarySets
    𝓕.predictable_eq_generateFrom_elementarySets hC_univ hC (fun n ↦ ?_) fun u hu ↦ ?_
  · rw [trim_measurableSet_eq _ (h_meas (hC n))]
    rcases (𝓕.mem_elementarySets_iff).1 (hC n) with ⟨F, -, h⟩ | ⟨s, t, F, -, h⟩
    · simp [h]
    · rw [h]
      exact measure_ne_top_of_subset
        (Set.prod_mono (Ioc_subset_Ioc_left bot_le) (subset_univ F)) (hB t)
  · rw [trim_measurableSet_eq _ (h_meas hu), trim_measurableSet_eq _ (h_meas hu)]
    rcases (𝓕.mem_elementarySets_iff).1 hu with ⟨F, -, rfl⟩ | ⟨s, t, F, hF, rfl⟩
    · simp
    · rcases le_total s t with hst | hst
      · exact h hst hF
      · simp [Ioc_eq_empty_of_le hst]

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

/-- A process which is almost everywhere bounded on `(a, b] × Ω` for the Doléans measure is
integrable there if `A b - A a` is integrable. -/
theorem integrableOn_doleansMeasureOfMono_Ioc_prod_univ {E : Type*} [NormedAddCommGroup E]
    {a b : ι} (hint : Integrable (fun ω ↦ A b ω - A a ω) P) {f : ι × Ω → E}
    (hf : AEStronglyMeasurable f ((P.doleansMeasureOfMono A).restrict (Ioc a b ×ˢ univ))) {C : ℝ}
    (hC : ∀ᵐ p ∂(P.doleansMeasureOfMono A).restrict (Ioc a b ×ˢ univ), ‖f p‖ ≤ C) :
    IntegrableOn f (Ioc a b ×ˢ univ) (P.doleansMeasureOfMono A) := by
  refine .of_bound ?_ hf C hC
  rw [doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc .univ hint.integrableOn]
  exact ENNReal.ofReal_lt_top

/-- The pathwise integrals over `(a, b]` of a process which is almost everywhere bounded on
`(a, b] × Ω` for the Doléans measure are integrable if `A b - A a` is integrable. -/
theorem integrable_setIntegral_Ioc_stieltjesMeasureOfMono {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ι} (hint : Integrable (fun ω ↦ A b ω - A a ω) P) {H : ι → Ω → E}
    (hH : AEStronglyMeasurable (Function.uncurry H)
      ((P.doleansMeasureOfMono A).restrict (Ioc a b ×ˢ univ))) {C : ℝ}
    (hC : ∀ᵐ p ∂(P.doleansMeasureOfMono A).restrict (Ioc a b ×ˢ univ),
      ‖Function.uncurry H p‖ ≤ C) :
    Integrable (fun ω ↦ ∫ t in Ioc a b, H t ω ∂stieltjesMeasureOfMono (A · ω)) P := by
  have h := ((integrableOn_doleansMeasureOfMono_Ioc_prod_univ hA hA_mono hA_rc hint hH
    hC).integrable_indicator (measurableSet_Ioc.prod .univ)).integral_doleansMeasureOfMono
      (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [← integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [indicator_apply])

/-- For `a ≤ b`, the increment `A b - A a` is integrable if and only if the Doléans measure of
`(a, b] × Ω` is finite. -/
theorem integrable_sub_iff_doleansMeasureOfMono_ne_top {a b : ι} (hab : a ≤ b) :
    Integrable (fun ω ↦ A b ω - A a ω) P ↔ P.doleansMeasureOfMono A (Ioc a b ×ˢ univ) ≠ ∞ := by
  rw [doleansMeasureOfMono_prod (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
    measurableSet_Ioc .univ, setLIntegral_univ]
  simp only [(hA_mono _).stieltjesMeasureOfMono_Ioc (hA_rc _)]
  exact (lintegral_ofReal_ne_top_iff_integrable ((hA b).sub (hA a)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA_mono ω hab))).symm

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

/-- If the closed intervals of `ι` are compact and `P` is s-finite, the total mass of the Doléans
measure of a process with measurable values and nondecreasing right-continuous paths is the expected
total variation of the paths, which may be infinite. The process need not be adapted. -/
theorem doleansMeasureOfMono_univ_eq_lintegral_eVariationOn :
    P.doleansMeasureOfMono A univ = ∫⁻ ω, eVariationOn (A · ω) univ ∂P := by
  rw [doleansMeasureOfMono_apply (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc) .univ]
  exact lintegral_congr fun ω ↦
    (hA_mono ω).stieltjesMeasureOfMono_univ_eq_eVariationOn (hA_rc ω)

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

omit hA in
/-- Let `A` and `B` have nondecreasing right-continuous paths, with every `B t` measurable. If
`B - A` is almost surely nondecreasing, then the Doléans measure of `A` is at most the one of `B`.
The process `A` need not be measurable. -/
theorem doleansMeasureOfMono_le_of_ae_monotone_sub (hB : ∀ t, Measurable (B t))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (h : ∀ᵐ ω ∂P, Monotone fun t ↦ B t ω - A t ω) :
    P.doleansMeasureOfMono A ≤ P.doleansMeasureOfMono B :=
  doleansMeasureOfMono_mono (measurable_stieltjesMeasureOfMono hB hB_mono hB_rc) le_rfl <|
    h.mono fun ω hω ↦ (hA_mono ω).stieltjesMeasureOfMono_le_of_monotone_sub (hA_rc ω) (hB_rc ω) hω

end Mass

/-- Let `A` and `B` have nondecreasing right-continuous paths and integrable increments. The Doléans
measure of `A` is at most the one of `B` on the predictable σ-algebra if and only if
`E[1_F (A t - A s)] ≤ E[1_F (B t - B s)]` for all times `s ≤ t` and all events `F` known at time
`s`. -/
theorem trim_doleansMeasureOfMono_le_iff_setIntegral_le [OrderBot ι] [CompactIccSpace ι]
    [SFinite P] {𝓕 : Filtration ι mΩ}
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P) :
    (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod ↔
      ∀ ⦃s t : ι⦄, s ≤ t → ∀ ⦃F : Set Ω⦄, MeasurableSet[𝓕 s] F →
        ∫ ω in F, (A t ω - A s ω) ∂P ≤ ∫ ω in F, (B t ω - B s ω) ∂P := by
  have hincr {X : ι → Ω → ℝ} (hX : ∀ t, Integrable (fun ω ↦ X t ω - X ⊥ ω) P) (s t : ι) :
      Integrable (fun ω ↦ X t ω - X s ω) P :=
    (hX t).sub_of_integrable_sub_right (hX s)
  -- the inequality for the elementary set `(s, t] × F` is the inequality between expectations
  have h_Ioc {s t : ι} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
      P.doleansMeasureOfMono A (Ioc s t ×ˢ F) ≤ P.doleansMeasureOfMono B (Ioc s t ×ˢ F) ↔
        ∫ ω in F, (A t ω - A s ω) ∂P ≤ ∫ ω in F, (B t ω - B s ω) ∂P := by
    rw [doleansMeasureOfMono_Ioc_prod hA hA_mono hA_rc (𝓕.le s F hF)
        (hincr hA_int s t).integrableOn,
      doleansMeasureOfMono_Ioc_prod hB hB_mono hB_rc (𝓕.le s F hF)
        (hincr hB_int s t).integrableOn,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω ↦ sub_nonneg.2 (hB_mono ω hst))]
  refine ⟨fun h s t hst F hF ↦ (h_Ioc hst hF).1 ?_, fun h ↦ ?_⟩
  · have hS := measurableSet_predictable_Ioc_prod s t hF
    rw [← trim_measurableSet_eq 𝓕.predictable_le_prod hS,
      ← trim_measurableSet_eq 𝓕.predictable_le_prod hS]
    exact h _
  · exact trim_doleansMeasureOfMono_le_of_forall_Ioc_prod
      (fun t ↦ (integrable_sub_iff_doleansMeasureOfMono_ne_top hB hB_mono hB_rc bot_le).1
        (hB_int t)) fun s t hst F hF ↦ (h_Ioc hst hF).2 (h hst hF)

end Measure

/-! ### Processes which differ by a submartingale or a martingale -/

/-- If `A` and `B` have nondecreasing right-continuous paths, `B` is measurable at each time with
integrable increments and `B - A` is a submartingale for a σ-finite filtration, then the Doléans
measure of `A` is at most the one of `B` on the predictable σ-algebra. -/
theorem Submartingale.trim_doleansMeasureOfMono_le [OrderBot ι] [CompactIccSpace ι]
    {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕] (hBA : Submartingale (B - A) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ t, Measurable (B t)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_int : ∀ t, Integrable (fun ω ↦ B t ω - B ⊥ ω) P) :
    (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      ≤ (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA (t : ι) : Measurable (A t) := by
    simpa using (hB t).sub ((hBA.stronglyAdapted t).mono (𝓕.le t)).measurable
  have hA_int (t : ι) : Integrable (fun ω ↦ A t ω - A ⊥ ω) P :=
    (hB_int t).sub_of_integrable_sub (hBA.integrable ⊥) (hBA.integrable t)
  refine (Measure.trim_doleansMeasureOfMono_le_iff_setIntegral_le hA hA_mono hA_rc hA_int hB hB_mono
    hB_rc hB_int).2 fun s t hst F hF ↦ ?_
  rw [← sub_nonneg, ← integral_sub ((hB_int t).sub_of_integrable_sub_right (hB_int s)).integrableOn
    ((hA_int t).sub_of_integrable_sub_right (hA_int s)).integrableOn]
  refine (sub_nonneg.2 (hBA.setIntegral_le hst hF)).trans_eq ?_
  rw [← integral_sub (hBA.integrable t).integrableOn (hBA.integrable s).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.sub_apply]
  ring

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
  have hB (t : ι) : Measurable (B t) :=
    (hAB.stronglyMeasurable_of_sub (fun t ↦ (hA t).stronglyMeasurable) t).measurable
  have hB_int (t : ι) : Integrable (fun ω ↦ B t ω - B ⊥ ω) P :=
    (hA_int t).sub_of_integrable_sub (hAB.integrable ⊥) (hAB.integrable t)
  have hBA : Martingale (B - A) 𝓕 P := by simpa using hAB.neg
  exact le_antisymm
    (hBA.submartingale.trim_doleansMeasureOfMono_le hA_mono hA_rc hB hB_mono hB_rc hB_int)
    (hAB.submartingale.trim_doleansMeasureOfMono_le hB_mono hB_rc hA hA_mono hA_rc hA_int)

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
  exact Measure.lintegral_lintegral_stieltjesMeasureOfMono_eq_of_trim_eq _
    (hAB.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hA_int hB_mono hB_rc)
    (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
    (measurable_stieltjesMeasureOfMono hB hB_mono hB_rc) hH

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
  exact Measure.integral_integral_stieltjesMeasureOfMono_eq_of_trim_eq _
    (hAB.trim_doleansMeasureOfMono_eq hA hA_mono hA_rc hA_int hB_mono hB_rc)
    (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc)
    (measurable_stieltjesMeasureOfMono hB hB_mono hB_rc) hH.stronglyMeasurable_uncurry hH_int

/-- If `A` and `B` have nondecreasing right-continuous paths, `A` has integrable increments and
`A - B` is a martingale, then `E[∫_{(a, b]} H dA] = E[∫_{(a, b]} H dB]` for every predictable `H`
which is almost everywhere bounded on `(a, b] × Ω` for the Doléans measure of `A`. -/
theorem integral_setIntegral_Ioc_stieltjesMeasureOfMono_eq (hAB : Martingale (A - B) 𝓕 P)
    (hA : ∀ t, Measurable (A t)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ι → Ω → E} (hH : IsStronglyPredictable 𝓕 H) {a b : ι} {C : ℝ}
    (hC : ∀ᵐ p ∂(P.doleansMeasureOfMono A).restrict (Ioc a b ×ˢ univ),
      ‖Function.uncurry H p‖ ≤ C) :
    ∫ ω, ∫ t in Ioc a b, H t ω ∂stieltjesMeasureOfMono (A · ω) ∂P
      = ∫ ω, ∫ t in Ioc a b, H t ω ∂stieltjesMeasureOfMono (B · ω) ∂P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have h_uncurry : Function.uncurry (fun t ω ↦ (Ioc a b).indicator (H · ω) t)
      = (Ioc a b ×ˢ univ).indicator (Function.uncurry H) := by
    ext ⟨t, ω⟩
    simp [indicator_apply]
  have hH_ind : IsStronglyPredictable 𝓕 fun t ω ↦ (Ioc a b).indicator (H · ω) t := by
    rw [IsStronglyPredictable, h_uncurry]
    exact hH.stronglyMeasurable_uncurry.indicator (measurableSet_predictable_Ioc_prod a b .univ)
  have hint : Integrable (fun ω ↦ A b ω - A a ω) P :=
    (hA_int b).sub_of_integrable_sub_right (hA_int a)
  have h := hAB.integral_integral_stieltjesMeasureOfMono_eq hA hA_mono hA_rc hA_int hB_mono hB_rc
    hH_ind <| by
      rw [h_uncurry]
      exact (Measure.integrableOn_doleansMeasureOfMono_Ioc_prod_univ hA hA_mono hA_rc hint
        (hH.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable
        hC).integrable_indicator (measurableSet_Ioc.prod .univ)
  simpa only [integral_indicator measurableSet_Ioc] using h

end Martingale

section Converse

variable [OrderBot ι] [CompactIccSpace ι] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]

/-- If `A` and `B` are adapted with nondecreasing right-continuous paths, `A` has integrable
increments, `A ⊥ - B ⊥` is integrable and the Doléans measures of `A` and `B` agree on the
predictable σ-algebra, then `A - B` is a martingale. The converse is
`Martingale.trim_doleansMeasureOfMono_eq`. -/
theorem martingale_sub_of_trim_doleansMeasureOfMono_eq
    (h : (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
      = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod)
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB : StronglyAdapted 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (h_bot : Integrable (A ⊥ - B ⊥) P) :
    Martingale (A - B) 𝓕 P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA' (t : ι) : Measurable (A t) := ((hA t).mono (𝓕.le t)).measurable
  have hB' (t : ι) : Measurable (B t) := ((hB t).mono (𝓕.le t)).measurable
  have h_Ioc {s t : ι} {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
      P.doleansMeasureOfMono A (Ioc s t ×ˢ F) = P.doleansMeasureOfMono B (Ioc s t ×ˢ F) := by
    have hS := measurableSet_predictable_Ioc_prod s t hF
    rw [← trim_measurableSet_eq 𝓕.predictable_le_prod hS, h, trim_measurableSet_eq _ hS]
  have hA_incr (s t : ι) : Integrable (fun ω ↦ A t ω - A s ω) P :=
    (hA_int t).sub_of_integrable_sub_right (hA_int s)
  -- the increments of `B` are integrable, as they have the same expectations as those of `A`
  have hB_incr {s t : ι} (hst : s ≤ t) : Integrable (fun ω ↦ B t ω - B s ω) P := by
    rw [Measure.integrable_sub_iff_doleansMeasureOfMono_ne_top hB' hB_mono hB_rc hst,
      ← h_Ioc .univ, ← Measure.integrable_sub_iff_doleansMeasureOfMono_ne_top hA' hA_mono hA_rc hst]
    exact hA_incr s t
  have h_int (t : ι) : Integrable ((A - B) t) P :=
    (((hA_int t).sub (hB_incr (bot_le (a := t)))).add h_bot).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  refine ((hA.sub hB).martingale_iff_setIntegral_eq h_int).2 fun s t hst F hF ↦ ?_
  have h_eq : ∫ ω in F, (A t ω - A s ω) ∂P = ∫ ω in F, (B t ω - B s ω) ∂P := by
    rw [← ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun ω ↦ sub_nonneg.2 (hA_mono ω hst))
        (integral_nonneg fun ω ↦ sub_nonneg.2 (hB_mono ω hst)),
      ← Measure.doleansMeasureOfMono_Ioc_prod hA' hA_mono hA_rc (𝓕.le s F hF)
        (hA_incr s t).integrableOn,
      ← Measure.doleansMeasureOfMono_Ioc_prod hB' hB_mono hB_rc (𝓕.le s F hF)
        (hB_incr hst).integrableOn, h_Ioc hF]
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (h_int t).integrableOn (h_int s).integrableOn,
    ← sub_eq_zero.2 h_eq,
    ← integral_sub (hA_incr s t).integrableOn (hB_incr hst).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.sub_apply]
  ring

/-- If `A` and `B` are adapted with nondecreasing right-continuous paths and `A` has integrable
increments, then `A - B` is a martingale if and only if `A ⊥ - B ⊥` is integrable and the Doléans
measures of `A` and `B` agree on the predictable σ-algebra. -/
theorem StronglyAdapted.martingale_sub_iff_integrable_and_trim_doleansMeasureOfMono_eq
    (hA : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_int : ∀ t, Integrable (fun ω ↦ A t ω - A ⊥ ω) P)
    (hB : StronglyAdapted 𝓕 B) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) :
    Martingale (A - B) 𝓕 P ↔ Integrable (A ⊥ - B ⊥) P ∧
      (P.doleansMeasureOfMono A).trim 𝓕.predictable_le_prod
        = (P.doleansMeasureOfMono B).trim 𝓕.predictable_le_prod :=
  ⟨fun hAB ↦ ⟨hAB.integrable ⊥, hAB.trim_doleansMeasureOfMono_eq
      (fun t ↦ ((hA t).mono (𝓕.le t)).measurable) hA_mono hA_rc hA_int hB_mono hB_rc⟩,
    fun h ↦ martingale_sub_of_trim_doleansMeasureOfMono_eq h.2 hA hA_mono hA_rc hA_int hB hB_mono
      hB_rc h.1⟩

end Converse

end MeasureTheory
