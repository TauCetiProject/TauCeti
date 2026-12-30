/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.PointProcess.Poisson.Filtered
public import TauCeti.Probability.Process.AEStronglyAdapted
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Process.Predictable.Field

/-!
# Compensated sums of predictable integrands against a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν` relative to a filtration `ℱ`,
with `ν` σ-finite, and let `h : ℝ≥0 → Ω → E → G` be a predictable integrand with values in a normed
space `G` such that `𝔼 ∫_{(0, t] × E} ‖h‖ ds dν < ∞` for every `t`. Then, almost surely, `h` is
integrable against `N` on `(0, t] × E` for every `t`. The compensated sum

`t ↦ ∫_{(0, t] × E} h dN - ∫_{(0, t] × E} h ds dν`

has almost surely càdlàg paths and is, up to indistinguishability, a martingale for `ℱ`: its
increment over `(s, t]` has mean zero on every event `F` of `ℱ s`, by the compensation formula on
an event of the present,
`IsFilteredPoissonRandomMeasure.setIntegral_setIntegral_eq_of_stronglyMeasurable_predictable`.

The integrals are Bochner integrals. If `G` is complete and `N` is a sum of Dirac masses, then
`∫_{(0, t] × E} h dN` is the absolutely convergent sum of `h` over the points of `N` in
`(0, t] × E`. If `G` is not complete, this interpretation fails: by the convention of Mathlib every
integral with values in `G` is then `0`, even that of a nonzero constant, so the compensated sum is
the zero process and the results below hold trivially. No separability of `G` is assumed.

The sum itself is adapted only up to indistinguishability. On the null event where `N` is not
σ-finite the value `∫_{(0, t] × E} h dN` need not be known at the time `t`, or even be a measurable
function of the sample point. So the compensated sum is a martingale if `ℱ` is complete, and is
indistinguishable from a martingale in general. The file
`TauCeti.Examples.Probability.PointProcess.CompensatedSum` has a compensated sum which is not
adapted.

For an integrand that does not depend on the sample point and the history of `N`, the martingale
property holds without completeness of `ℱ`, see
`TauCeti.Probability.IsPoissonRandomMeasure.martingale_setIntegral_sub_setIntegral`.

## Main results

* `IsFilteredPoissonRandomMeasure.lintegral_eNorm_setIntegral_sub_setIntegral_le`: the mean norm of
  `∫_K h dN - ∫_K h ds dν` is at most `2 𝔼 ∫_K ‖h‖ ds dν`.
* `IsFilteredPoissonRandomMeasure.ae_isCadlag_setIntegral_sub_setIntegral`: the compensated sum has
  almost surely càdlàg paths.
* `IsFilteredPoissonRandomMeasure.aestronglyAdapted_setIntegral_Ioc_prod`: the sum
  `t ↦ ∫_{(0, t] × E} h dN` is indistinguishable from an adapted process.
* `IsFilteredPoissonRandomMeasure.exists_martingale_indist_setIntegral_sub_setIntegral`: the
  compensated sum is indistinguishable from a martingale.
* `IsFilteredPoissonRandomMeasure.martingale_setIntegral_sub_setIntegral`: it is a martingale if the
  filtration is complete.

## References

* J. Poisat, *Lecture notes on jump processes*, §5.1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Springer, 2003,
  Chapter II, §1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω E G : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
  [NormedAddCommGroup G] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {h : ℝ≥0 → Ω → E → G}

namespace IsFilteredPoissonRandomMeasure

/-! ### The compensated integral over a set -/

section Set

variable {K : Set (ℝ≥0 × E)}

/-- A predictable integrand with a finite mean absolute integral over `K` against the intensity is
integrable for the product of `P` with the intensity restricted to `K`. -/
private theorem integrable_prod_restrict [SFinite ν]
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hfin : ∫⁻ ω, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    Integrable (fun q : Ω × (ℝ≥0 × E) ↦ h q.2.1 q.1 q.2.2)
      (P.prod ((nnvolume.prod ν).restrict K)) := by
  have hm : StronglyMeasurable fun q : Ω × (ℝ≥0 × E) ↦ h q.2.1 q.1 q.2.2 :=
    hh.comp_measurable (ℱ.measurable_prodMk_predictable_prod (E := E))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ hm.eNorm.aemeasurable]
  exact hfin.lt_top

variable [NormedSpace ℝ G]

/-- **The `L¹` bound for compensated integrals.** For a predictable `h` and a measurable
`K ⊆ ℝ≥0 × E`, the mean norm of `∫_K h dN - ∫_K h ds dν` is at most `2 𝔼 ∫_K ‖h‖ ds dν`. -/
theorem lintegral_eNorm_setIntegral_sub_setIntegral_le [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hK : MeasurableSet K) :
    ∫⁻ ω, ‖∫ p in K, h p.1 ω p.2 ∂N ω - ∫ p in K, h p.1 ω p.2 ∂nnvolume.prod ν‖ₑ ∂P ≤
      2 * ∫⁻ ω, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P := by
  have hm : Measurable fun q : Ω × (ℝ≥0 × E) ↦ ‖h q.2.1 q.1 q.2.2‖ₑ :=
    (hh.comp_measurable (ℱ.measurable_prodMk_predictable_prod (E := E))).eNorm
  have hKp : Measurable[ℱ.predictable.prod mE] fun p : (ℝ≥0 × Ω) × E ↦ (p.1.1, p.2) :=
    (ℱ.measurable_fst_predictable.comp measurable_fst).prodMk measurable_snd
  have hNK := hN.lintegral_lintegral_eq_of_measurable_predictable
    (H := fun s ω z ↦ K.indicator (fun p ↦ ‖h p.1 ω p.2‖ₑ) (s, z)) (hh.eNorm.indicator (hKp hK))
  simp only [Prod.mk.eta, lintegral_indicator hK] at hNK
  calc _ ≤ ∫⁻ ω, (∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂N ω +
        ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂nnvolume.prod ν) ∂P := by
        gcongr with ω
        exact eNorm_sub_le.trans
          (add_le_add (eNorm_integral_le_lintegral_eNorm _) (eNorm_integral_le_lintegral_eNorm _))
    _ = _ := by rw [lintegral_add_right _ hm.lintegral_prod_right', hNK, two_mul]

/-- The compensated integral over `K` is integrable. -/
private theorem integrable_setIntegral_sub_setIntegral [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hK : MeasurableSet K)
    (hfin : ∫⁻ ω, ∫⁻ p in K, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    Integrable (fun ω ↦ ∫ p in K, h p.1 ω p.2 ∂N ω - ∫ p in K, h p.1 ω p.2 ∂nnvolume.prod ν) P :=
  have := hN.isProbabilityMeasure
  (hN.integrable_setIntegral_of_stronglyMeasurable_predictable hh hK hfin).sub
    (integrable_prod_restrict hh hfin).integral_prod_left

end Set

/-! ### The compensated sum as a process -/

section Process

/-- Almost surely a predictable integrand with a finite mean absolute integral up to every time is
integrable on every `(0, t] × E`, both against `N` and against its intensity. -/
private theorem ae_forall_integrableOn_Ioc_prod [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ p in Ioc 0 t ×ˢ univ, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun p ↦ h p.1 ω p.2) (Ioc 0 t ×ˢ univ) (N ω) ∧
      IntegrableOn (fun p ↦ h p.1 ω p.2) (Ioc 0 t ×ˢ univ) (nnvolume.prod ν) := by
  have := hN.isProbabilityMeasure
  have hnat (n : ℕ) := (hN.ae_integrableOn_of_stronglyMeasurable_predictable hh
    (measurableSet_Ioc.prod .univ) (hfin n)).and
      (integrable_prod_restrict hh (hfin n)).prod_right_ae
  filter_upwards [ae_all_iff.2 hnat] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsub : Ioc 0 t ×ˢ (univ : Set E) ⊆ Ioc 0 (n : ℝ≥0) ×ˢ univ :=
    prod_mono_left (Ioc_subset_Ioc_right hn)
  exact ⟨(hω n).1.mono_set hsub, IntegrableOn.mono_set (hω n).2 hsub⟩

variable [NormedSpace ℝ G]

/-- **Paths of compensated sums.** Let `h` be predictable with `𝔼 ∫_{(0, t] × E} ‖h‖ ds dν < ∞` for
every `t`. Then almost every path of `t ↦ ∫_{(0, t] × E} h dN - ∫_{(0, t] × E} h ds dν` is
càdlàg. -/
theorem ae_isCadlag_setIntegral_sub_setIntegral [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ p in Ioc 0 t ×ˢ univ, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, IsCadlag fun t : ℝ≥0 ↦ ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂N ω -
      ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂nnvolume.prod ν := by
  filter_upwards [hN.ae_forall_integrableOn_Ioc_prod hh hfin] with ω hω
  exact (isCadlag_setIntegral_Ioc_prod .univ fun t ↦ (hω t).1).sub
    (isCadlag_setIntegral_Ioc_prod .univ fun t ↦ (hω t).2)

/-- For a predictable `h`, the process `t ↦ ∫_{(0, t] × E} h dN` is indistinguishable from an
adapted one. It need not be adapted itself: on the null event where `N` is not σ-finite, its value
at the time `t` may fail to be measurable. No integrability is assumed: where `h` is not integrable,
the Bochner integral is `0`. -/
theorem aestronglyAdapted_setIntegral_Ioc_prod [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2) :
    AEStronglyAdapted (fun (t : ℝ≥0) ω ↦ ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂N ω) ℱ P := by
  classical
  have hW (t : ℝ≥0) (n : ℕ) : MeasurableSet (Iic t ×ˢ spanningSets ν n) :=
    measurableSet_Iic.prod (measurableSet_spanningSets ν n)
  -- `R t` is the event, known at the time `t`, that `N` is σ-finite up to the time `t`.
  let R (t : ℝ≥0) : Set Ω := {ω | ∀ n, N ω (Iic t ×ˢ spanningSets ν n) < ∞}
  have hR (t : ℝ≥0) : MeasurableSet[ℱ t] (R t) := by
    simp only [R, ofPred_forall]
    exact .iInter fun n ↦ hN.measurable_apply (hW t n) (prod_mono_right (subset_univ _))
      measurableSet_Iio
  -- On `R t` the points up to the time `t` form an s-finite kernel.
  let κ (t : ℝ≥0) : @Kernel Ω (ℝ≥0 × E) (ℱ t) _ :=
    @Kernel.mk _ _ (ℱ t) _ (fun ω ↦ if ω ∈ R t then (N ω).restrict (Iic t ×ˢ univ) else 0)
      (.ite (hR t) (hN.measurable_restrict_Iic t) measurable_const)
  have hκ (t : ℝ≥0) : IsSFiniteKernel (κ t) := by
    refine Kernel.isSFiniteKernel_of_iUnion_eq_univ (κ t) (s := fun n ↦ univ ×ˢ spanningSets ν n)
      (fun n ↦ .prod .univ (measurableSet_spanningSets ν n))
      (by rw [← prod_iUnion, iUnion_spanningSets, univ_prod_univ]) fun ω n ↦ ?_
    by_cases hω : ω ∈ R t
    · simp only [κ, Kernel.coe_mk, hω, ite_true]
      rw [Measure.restrict_apply (.prod .univ (measurableSet_spanningSets ν n)), prod_inter_prod,
        univ_inter, inter_univ]
      exact (hω n).ne
    · simp [κ, hω]
  refine aestronglyAdapted_def.2 ⟨fun t ω ↦ ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂κ t ω, fun t ↦
    ℱ.stronglyMeasurable_setIntegral_kernel_predictable hh (measurableSet_Ioc.prod .univ)
      (prod_mono_left Ioc_subset_Iic_self), ?_⟩
  have hfin : ∀ᵐ ω ∂P, ∀ m n : ℕ, N ω (Iic (m : ℝ≥0) ×ˢ spanningSets ν n) < ∞ := by
    refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ hN.isPoissonRandomMeasure.ae_lt_top (hW m n) ?_
    rw [Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_spanningSets_lt_top ν n)
  filter_upwards [hfin] with ω hω t
  obtain ⟨m, hm⟩ := exists_nat_ge t
  have hωR : ω ∈ R t := fun n ↦
    (measure_mono (prod_mono_left (Iic_subset_Iic.2 hm))).trans_lt (hω m n)
  simp only [κ, Kernel.coe_mk, hωR, ite_true]
  rw [Measure.restrict_restrict_of_subset (prod_mono_left Ioc_subset_Iic_self)]

/-- **Compensated sums are martingales, up to indistinguishability.** Let `h` be predictable with
`𝔼 ∫_{(0, t] × E} ‖h‖ ds dν < ∞` for every `t`. Then
`t ↦ ∫_{(0, t] × E} h dN - ∫_{(0, t] × E} h ds dν` is indistinguishable from a martingale. If the
filtration is complete, it is one itself, see `martingale_setIntegral_sub_setIntegral`. -/
theorem exists_martingale_indist_setIntegral_sub_setIntegral [SigmaFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ p in Ioc 0 t ×ˢ univ, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → G, Martingale M ℱ P ∧
      (fun (t : ℝ≥0) ω ↦ ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂N ω -
        ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂nnvolume.prod ν) ≡ᵐ[P] M := by
  by_cases hG : CompleteSpace G
  swap
  · exact ⟨0, martingale_zero _ _ _, .of_forall fun ω t ↦ by
      simp [integral_of_not_completeSpace hG]⟩
  have := hN.isProbabilityMeasure
  have hdrift : StronglyAdapted ℱ
      fun (t : ℝ≥0) ω ↦ ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂nnvolume.prod ν := fun t ↦ by
    simpa only [Kernel.const_apply] using ℱ.stronglyMeasurable_setIntegral_kernel_predictable
      (κ := @Kernel.const _ _ (ℱ t) _ (nnvolume.prod ν)) hh (measurableSet_Ioc.prod .univ)
      (prod_mono_left Ioc_subset_Iic_self)
  obtain ⟨M, hM, hMeq⟩ := aestronglyAdapted_def.1
    ((hN.aestronglyAdapted_setIntegral_Ioc_prod hh).sub hdrift.aestronglyAdapted)
  have hMt (t : ℝ≥0) := hMeq.ae_eq_eval t
  have hint (t : ℝ≥0) := hN.integrable_setIntegral_sub_setIntegral hh
    (measurableSet_Ioc.prod .univ) (hfin t)
  refine ⟨M, (hM.martingale_iff_setIntegral_eq fun t ↦ (hint t).congr (hMt t)).2
    fun s t hst F hF ↦ ?_, hMeq⟩
  rw [← setIntegral_congr_ae₀ (ℱ.le s F hF).nullMeasurableSet ((hMt s).mono fun _ hω _ ↦ hω),
    ← setIntegral_congr_ae₀ (ℱ.le s F hF).nullMeasurableSet ((hMt t).mono fun _ hω _ ↦ hω), eq_comm,
    ← sub_eq_zero]
  simp only [Pi.sub_apply]
  rw [← integral_sub (hint t).integrableOn (hint s).integrableOn]
  have hfin' : ∫⁻ ω, ∫⁻ p in Ioc s t ×ˢ univ, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (hfin t) (lintegral_mono fun ω ↦ lintegral_mono_set
      (prod_mono_left (Ioc_subset_Ioc_left zero_le)))
  have hst' : MeasurableSet (Ioc s t ×ˢ (univ : Set E)) := measurableSet_Ioc.prod .univ
  -- The increment is the compensated integral over `(s, t] × E`, which has mean zero on `F` by the
  -- compensation formula on an event of `ℱ s`.
  calc _ = ∫ ω in F, (∫ p in Ioc s t ×ˢ univ, h p.1 ω p.2 ∂N ω -
        ∫ p in Ioc s t ×ˢ univ, h p.1 ω p.2 ∂nnvolume.prod ν) ∂P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hN.ae_forall_integrableOn_Ioc_prod hh hfin] with ω hω
        rw [sub_sub_sub_comm, setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod .univ hst (hω t).1,
          setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod .univ hst (hω t).2]
    _ = 0 := by
        rw [integral_sub
          (hN.integrable_setIntegral_of_stronglyMeasurable_predictable hh hst' hfin').integrableOn
          (integrable_prod_restrict hh hfin').integral_prod_left.integrableOn, sub_eq_zero]
        exact hN.setIntegral_setIntegral_eq_of_stronglyMeasurable_predictable hh hF hst'
          (prod_mono_left Ioc_subset_Ioi_self)
          (ne_top_of_le_ne_top hfin' (setLIntegral_le_lintegral _ _))

/-- **Compensated sums are martingales.** Let `N` be a Poisson random measure relative to a complete
filtration `ℱ` whose mark measure `ν` is σ-finite, and let `h` be predictable with
`𝔼 ∫_{(0, t] × E} ‖h‖ ds dν < ∞` for every `t`. Then
`t ↦ ∫_{(0, t] × E} h dN - ∫_{(0, t] × E} h ds dν` is a martingale. If `ℱ` is not complete, it need
not be adapted. -/
theorem martingale_setIntegral_sub_setIntegral [SigmaFinite ν] [ℱ.IsComplete P]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hh : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, ∫⁻ p in Ioc 0 t ×ˢ univ, ‖h p.1 ω p.2‖ₑ ∂(nnvolume.prod ν) ∂P ≠ ∞) :
    Martingale (fun (t : ℝ≥0) ω ↦ ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂N ω -
      ∫ p in Ioc 0 t ×ˢ univ, h p.1 ω p.2 ∂nnvolume.prod ν) ℱ P := by
  obtain ⟨M, hM, hMeq⟩ := hN.exists_martingale_indist_setIntegral_sub_setIntegral hh hfin
  by_cases hG : CompleteSpace G
  swap
  · have := hN.isProbabilityMeasure
    simpa only [integral_of_not_completeSpace hG, sub_zero] using martingale_const ℱ P (0 : G)
  -- Both integrals lie in the closed span of the range of `h`, which is separable.
  let S : Submodule ℝ G :=
    (Submodule.span ℝ (range fun p : (ℝ≥0 × Ω) × E ↦ h p.1.1 p.1.2 p.2)).topologicalClosure
  have hS : TopologicalSpace.IsSeparable (S : Set G) := hh.isSeparable_range.span.closure
  have hmem (μ : Measure (ℝ≥0 × E)) (ω : Ω) : ∫ p, h p.1 ω p.2 ∂μ ∈ S :=
    integral_mem_of_isClosed (Submodule.isClosed_topologicalClosure _) <| .of_forall fun p ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨((p.1, ω), p.2), rfl⟩)
  have hX := hM.stronglyAdapted.aestronglyAdapted.congr hMeq.symm
  refine ⟨hX.stronglyAdapted_of_isSeparable_range fun t ↦
    hS.mono (range_subset_iff.2 fun ω ↦ S.sub_mem (hmem _ ω) (hmem _ ω)), fun hst ↦ ?_⟩
  exact (condExp_congr_ae (hMeq.ae_eq_eval _)).trans
    ((hM.condExp_ae_eq hst).trans (hMeq.ae_eq_eval _).symm)

end Process

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability
