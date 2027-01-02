/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.InformationTheory.Hellinger.CompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.InformationTheory.RenyiDivergence.Prod
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# The chain bound for the Rényi divergence

Let `μ` be an s-finite measure and `ν` a measure on `X`, and `κ`, `η` Markov kernels from `X` to
`Y`. If the Rényi divergence of order `α ≥ 0` of `κ x` from `η x` is at most `c` for `μ`-almost
every `x`, then the divergence of the joint laws satisfies `D_α(μ ⊗ₘ κ ‖ ν ⊗ₘ η) ≤ D_α(μ ‖ ν) + c`.
This is the computation behind the adaptive composition of mechanisms in Rényi differential privacy.

After normalization `μ` and `ν` are probability measures or `0`; at the order `0`, `μ` is first
replaced by an equivalent finite measure. For probability measures, suppose that `X` is countable or
`Y` is countably generated. At the order `0`, the joint density is positive where the density of `μ`
and the density of `κ x` are both positive, so the set where it is positive has `ν ⊗ₘ η`-mass at
least `exp (-c) ν {dμ/dν > 0}`. For `α > 1` and finite divergences the Hellinger integral of the
joint laws is the integral of `H_α(κ x, η x) ≤ exp ((α - 1) c)` with a weight whose total is the
Hellinger integral of `μ` and `ν` (`TauCeti.hellingerIntegral_compProd`). For `0 < α < 1` the
inequality between the integrals reverses, and so does the division by `α - 1 < 0`. Up to a null
set, the weight vanishes where the bound on `D_α(κ x ‖ η x)` fails, since it contains a positive
power of the density of `μ`. At the order `1` the bound is the chain rule for the relative entropy.
The case of arbitrary spaces follows from that of a countably generated `Y` by data processing along
a map from `Y` to the Cantor space.

At order `2` the bound cannot be improved in general to `D_2(μ ‖ ν)` plus the `μ`-average of
`D_2(κ x ‖ η x)`, even for probability measures and Markov kernels. In the last example below,
`μ = ν` is a probability measure on two points, so the Hellinger integral of the joint laws is the
`μ`-average of `H_2(κ x, η x)`, and the logarithm is taken after averaging.

## Main statements

* `TauCeti.renyiDiv_compProd_le`: the chain bound, for an s-finite `μ`, any `ν` and Markov kernels
  on arbitrary measurable spaces, and orders `α ≥ 0`.

## References

* Ilya Mironov, *Rényi differential privacy*, CSF 2017, arXiv:1702.07476, version 3: Proposition 1,
  p. 4, and the computation in its proof. The source treats `α > 1` and probability laws with
  densities on the output spaces, with a bound for every `x`. Here every `α ≥ 0`, s-finite `μ`
  and a bound for `μ`-almost every `x` are allowed, and there is no hypothesis on the measurable
  spaces.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The chain bound at the order `1`, where it follows from the chain rule for the relative
entropy. -/
private theorem renyiDiv_one_compProd_le [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ η : Kernel X Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂μ, renyiDiv 1 (κ x) (η x) ≤ c) :
    renyiDiv 1 (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv 1 μ ν + c := by
  rw [renyiDiv_one, renyiDiv_one, klDiv_compProd_eq_add_lintegral]
  gcongr
  refine (lintegral_mono_ae (g := fun _ ↦ c) (hc.mono fun x hx ↦ ?_)).trans_eq (by simp)
  rwa [renyiDiv_one] at hx

/-- The set where the joint density is positive contains the points at which the densities of the
first marginals and of the kernels are positive, which bounds its mass from below. -/
private lemma setLIntegral_le_compProd_setOf_rnDeriv_pos
    [MeasurableSpace.CountableOrCountablyGenerated X Y] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η] :
    ∫⁻ x in {x | 0 < μ.rnDeriv ν x}, η x {y | 0 < κ.rnDeriv η x y} ∂ν ≤
      (ν ⊗ₘ η) {z | 0 < (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) z} := by
  set A : Set X := {x | 0 < μ.rnDeriv ν x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (μ.measurable_rnDeriv ν)
  set S : Set (X × Y) := {z | 0 < κ.rnDeriv η z.1 z.2}
  set T : Set (X × Y) := {z | 0 < (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (Kernel.measurable_rnDeriv κ η)
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hST : ∀ᵐ z ∂(ν.restrict A ⊗ₘ η), z ∈ S → z ∈ T := by
    filter_upwards [(Measure.restrict_le_self.absolutelyContinuous.compProd_left η).ae_le
        (rnDeriv_measure_compProd μ ν κ η),
      ((Measure.restrict_setOf_rnDeriv_pos_absolutelyContinuous μ ν).compProd_left η).ae_le
        (rnDeriv_measure_compProd_right μ κ η),
      Measure.ae_compProd_of_ae_fst η hA (ae_restrict_mem hA)] with z hz _ hzA hzS
    simp only [T, mem_ofPred_eq, hz]
    exact ENNReal.mul_pos (ne_of_gt hzA) (ne_of_gt hzS)
  calc ∫⁻ x in A, η x (Prod.mk x ⁻¹' S) ∂ν
      = (ν.restrict A ⊗ₘ η) S := (Measure.compProd_apply hS).symm
    _ ≤ (ν.restrict A ⊗ₘ η) T := measure_mono_ae hST
    _ = ∫⁻ x in A, η x (Prod.mk x ⁻¹' T) ∂ν := Measure.compProd_apply hT
    _ ≤ (ν ⊗ₘ η) T := (setLIntegral_le_lintegral _ _).trans_eq (Measure.compProd_apply hT).symm

/-- The chain bound at the order `0`. -/
private theorem renyiDiv_zero_compProd_le [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ η : Kernel X Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂μ, renyiDiv 0 (κ x) (η x) ≤ c) :
    renyiDiv 0 (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv 0 μ ν + c := by
  rcases eq_or_ne c ∞ with rfl | hctop
  · rw [add_top]
    exact le_top
  set A : Set X := {x | 0 < μ.rnDeriv ν x}
  -- The kernel bound says that `η x` gives mass at least `exp (-c)` to the set of positive density.
  have hbound : ∀ᵐ x ∂(ν.restrict A), EReal.exp (-c) ≤ η x {y | 0 < κ.rnDeriv η x y} := by
    filter_upwards [(Measure.restrict_setOf_rnDeriv_pos_absolutelyContinuous μ ν).ae_le hc]
      with x hx
    have hae : {y | 0 < κ.rnDeriv η x y} =ᵐ[η x] {y | 0 < (κ x).rnDeriv (η x) y} := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
      simp only [hy]
    have hlog : 0 ≤ -ENNReal.log (η x {y | 0 < (κ x).rnDeriv (η x) y}) :=
      EReal.le_neg.mpr (by simpa using ENNReal.log_le_log_iff.mpr prob_le_one)
    rw [renyiDiv_zero, ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hlog,
      EReal.neg_le, ← EReal.exp_le_exp_iff, ENNReal.exp_log] at hx
    rwa [measure_congr hae]
  have hmass : EReal.exp (-c) * ν A ≤ (ν ⊗ₘ η) {z | 0 < (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) z} :=
    calc EReal.exp (-c) * ν A
        = ∫⁻ _ in A, EReal.exp (-c) ∂ν := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in A, η x {y | 0 < κ.rnDeriv η x y} ∂ν := lintegral_mono_ae hbound
      _ ≤ _ := setLIntegral_le_compProd_setOf_rnDeriv_pos μ ν κ η
  -- Take minus the logarithm.
  have hlog : 0 ≤ -ENNReal.log (ν A) :=
    EReal.le_neg.mpr (by simpa using ENNReal.log_le_log_iff.mpr prob_le_one)
  rw [renyiDiv_zero, renyiDiv_zero, add_comm]
  change (-ENNReal.log ((ν ⊗ₘ η) {z | 0 < (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) z})).toENNReal ≤
    c + (-ENNReal.log (ν A)).toENNReal
  refine (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr
    (ENNReal.log_le_log hmass))).trans_eq ?_
  rw [ENNReal.log_mul_add, EReal.log_exp, EReal.neg_add (.inl (by simpa)) (.inl (by simp)),
    sub_eq_add_neg, neg_neg, EReal.toENNReal_add (EReal.coe_ennreal_nonneg _) hlog,
    EReal.toENNReal_coe]

/-- The chain bound `renyiDiv_compProd_le` for probability measures and Markov kernels, when `X`
is countable or `Y` is countably generated, so that the densities and the Hellinger integral of the
joint laws can be disintegrated. -/
private theorem renyiDiv_compProd_le_of_countableOrCountablyGenerated
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {α : ℝ} (hα : 0 ≤ α) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ η : Kernel X Y) [IsMarkovKernel κ]
    [IsMarkovKernel η] {c : ℝ≥0∞} (hc : ∀ᵐ x ∂μ, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c := by
  rcases hα.eq_or_lt with rfl | hα
  · exact renyiDiv_zero_compProd_le μ ν κ η hc
  rcases eq_or_ne α 1 with rfl | hα₁
  · exact renyiDiv_one_compProd_le μ ν κ η hc
  by_cases hD : renyiDiv α μ ν = ∞
  · rw [hD, top_add]
    exact le_top
  by_cases hctop : c = ∞
  · rw [hctop, add_top]
    exact le_top
  have hHtop := ((renyiDiv_ne_top_iff hα.ne' hα₁).mp hD).2
  let w : X → ℝ≥0∞ := fun x ↦ μ.rnDeriv (μ + ν) x ^ α * ν.rnDeriv (μ + ν) x ^ (1 - α)
  have hw : Measurable w := by fun_prop
  have hH : hellingerIntegral α μ ν = ∫⁻ x, w x ∂(μ + ν) := hellingerIntegral_def α μ ν
  have hJ : hellingerIntegral α (μ ⊗ₘ κ) (ν ⊗ₘ η) =
      ∫⁻ x, w x * hellingerIntegral α (κ x) (η x) ∂(μ + ν) :=
    hellingerIntegral_compProd α (Measure.absolutelyContinuous_self_add μ ν)
      (Measure.absolutelyContinuous_add_self μ ν) κ η
  -- The weight `w` vanishes where the density of `μ` does, so the bound holds where `w ≠ 0`.
  have hcw : ∀ᵐ x ∂(μ + ν), w x ≠ 0 → renyiDiv α (κ x) (η x) ≤ c := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ + ν) hc] with x hx hwx
    exact hx fun h ↦ hwx (by simp only [w, h, ENNReal.zero_rpow_of_pos hα, zero_mul])
  have hmono {f g : X → ℝ≥0∞} (hfg : ∀ x, renyiDiv α (κ x) (η x) ≤ c → f x ≤ g x) :
      ∫⁻ x, w x * f x ∂(μ + ν) ≤ ∫⁻ x, w x * g x ∂(μ + ν) := by
    refine lintegral_mono_ae (hcw.mono fun x hx ↦ ?_)
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · rw [hwx, zero_mul, zero_mul]
    · grw [hfg x (hx hwx)]
  have hexp : ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α μ ν + c).toReal)) =
      ENNReal.ofReal (Real.exp ((α - 1) * (renyiDiv α μ ν).toReal)) *
        ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) := by
    rw [ENNReal.toReal_add hD hctop, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rcases hα₁.lt_or_gt with hα1 | hα1
  · rw [renyiDiv_le_iff_of_lt_one hα.ne' hα1
      (hellingerIntegral_compProd_ne_top hα.le hα1.le κ η hHtop)
      (ENNReal.add_ne_top.mpr ⟨hD, hctop⟩), hexp, hJ]
    grw [(renyiDiv_le_iff_of_lt_one hα.ne' hα1 hHtop hD).mp le_rfl, hH, ← lintegral_mul_const _ hw]
    exact hmono fun x ↦ (renyiDiv_le_iff_of_lt_one hα.ne' hα1
      (hellingerIntegral_lt_top hα.le hα1.le).ne hctop).mp
  · rw [renyiDiv_le_iff_of_one_lt hα1 (ENNReal.add_ne_top.mpr ⟨hD, hctop⟩), hexp, hJ]
    grw [← (renyiDiv_le_iff_of_one_lt hα1 hD).mp le_rfl, hH, ← lintegral_mul_const _ hw]
    exact hmono fun x ↦ (renyiDiv_le_iff_of_one_lt hα1 hctop).mp

/-- The chain bound `renyiDiv_compProd_le` for probability measures and Markov kernels. -/
private theorem renyiDiv_compProd_le_of_isProbabilityMeasure {α : ℝ} (hα : 0 ≤ α) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ η : Kernel X Y) [IsMarkovKernel κ]
    [IsMarkovKernel η] {c : ℝ≥0∞} (hc : ∀ᵐ x ∂μ, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c := by
  obtain ⟨r, hr, h⟩ := μ.exists_measurable_hellingerIntegral_compProd_map_eq ν κ η
  have := Kernel.IsMarkovKernel.map κ hr
  have := Kernel.IsMarkovKernel.map η hr
  have key {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≠ 1) :
      renyiDiv β (μ ⊗ₘ κ.map r) (ν ⊗ₘ η.map r) = renyiDiv β (μ ⊗ₘ κ) (ν ⊗ₘ η) :=
    renyiDiv_eq_of_hellingerIntegral_eq hβ₀.ne' hβ₁ (h β)
  -- The orders `0` and `1` are limits of the orders between them.
  have heq : renyiDiv α (μ ⊗ₘ κ.map r) (ν ⊗ₘ η.map r) = renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
    rcases hα.eq_or_lt with rfl | hα
    · refine tendsto_nhds_unique (Measure.tendsto_renyiDiv_nhdsGT_zero _ _)
        ((Measure.tendsto_renyiDiv_nhdsGT_zero _ _).congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ using (key hβ.1 hβ.2.ne).symm
    rcases eq_or_ne α 1 with rfl | hα₁
    · refine tendsto_nhds_unique (Measure.tendsto_renyiDiv_nhdsLT_one _ _)
        ((Measure.tendsto_renyiDiv_nhdsLT_one _ _).congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ using (key hβ.1 hβ.2.ne).symm
    · exact key hα hα₁
  rw [← heq]
  refine renyiDiv_compProd_le_of_countableOrCountablyGenerated hα μ ν _ _ (hc.mono fun x hx ↦ ?_)
  rw [Kernel.map_apply _ hr, Kernel.map_apply _ hr]
  exact (renyiDiv_map_le α _ _ hr.aemeasurable hr.aemeasurable).trans hx

/-- The chain bound `renyiDiv_compProd_le` for measures that are probability measures or `0`. -/
private theorem renyiDiv_compProd_le_of_isZeroOrProbabilityMeasure {α : ℝ} (hα : 0 ≤ α)
    (μ ν : Measure X) [IsZeroOrProbabilityMeasure μ] [IsZeroOrProbabilityMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂μ, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · -- Both sides are `∞`, except at the order `1`, where both are the mass of `ν`.
    rw [Measure.compProd_zero_left]
    rcases eq_or_ne α 1 with rfl | hα₁
    · simp only [renyiDiv_one_def, smul_zero, klDiv_zero_left, inv_measure_univ_smul_eq_self]
      rw [Measure.compProd_apply_univ]
      exact le_self_add
    · rw [renyiDiv_zero_measure_left hα₁ ν, top_add]
      exact le_top
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | _
  · rw [renyiDiv_zero_measure_right α μ, top_add]
    exact le_top
  exact renyiDiv_compProd_le_of_isProbabilityMeasure hα μ ν κ η hc

/-- **Chain bound** for the Rényi divergence of composition-products (Mironov, proof of
Proposition 1): for an s-finite measure `μ` and a measure `ν` on `X`, Markov kernels `κ`, `η` from
`X` to `Y`, an order `α ≥ 0` and `c ∈ [0, ∞]`, if `D_α(κ x ‖ η x) ≤ c` for `μ`-almost every `x`,
then `D_α(μ ⊗ₘ κ ‖ ν ⊗ₘ η) ≤ D_α(μ ‖ ν) + c`. The measurable spaces `X` and `Y` are arbitrary.

Markov kernels preserve the total mass of the input. A kernel whose mass depends on the input can
reweight the first marginal. -/
theorem renyiDiv_compProd_le {α : ℝ} (hα : 0 ≤ α) (μ ν : Measure X) [SFinite μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] {c : ℝ≥0∞}
    (hc : ∀ᵐ x ∂μ, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c := by
  -- The divergence compares normalized measures, which are probability measures or `0`.
  rcases hα.eq_or_lt with rfl | hα₀
  swap
  · rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀.ne' μ ν,
      ← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀.ne' (μ ⊗ₘ κ),
      Measure.inv_measure_univ_smul_compProd, Measure.inv_measure_univ_smul_compProd]
    exact renyiDiv_compProd_le_of_isZeroOrProbabilityMeasure hα _ _ κ η
      (Measure.ae_smul_measure hc _)
  -- At the order `0`, first reduce to finite measures.
  by_cases hν : ν univ = ∞
  · rw [renyiDiv_zero_eq_top_of_measure_univ_eq_top μ hν, top_add]
    exact le_top
  have : IsFiniteMeasure ν := ⟨Ne.lt_top hν⟩
  rw [renyiDiv_zero_congr_left ν (absolutelyContinuous_toFinite μ)
      (toFinite_absolutelyContinuous μ),
    renyiDiv_zero_congr_left (ν ⊗ₘ η) ((absolutelyContinuous_toFinite μ).compProd_left κ)
      ((toFinite_absolutelyContinuous μ).compProd_left κ),
    ← renyiDiv_inv_measure_univ_smul 0 μ.toFinite ν,
    ← renyiDiv_inv_measure_univ_smul 0 (μ.toFinite ⊗ₘ κ),
    Measure.inv_measure_univ_smul_compProd, Measure.inv_measure_univ_smul_compProd]
  exact renyiDiv_compProd_le_of_isZeroOrProbabilityMeasure le_rfl _ _ κ η
    (Measure.ae_smul_measure ((toFinite_absolutelyContinuous μ).ae_le hc) _)

/-! ### Examples -/

/-- The chain bound for probability measures and Markov kernels, with a bound on `D_α(κ x ‖ η x)`
for every `x`. -/
example {α : ℝ} (hα : 0 ≤ α) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] {c : ℝ≥0∞}
    (hc : ∀ x, renyiDiv α (κ x) (η x) ≤ c) :
    renyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ renyiDiv α μ ν + c :=
  renyiDiv_compProd_le hα μ ν κ η (.of_forall hc)

/-- For probability measures `μ`, `ν` and constant kernels with values the probability measures `P`
and `Q`, the joint laws are products, and the chain bound with `c = D_α(P ‖ Q)` is an equality. The
equality holds for every real `α`. -/
example (α : ℝ) (μ ν : Measure X) (P Q : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    renyiDiv α (μ ⊗ₘ Kernel.const X P) (ν ⊗ₘ Kernel.const X Q) =
      renyiDiv α μ ν + renyiDiv α P Q := by
  rw [Measure.compProd_const, Measure.compProd_const, renyiDiv_prod]

/-- At order `2`, the average of the divergences of the kernels does not bound the divergence of the
joint laws. Let `μ` be uniform on two points, and let `P` and `Q` be probability measures with
`H_2(P, Q) = 4/3`, as for the laws on two points with masses `(1/2, 1/2)` and `(1/4, 3/4)`. Let both
kernels be `P` at `false`, and let them be `P` and `Q` at `true`. The Hellinger integral of order
`2` of the joint laws is `(1 + 4/3) / 2 = 7/6`, and `log (4/3) / 2 < log (7/6)`. -/
example (μ : Measure Bool) [IsProbabilityMeasure μ] (hμ : ∀ b, μ {b} = 2⁻¹) (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : hellingerIntegral 2 P Q = ENNReal.ofReal (4 / 3)) :
    (renyiDiv 2 P Q).toReal / 2 < (renyiDiv 2 (μ ⊗ₘ Kernel.const Bool P)
      (μ ⊗ₘ Kernel.piecewise (measurableSet_singleton true) (Kernel.const Bool Q)
        (Kernel.const Bool P))).toReal := by
  have hJ : hellingerIntegral 2 (μ ⊗ₘ Kernel.const Bool P)
      (μ ⊗ₘ Kernel.piecewise (measurableSet_singleton true) (Kernel.const Bool Q)
        (Kernel.const Bool P)) = ENNReal.ofReal (4 / 3) * 2⁻¹ + 2⁻¹ := by
    rw [hellingerIntegral_compProd_right, lintegral_fintype]
    simp [Kernel.piecewise_apply, hμ, hPQ]
  have hval : (ENNReal.ofReal (4 / 3) * 2⁻¹ + 2⁻¹).toReal = 7 / 6 := by
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [toReal_renyiDiv zero_lt_two (by norm_num), toReal_renyiDiv zero_lt_two (by norm_num), hJ,
    hval, hPQ, ENNReal.toReal_ofReal (by norm_num)]
  have h : Real.log (4 / 3) < 2 * Real.log (7 / 6) := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end TauCeti
