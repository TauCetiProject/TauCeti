/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Dynamics.BirkhoffSum.Integrable
import TauCeti.Data.EReal.Operations
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Cover
import TauCeti.Dynamics.Entropy.Pressure.Iterate
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.Factor.KernelProduct
import TauCeti.Dynamics.Ergodic.MeasureEntropy.CoverCount.Compact
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.Dynamics.Ergodic.MeasureEntropy.KernelMixture
import TauCeti.Dynamics.Ergodic.MeasureEntropy.WeightedCoverCount
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Entropy plus mean potential is bounded by topological pressure

For an invariant weakly regular probability on a compact uniform space with measurable opens,
the Kolmogorov–Sinai entropy plus the mean of a continuous potential is at most the
topological pressure of the continuous map. This is the lower bound in the variational
principle, with entropy and pressure allowed to be infinite.

When the topological entropy is finite, the real free energy `h_ν(T) + ∫ φ dν` of an average
`κ ∘ₘ ρ` of invariant probabilities is the average of the real free energies of the `κ s`
(`TauCeti.toReal_measureEntropy_add_integral_kernel_comp`), which are integrable
(`TauCeti.integrable_toReal_measureEntropy_add_integral_kernel`).

## References

* M. Misiurewicz, *A short proof of the variational principle for a Z₊ᴺ action on a compact
  space*, Astérisque 40 (1976), §3, Part I.
-/

public section

open Dynamics ExpGrowth Filter Function MeasureTheory Set
open scoped ENNReal Topology Uniformity

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {φ : X → ℝ} {U : SetRel X X}

private theorem partitionEntropyRate_add_integral_sub_le_coverPressureEntourage
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hT : MeasurePreserving T μ μ) (hφ : Integrable φ μ)
    {ζ : X → ι ⊕ Unit} (hζ : Measurable ζ) (hsep : IsInlSeparated ζ U)
    (hUm : ∀ n y, MeasurableSet {x | (x, y) ∈ dynEntourage T U n})
    {ε : ℝ} (hε : ∀ x y, (x, y) ∈ U → φ x ≤ φ y + ε) :
    (((partitionEntropyRate μ T ζ).toReal + (∫ x, φ x ∂μ) - Real.log 2 - ε : ℝ) : EReal) ≤
      coverPressureEntourage T φ U := by
  classical
  have := Fintype.ofFinite ι
  let r := (partitionEntropyRate μ T ζ).toReal + (∫ x, φ x ∂μ) - Real.log 2 - ε
  rw [coverPressureEntourage_def, ← expGrowthSup_exp (a := (r : EReal))]
  refine expGrowthSup_eventually_monotone (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  -- Evaluate the exponential growth comparison at the block length `n`.
  change EReal.exp ((r : EReal) * n) ≤ pressureCoverSum T φ U n
  rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, le_pressureCoverSum_iff]
  intro s hs
  have hosc : ∀ x y, (x, y) ∈ dynEntourage T U n →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + n * ε := by
    intro x y hxy
    rw [mem_dynEntourage] at hxy
    simpa only [birkhoffSum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum fun k hk ↦ hε _ _ (hxy k (Finset.mem_range.1 hk)))
  have hc := hsep.labelEntropy_iteratedPartitionLabel_add_integral_le
    hT.measurable hζ hs (fun y _ ↦ hUm n y) (integrable_birkhoffSum hT hφ) hosc
  rw [hT.integral_birkhoffSum hφ, nsmul_eq_mul] at hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := (le_div_iff₀ hn').1
    (partitionEntropyRate_toReal_le_div_labelEntropy (μ := μ) (T := T) ζ
      (Nat.zero_lt_of_lt hn))
  have hsne : s.Nonempty := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    obtain ⟨y, hy, _⟩ := hs (mem_univ x)
    exact ⟨y, hy⟩
  have hpos := Finset.sum_pos (f := fun y ↦ Real.exp (birkhoffSum T φ n y))
    (fun _ _ ↦ Real.exp_pos _) hsne
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.le_log_iff_exp_le hpos).1
  dsimp only [r]
  linarith

section Compact

variable [UniformSpace X] [CompactSpace X] [OpensMeasurableSpace X] [μ.WeaklyRegular]

private theorem partitionEntropyRate_toReal_add_integral_le_of_pressure_eq_coe
    (hT : MeasurePreserving T μ μ) (hTc : Continuous T) (hφ : Continuous φ)
    {p : ℝ} (hp : topologicalPressure T φ = p)
    {m : ℕ} {a : X → Fin m} (ha : Measurable a) :
    (partitionEntropyRate μ T a).toReal + (∫ x, φ x ∂μ) ≤ Real.log 2 + p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let c := Real.log m
  have hc : 0 ≤ c := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [c]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm)
  let δ := ε / 2 / (c + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  have hδle : δ * c ≤ ε / 2 := by
    have hratio : c / (c + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc
      δ * c = ε / 2 * (c / (c + 1)) := by dsimp only [δ]; ring
      _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity) hratio
  obtain ⟨S, V, hSm, hμS, hV, hVo, hsep⟩ :=
    exists_isOpen_entourage_isInlSeparated_restrictLabel (μ := μ) ha
      (ENNReal.ofReal_pos.2 hδ).ne'
  let U : SetRel X X := V ∩ {q | dist (φ q.1) (φ q.2) < ε / 2}
  have hU : U ∈ 𝓤 X := inter_mem hV (CompactSpace.uniformContinuous_of_continuous hφ
    (Metric.dist_mem_uniformity (half_pos hε)))
  have hUo : IsOpen U :=
    hVo.inter (isOpen_lt ((hφ.comp continuous_fst).dist (hφ.comp continuous_snd)) continuous_const)
  have hosc (x y : X) (hxy : (x, y) ∈ U) : φ x ≤ φ y + ε / 2 := by
    have hxy' := hxy.2
    simp only [mem_ofPred_eq, Real.dist_eq] at hxy'
    linarith [le_abs_self (φ x - φ y)]
  let ζ := restrictLabel a S
  have hζ : Measurable ζ := measurable_restrictLabel ha hSm
  have hrate := (partitionEntropyRate_add_integral_sub_le_coverPressureEntourage hT
    hφ.integrable_of_compactSpace hζ (hsep.mono inter_subset_left)
    (fun n y ↦ ((isOpen.dynEntourage hTc hUo n).preimage
      (continuous_id.prodMk continuous_const)).measurableSet) hosc).trans
    ((coverPressureEntourage_le_coverPressure hU).trans
      (coverPressure_le_topologicalPressure (CompactSpace.uniformContinuous_of_continuous hTc) φ))
  rw [hp, EReal.coe_le_coe_iff] at hrate
  have hcost : conditionalPartitionEntropy μ a ζ ≤ ENNReal.ofReal (δ * c) := by
    rw [ENNReal.ofReal_mul hδ.le]
    simpa only [Fintype.card_fin, c] using
      (conditionalPartitionEntropy_restrictLabel_le (μ := μ) ha hSm).trans
        (mul_le_mul' hμS le_rfl)
  have hζfin := partitionEntropyRate_ne_top_of_finite (μ := μ) (T := T) ζ
  have hcostfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hζfin, hcostfin⟩)
    (partitionEntropyRate_le_add_conditionalPartitionEntropy hT ha hζ)
  rw [ENNReal.toReal_add hζfin hcostfin] at h
  have herr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
  rw [ENNReal.toReal_ofReal (mul_nonneg hδ.le hc)] at herr
  linarith

private theorem measureEntropy_add_integral_le_log_two_add_pressure
    (hT : MeasurePreserving T μ μ) (hTc : Continuous T) (hφ : Continuous φ) :
    (measureEntropy μ T : EReal) + (∫ x, φ x ∂μ) ≤ Real.log 2 + topologicalPressure T φ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let φc : C(X, ℝ) := ⟨φ, hφ⟩
  have hnotbot : topologicalPressure T φ ≠ ⊥ := by
    apply topologicalPressure_ne_bot_of_abs_sub_le (ψ := (0 : X → ℝ)) (c := ‖φc‖)
    · intro x
      simpa only [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs, ContinuousMap.coe_mk, φc] using
        φc.norm_coe_le_norm x
    · rw [topologicalPressure_zero]
      exact (coverEntropy_nonneg T univ_nonempty).trans_lt' EReal.bot_lt_zero |>.ne'
  by_cases htop : topologicalPressure T φ = ⊤
  · rw [htop, EReal.coe_add_top]
    exact le_top
  let p := (topologicalPressure T φ).toReal
  have hp : topologicalPressure T φ = p := (EReal.coe_toReal htop hnotbot).symm
  let r := Real.log 2 + p - (∫ x, φ x ∂μ)
  have hlabel (m : ℕ) (a : X → Fin m) (ha : Measurable a) :
      (partitionEntropyRate μ T a).toReal ≤ r :=
    le_sub_iff_add_le.2 (partitionEntropyRate_toReal_add_integral_le_of_pressure_eq_coe
      hT hTc hφ hp ha)
  have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans (hlabel 1 (fun _ ↦ 0) measurable_const)
  have hH : measureEntropy μ T ≤ ENNReal.ofReal r := by
    rw [measureEntropy_eq_iSup_fin hT]
    refine iSup₂_le fun m a ↦ iSup_le fun ha ↦ ?_
    apply (ENNReal.toReal_le_toReal (partitionEntropyRate_ne_top_of_finite a)
      ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hr] using hlabel m a ha
  have hH' := (EReal.coe_ennreal_le_coe_iff_le_ofReal hr).2 hH
  calc
    _ ≤ (r : EReal) + (∫ x, φ x ∂μ) := add_le_add hH' le_rfl
    _ = _ := by rw [hp, ← EReal.coe_add, ← EReal.coe_add]; congr 1; dsimp only [r]; ring

/-- The lower bound in the pressure variational principle. For an invariant probability measure,
measure entropy plus the mean of a continuous potential is at most topological pressure. -/
theorem measureEntropy_add_integral_le_topologicalPressure
    (hT : MeasurePreserving T μ μ) (hTc : Continuous T) (hφ : Continuous φ) :
    (measureEntropy μ T : EReal) + (∫ x, φ x ∂μ) ≤ topologicalPressure T φ := by
  by_cases htop : topologicalPressure T φ = ⊤
  · rw [htop]
    exact le_top
  have hweak := measureEntropy_add_integral_le_log_two_add_pressure hT hTc hφ
  have hnotbot : topologicalPressure T φ ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.add_bot, le_bot_iff] at hweak
    exact (EReal.add_ne_bot_iff.2 ⟨by simp, EReal.coe_ne_bot _⟩) hweak
  have hH : measureEntropy μ T ≠ ∞ := by
    intro htop'
    rw [htop', EReal.coe_ennreal_top, EReal.top_add_coe] at hweak
    exact (EReal.add_ne_top (EReal.coe_ne_top _) htop) (top_le_iff.1 hweak)
  let p := (topologicalPressure T φ).toReal
  have hp : topologicalPressure T φ = p := (EReal.coe_toReal htop hnotbot).symm
  rw [hp, ← EReal.coe_ennreal_toReal hH, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hk (k : ℕ) (hk0 : k ≠ 0) :
      (measureEntropy μ T).toReal + (∫ x, φ x ∂μ) ≤ Real.log 2 / k + p := by
    have hcont : Continuous (birkhoffSum T φ k) :=
      continuous_finsetSum _ fun i _ ↦ hφ.comp (hTc.iterate i)
    have h := measureEntropy_add_integral_le_log_two_add_pressure
      (hT.iterate k) (hTc.iterate k) hcont
    have hPk : topologicalPressure T^[k] (birkhoffSum T φ k) =
        k * topologicalPressure T φ :=
      topologicalPressure_iterate_of_compactSpace hTc hk0 ⟨φ, hφ⟩
    rw [measureEntropy_iterate hT, hPk, hp,
      hT.integral_birkhoffSum hφ.integrable_of_compactSpace, nsmul_eq_mul] at h
    simp only [EReal.coe_ennreal_mul, ENNReal.toEReal_natCast,
      ← EReal.coe_ennreal_toReal hH] at h
    have hscaled : (k : ℝ) * (measureEntropy μ T).toReal + k * (∫ x, φ x ∂μ) ≤
        Real.log 2 + k * p := by
      exact_mod_cast h
    have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    calc
      _ ≤ (Real.log 2 + k * p) / k := (le_div_iff₀ hkpos).2 (by nlinarith only [hscaled])
      _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hkpos.ne']
  have hlim : Tendsto (fun k : ℕ ↦ Real.log 2 / k + p) atTop (𝓝 p) := by
    simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add_const p
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun k hk1 ↦ hk k (by omega)⟩)

/-- The lower bound in the pressure variational principle, for real values: if the topological
entropy is finite, the entropy of an invariant probability plus the mean of a continuous potential
is at most the topological pressure. -/
theorem toReal_measureEntropy_add_integral_le_toReal_topologicalPressure
    (hT : MeasurePreserving T μ μ) (hTc : Continuous T) (hfin : coverEntropy T univ < ⊤)
    (φ : C(X, ℝ)) :
    (measureEntropy μ T).toReal + (∫ x, φ x ∂μ) ≤ (topologicalPressure T φ).toReal := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have h := measureEntropy_add_integral_le_topologicalPressure hT hTc φ.continuous
  have hH : measureEntropy μ T ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe, top_le_iff,
      topologicalPressure_continuousMap_eq_top_iff] at h
    exact hfin.ne h
  rwa [← EReal.coe_ennreal_toReal hH, ← coe_toReal_topologicalPressure hfin φ, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h

end Compact

section Kernel

open ProbabilityTheory

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] {S : Type*} [MeasurableSpace S]
  {ρ : Measure S} [IsProbabilityMeasure ρ] {κ : Kernel S X} [IsMarkovKernel κ]

/-- With finite topological entropy, the real entropies of a kernel of invariant probabilities are
integrable. -/
private theorem integrable_toReal_measureEntropy_kernel (hT : Continuous T)
    (hfin : coverEntropy T univ < ⊤) (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    Integrable (fun s ↦ (measureEntropy (κ s) T).toReal) ρ := by
  have hne := measureEntropy_ne_top_of_coverEntropy_lt_top
    (measurePreserving_kernel_comp_of_ae hT.measurable hκ) hfin
  exact integrable_toReal_of_lintegral_ne_top (aemeasurable_measureEntropy_kernel hT.measurable hκ)
    (by rwa [← measureEntropy_kernel_comp hT.measurable hκ])

/-- With finite topological entropy, the real free energies `h_{κ s}(T) + ∫ φ dκ s` of a kernel of
invariant probabilities are integrable. -/
theorem integrable_toReal_measureEntropy_add_integral_kernel (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    Integrable (fun s ↦ (measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s) ρ :=
  (integrable_toReal_measureEntropy_kernel hT hfin hκ).fun_add
    (Measure.integrable_integral_bind κ.aemeasurable (φ.integrable _))

/-- With finite topological entropy, the real free energy of an average of invariant probabilities
is the average of their real free energies. -/
theorem toReal_measureEntropy_add_integral_kernel_comp (hT : Continuous T) (φ : C(X, ℝ))
    (hfin : coverEntropy T univ < ⊤) (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    (measureEntropy (κ ∘ₘ ρ) T).toReal + ∫ x, φ x ∂(κ ∘ₘ ρ) =
      ∫ s, ((measureEntropy (κ s) T).toReal + ∫ x, φ x ∂κ s) ∂ρ := by
  rw [integral_add (integrable_toReal_measureEntropy_kernel hT hfin hκ)
      (Measure.integrable_integral_bind κ.aemeasurable (φ.integrable _)),
    integral_toReal (aemeasurable_measureEntropy_kernel hT.measurable hκ),
    ← measureEntropy_kernel_comp hT.measurable hκ,
    Measure.integral_bind κ.aemeasurable (φ.integrable _)]
  filter_upwards [hκ] with s h
  exact (measureEntropy_ne_top_of_coverEntropy_lt_top h hfin).lt_top

end Kernel

end TauCeti
