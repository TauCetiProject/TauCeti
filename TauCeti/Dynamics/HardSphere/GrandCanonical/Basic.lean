/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Dynamics.HardSphere.Configurations
import TauCeti.Dynamics.HardSphere.Configurations.Measure
public import TauCeti.MeasureTheory.Measure.Sigma
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The grand canonical ensemble of hard spheres

Hard spheres of diameter `ε` with positions in `X` and velocities in `V` have the one-particle
density `f : X × V → [0, ∞]` and the activity `μ ≥ 0`. In the grand canonical ensemble the number
`N` of particles is random. The configuration space is the disjoint union of the spaces
`Fin N → X × V`, and the ensemble has on the summand with `N` particles the density

`(μ ^ N / (N! 𝒵)) ∏ᵢ f (zᵢ)` on the closed hard-core set `HardSphere.hardCoreSet ε N`,

and `0` off it. The normalising constant `𝒵 = ∑_N (μ ^ N / N!) ∫ ∏ᵢ f (zᵢ)`, with the integral over
the hard-core set, is the partition function.

The bounds `1 + μ ∫ f ≤ 𝒵 ≤ exp (μ ∫ f)` hold for every diameter, so for `∫ f < ∞` the ensemble is a
probability measure, also in infinite volume. For `𝒵 = ∞` it is `0`. Integrals against it are series
over the number of particles (`HardSphere.lintegral_grandCanonical`). The number of particles has
the generating function `r ↦ 𝒵 (r μ) / 𝒵 (μ)`, so all its moments are finite.

The position space is a pseudometric space with a σ-finite measure, and the velocity space any
measurable space with a σ-finite measure. The density `f` is almost everywhere measurable, except in
the definitions and the results that hold for every `f`.

## Main definitions

* `HardSphere.partitionFunction ε μ f`: the partition function `𝒵`.
* `HardSphere.grandCanonicalDensity ε μ f N`: the density
  `μ ^ N ∏ᵢ f (zᵢ) / 𝒵` on the hard-core set, without the factor `1 / N!`.
* `HardSphere.grandCanonical ε μ f`: the grand canonical measure on `Σ N, Fin N → X × V`.

## Main results

* `HardSphere.one_add_le_partitionFunction`, `HardSphere.partitionFunction_le_exp`: the bounds for
  the partition function. It is nonincreasing in the diameter
  (`HardSphere.antitone_partitionFunction`).
* `HardSphere.isProbabilityMeasure_grandCanonical`: the ensemble is a probability measure.
* `HardSphere.measurePreserving_relabel_grandCanonical`: it is exchangeable.
* `HardSphere.grandCanonical_image_sigmaMk`, `HardSphere.grandCanonical_preimage_fst`: the
  probability of `N` particles in a set, and the law of the number of particles.
* `HardSphere.integrable_fst_pow_grandCanonical`: all moments of the number of particles are finite.
* `HardSphere.grandCanonical_eq_dirac`: for `μ ∫ f = 0` there are no particles. For `μ = 0` this
  holds for every `f` (`HardSphere.grandCanonical_zero_activity`).

## References

* T. Bodineau, I. Gallagher, L. Saint-Raymond and S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. of Math. **198** (2023);
  arXiv:2008.10403v2, (1.1.5) and (1.1.6).
* Y. Deng, Z. Hani and X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, arXiv:2408.07818, Definition 1.3.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal Nat

namespace HardSphere

variable {X V : Type*} [PseudoMetricSpace X] [MeasureSpace X] [MeasureSpace V] {ε : ℝ} {μ : ℝ≥0}
  {f : X × V → ℝ≥0∞}

/-- The grand canonical partition function `∑_N (μ ^ N / N!) ∫ ∏ᵢ f (zᵢ)` of hard spheres of
diameter `ε` with the activity `μ` and the one-particle density `f`; the integral is over the closed
hard-core set. -/
def partitionFunction (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' N : ℕ, (μ : ℝ≥0∞) ^ N / N ! * ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i)

/-- The defining formula of `partitionFunction`. -/
theorem partitionFunction_def (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) : partitionFunction ε μ f =
    ∑' N : ℕ, (μ : ℝ≥0∞) ^ N / N ! * ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i) := (rfl)

/-- The density `μ ^ N ∏ᵢ f (zᵢ) / 𝒵` of `N` particles on the closed hard-core set, and `0` off it.
The grand canonical measure has the density `grandCanonicalDensity ε μ f N / N!` on the
configurations of `N` particles. -/
def grandCanonicalDensity (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (N : ℕ) (Z : Fin N → X × V) :
    ℝ≥0∞ :=
  (hardCoreSet ε N).indicator (fun Z ↦ (μ : ℝ≥0∞) ^ N * ∏ i, f (Z i)) Z / partitionFunction ε μ f

/-- The defining formula of `grandCanonicalDensity`. -/
theorem grandCanonicalDensity_def (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (N : ℕ)
    (Z : Fin N → X × V) : grandCanonicalDensity ε μ f N Z =
      (hardCoreSet ε N).indicator (fun Z ↦ (μ : ℝ≥0∞) ^ N * ∏ i, f (Z i)) Z /
        partitionFunction ε μ f := (rfl)

/-- The grand canonical measure on the disjoint union of the spaces `Fin N → X × V`, with the
density `grandCanonicalDensity ε μ f N / N!` on the summand with `N` particles. -/
def grandCanonical (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) : Measure (Σ N : ℕ, Fin N → X × V) :=
  Measure.sum fun N : ℕ ↦ (volume.withDensity fun Z ↦
    grandCanonicalDensity ε μ f N Z / N !).map (Sigma.mk N)

/-- The defining formula of `grandCanonical`. -/
theorem grandCanonical_def (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) : grandCanonical ε μ f =
    Measure.sum fun N : ℕ ↦ (volume.withDensity fun Z ↦
      grandCanonicalDensity ε μ f N Z / N !).map (Sigma.mk N) := (rfl)

/-! ### The partition function -/

/-- The partition function is nonincreasing in the diameter. -/
theorem antitone_partitionFunction (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    Antitone fun ε ↦ partitionFunction ε μ f := by
  intro ε ε' h
  simp only [partitionFunction_def]
  refine tsum_le_tsum fun N ↦ mul_le_mul_right (lintegral_mono_set fun Z hZ ↦ ?_) _
  exact mem_hardCoreSet_iff.2 ((mem_hardCoreSet_iff.1 hZ).mono fun _ _ hij ↦ h.trans hij)

/-- The terms `N ≤ 1` of the partition function feel no exclusion. -/
theorem one_add_le_partitionFunction (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    1 + μ * ∫⁻ z, f z ≤ partitionFunction ε μ f := by
  rw [partitionFunction_def]
  refine le_of_eq_of_le ?_ (sum_le_tsum (Finset.range 2))
  have h₁ : ∫⁻ Z : Fin 1 → X × V, f (Z 0) = ∫⁻ z, f z :=
    (volume_preserving_funUnique (Fin 1) (X × V)).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) f
  have h₀ : volume (univ : Set (Fin 0 → X × V)) = 1 := by
    rw [Measure.volume_pi_eq_dirac Fin.elim0, measure_univ]
  simp [Finset.sum_range_succ, hardCoreSet_eq_univ_of_le_one, h₀, h₁]

/-- The partition function is not `0`. -/
theorem partitionFunction_ne_zero (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    partitionFunction ε μ f ≠ 0 :=
  (zero_lt_one.trans_le (le_self_add.trans (one_add_le_partitionFunction ε μ f))).ne'

/-- **No activity.** For `μ = 0` the partition function is `1`, for every `f`. -/
@[simp]
theorem partitionFunction_zero_activity (ε : ℝ) (f : X × V → ℝ≥0∞) :
    partitionFunction ε 0 f = 1 := by
  rw [partitionFunction_def, tsum_eq_single 0 fun N hN ↦ by simp [hN]]
  simp [hardCoreSet_eq_univ_of_le_one, Measure.volume_pi_eq_dirac Fin.elim0]

variable [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)]

/-- The integral of the product density `∏ᵢ f (zᵢ)` over the hard-core set is at most
`(∫ f) ^ N`. -/
theorem setLIntegral_hardCoreSet_prod_le (hf : AEMeasurable f) (ε : ℝ) (N : ℕ) :
    ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i) ≤ (∫⁻ z, f z) ^ N := by
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [volume_pi, TauCeti.lintegral_fintype_prod_eq_prod₀ _ fun _ ↦ hf]
  simp

/-- The partition function is at most `exp (μ ∫ f)`, its value for the ideal gas, for a density `f`
with a finite integral. -/
theorem partitionFunction_le_exp (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (ε : ℝ) (μ : ℝ≥0) :
    partitionFunction ε μ f ≤ ENNReal.ofReal (Real.exp (μ * (∫⁻ z, f z).toReal)) := by
  rw [partitionFunction_def, ← ENNReal.tsum_ofReal_pow_div_factorial (by positivity)]
  gcongr with N
  rw [ENNReal.ofReal_mul μ.coe_nonneg, ENNReal.ofReal_toReal hfi, ENNReal.ofReal_coe_nnreal,
    mul_pow, ENNReal.mul_div_right_comm]
  gcongr
  exact setLIntegral_hardCoreSet_prod_le hf ε N

/-- The partition function is finite for a density `f` with a finite integral. -/
theorem partitionFunction_ne_top (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (ε : ℝ) (μ : ℝ≥0) :
    partitionFunction ε μ f ≠ ∞ :=
  ((partitionFunction_le_exp hf hfi ε μ).trans_lt ENNReal.ofReal_lt_top).ne

/-- For `μ ∫ f = 0` the partition function is `1`, for an almost everywhere measurable `f`. For
`μ = 0` no measurability is needed (`HardSphere.partitionFunction_zero_activity`). -/
theorem partitionFunction_eq_one (hf : AEMeasurable f) (h : μ * ∫⁻ z, f z = 0) (ε : ℝ) :
    partitionFunction ε μ f = 1 := by
  refine le_antisymm ?_ (le_self_add.trans (one_add_le_partitionFunction ε μ f))
  rw [partitionFunction_def, ← Nat.cast_one, ← tsum_ite_eq 0 fun _ ↦ ((1 : ℕ) : ℝ≥0∞)]
  refine tsum_le_tsum fun N ↦ ?_
  calc (μ : ℝ≥0∞) ^ N / N ! * ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i)
      ≤ (μ : ℝ≥0∞) ^ N / N ! * (∫⁻ z, f z) ^ N := by
        gcongr
        exact setLIntegral_hardCoreSet_prod_le hf ε N
    _ = (μ * ∫⁻ z, f z) ^ N / N ! := by rw [mul_pow, ENNReal.mul_div_right_comm]
    _ ≤ _ := by
        rw [h]
        rcases N.eq_zero_or_pos with rfl | hN
        · simp
        · simp [hN.ne']

/-! ### The measure -/

omit [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] in
/-- The restriction of the grand canonical measure to the configurations of `N` particles. -/
theorem comap_sigmaMk_grandCanonical (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (N : ℕ) :
    (grandCanonical ε μ f).comap (Sigma.mk N) =
      volume.withDensity fun Z ↦ grandCanonicalDensity ε μ f N Z / N ! := by
  rw [grandCanonical_def, TauCeti.comap_sigmaMk_sum_map]

omit [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] in
/-- If the partition function is infinite, then the grand canonical measure is `0`. -/
theorem grandCanonical_eq_zero (h : partitionFunction ε μ f = ∞) : grandCanonical ε μ f = 0 := by
  rw [grandCanonical_def, Measure.sum_eq_zero]
  intro N
  have h0 : (fun Z : Fin N → X × V ↦ grandCanonicalDensity ε μ f N Z / N !) = 0 := by
    ext Z
    simp [grandCanonicalDensity_def, h]
  rw [h0, withDensity_zero, Measure.map_zero]

omit [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] in
/-- **The vacuum at zero activity.** For `μ = 0` the grand canonical measure is the Dirac measure at
the configuration without particles, for every `f`. -/
@[simp]
theorem grandCanonical_zero_activity (ε : ℝ) (f : X × V → ℝ≥0∞) :
    grandCanonical ε 0 f = Measure.dirac ⟨0, Fin.elim0⟩ := by
  have h₁ : (fun Z : Fin 0 → X × V ↦ grandCanonicalDensity ε 0 f 0 Z / 0 !) = 1 := by
    ext Z
    simp [grandCanonicalDensity_def, hardCoreSet_eq_univ_of_le_one]
  have h₀ {N : ℕ} (hN : N ≠ 0) :
      (fun Z : Fin N → X × V ↦ grandCanonicalDensity ε 0 f N Z / N !) = 0 := by
    ext Z
    simp [grandCanonicalDensity_def, hN]
  ext s hs
  rw [grandCanonical_def, Measure.sum_apply _ hs, tsum_eq_single 0 fun N hN ↦ by simp [h₀ hN], h₁,
    withDensity_one, Measure.volume_pi_eq_dirac Fin.elim0,
    Measure.map_dirac' (TauCeti.measurable_sigmaMk 0)]

omit [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] in
/-- The probability that there are `N` particles and their configuration is in the measurable set
`A`. -/
theorem grandCanonical_image_sigmaMk (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) {N : ℕ}
    {A : Set (Fin N → X × V)} (hA : MeasurableSet A) :
    grandCanonical ε μ f (Sigma.mk N '' A) =
      (N ! : ℝ≥0∞)⁻¹ * ∫⁻ Z in A, grandCanonicalDensity ε μ f N Z := by
  rw [← (TauCeti.measurableEmbedding_sigmaMk N).comap_apply, comap_sigmaMk_grandCanonical,
    withDensity_apply _ hA, ← lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]
  simp only [div_eq_mul_inv, mul_comm]

/-- **Exchangeability.** Relabelling the particles, by a permutation for each number of particles,
preserves the grand canonical measure. -/
theorem measurePreserving_relabel_grandCanonical (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞)
    (σ : ∀ N, Equiv.Perm (Fin N)) :
    MeasurePreserving (Sigma.map id fun N (Z : Fin N → X × V) ↦ Z ∘ σ N)
      (grandCanonical ε μ f) (grandCanonical ε μ f) := by
  refine TauCeti.measurePreserving_sigmaMap_iff.2 fun N ↦ ?_
  rw [comap_sigmaMk_grandCanonical, volume_pi]
  refine TauCeti.measurePreserving_comp_perm_withDensity_pi fun Z ↦ ?_
  have hZ := comp_mem_hardCoreSet_iff (ε := ε) (σ N) Z
  have hprod := Equiv.prod_comp (σ N) fun i ↦ f (Z i)
  by_cases h : Z ∈ hardCoreSet ε N
  · simp only [grandCanonicalDensity_def, indicator_of_mem h, indicator_of_mem (hZ.2 h), comp_apply,
      hprod]
  · simp only [grandCanonicalDensity_def, indicator_of_notMem h, indicator_of_notMem (mt hZ.1 h)]

section Integral

variable [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- Integrals against the grand canonical measure as series over the number of particles. -/
theorem lintegral_grandCanonical (hf : AEMeasurable f) (ε : ℝ) (μ : ℝ≥0)
    {F : (Σ N : ℕ, Fin N → X × V) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂grandCanonical ε μ f = (∑' N : ℕ, (μ : ℝ≥0∞) ^ N / N ! *
      ∫⁻ Z in hardCoreSet ε N, (∏ i, f (Z i)) * F ⟨N, Z⟩) / partitionFunction ε μ f := by
  rw [grandCanonical_def, lintegral_sum_measure, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun N ↦ ?_
  have hD := measurableSet_hardCoreSet (X := X) (V := V) ε N
  have hprod : AEMeasurable (fun Z : Fin N → X × V ↦ ∏ i, f (Z i)) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦
      hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hW : AEMeasurable fun Z : Fin N → X × V ↦ grandCanonicalDensity ε μ f N Z / N ! :=
    (((hprod.const_mul _).indicator hD).div_const _).div_const _
  have hFN : Measurable fun Z : Fin N → X × V ↦ F ⟨N, Z⟩ :=
    hF.comp (TauCeti.measurable_sigmaMk N)
  rw [lintegral_map hF (TauCeti.measurable_sigmaMk N),
    lintegral_withDensity_eq_lintegral_mul₀ hW hFN.aemeasurable, ← lintegral_indicator hD,
    mul_right_comm, ← lintegral_const_mul'' _
      ((hprod.fun_mul hFN.aemeasurable).indicator hD)]
  refine lintegral_congr fun Z ↦ ?_
  by_cases hZ : Z ∈ hardCoreSet ε N
  · simp only [Pi.mul_apply, grandCanonicalDensity_def, indicator_of_mem hZ, div_eq_mul_inv]
    ring
  · simp [grandCanonicalDensity_def, indicator_of_notMem hZ]

/-- The grand canonical measure is a probability measure if the partition function is finite. -/
theorem isProbabilityMeasure_grandCanonical_of_ne_top (hf : AEMeasurable f)
    (h : partitionFunction ε μ f ≠ ∞) : IsProbabilityMeasure (grandCanonical ε μ f) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_grandCanonical hf ε μ measurable_const]
  simp only [mul_one, ← partitionFunction_def]
  exact ENNReal.div_self (partitionFunction_ne_zero ε μ f) h

/-- **The grand canonical measure is a probability measure** for a density `f` with a finite
integral. -/
theorem isProbabilityMeasure_grandCanonical (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (ε : ℝ)
    (μ : ℝ≥0) : IsProbabilityMeasure (grandCanonical ε μ f) :=
  isProbabilityMeasure_grandCanonical_of_ne_top hf (partitionFunction_ne_top hf hfi ε μ)

/-! ### The number of particles -/

/-- The probability that there are `N` particles. -/
theorem grandCanonical_preimage_fst (hf : AEMeasurable f) (ε : ℝ) (μ : ℝ≥0) (N : ℕ) :
    grandCanonical ε μ f (Sigma.fst ⁻¹' {N}) =
      (μ : ℝ≥0∞) ^ N / N ! * (∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i)) / partitionFunction ε μ f := by
  have hm : MeasurableSet (Sigma.fst ⁻¹' {N} : Set (Σ N : ℕ, Fin N → X × V)) :=
    TauCeti.measurableSet_preimage_sigmaFst
  rw [← lintegral_indicator_one hm, lintegral_grandCanonical hf ε μ (measurable_one.indicator hm),
    tsum_eq_single N fun M hM ↦ by simp [hM]]
  simp

/-- The generating function of the number of particles at `r` is the quotient of the partition
functions at the activities `r μ` and `μ`. -/
theorem lintegral_pow_fst_grandCanonical (hf : AEMeasurable f) (ε : ℝ) (μ r : ℝ≥0) :
    ∫⁻ p, (r : ℝ≥0∞) ^ p.1 ∂grandCanonical ε μ f =
      partitionFunction ε (r * μ) f / partitionFunction ε μ f := by
  rw [lintegral_grandCanonical hf ε μ (F := fun p ↦ (r : ℝ≥0∞) ^ p.1)
      ((Measurable.of_discrete (f := fun N : ℕ ↦ (r : ℝ≥0∞) ^ N)).comp
        TauCeti.measurable_sigmaFst),
    partitionFunction_def ε (r * μ)]
  congr 1
  refine tsum_congr fun N ↦ ?_
  simp only
  rw [lintegral_mul_const' _ _ (by simp), ENNReal.coe_mul, mul_pow]
  simp only [div_eq_mul_inv]
  ring

/-- **The vacuum.** For `μ ∫ f = 0` the grand canonical measure is the Dirac measure at the
configuration without particles, for an almost everywhere measurable `f`. For `μ = 0` no
measurability is needed (`HardSphere.grandCanonical_zero_activity`). -/
theorem grandCanonical_eq_dirac (hf : AEMeasurable f) (h : μ * ∫⁻ z, f z = 0) (ε : ℝ) :
    grandCanonical ε μ f = Measure.dirac ⟨0, Fin.elim0⟩ := by
  have hZ := partitionFunction_eq_one hf h ε
  have := isProbabilityMeasure_grandCanonical_of_ne_top hf (hZ.trans_ne ENNReal.one_ne_top)
  have h0 : (Sigma.fst ⁻¹' {0} : Set (Σ N : ℕ, Fin N → X × V)) = {⟨0, Fin.elim0⟩} := by
    ext ⟨N, Z⟩
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨?_, fun h ↦ congrArg Sigma.fst h⟩
    rintro rfl
    exact congrArg _ (Subsingleton.elim _ _)
  have h1 : grandCanonical ε μ f {⟨0, Fin.elim0⟩} = 1 := by
    rw [← h0, grandCanonical_preimage_fst hf, hZ]
    simp [hardCoreSet_eq_univ_of_le_one, Measure.volume_pi_eq_dirac Fin.elim0]
  have hm : MeasurableSet ({⟨0, Fin.elim0⟩} : Set (Σ N : ℕ, Fin N → X × V)) :=
    h0 ▸ TauCeti.measurableSet_preimage_sigmaFst
  have hae : ∀ᵐ p ∂grandCanonical ε μ f, p = ⟨0, Fin.elim0⟩ :=
    (prob_compl_eq_zero_iff hm).2 h1
  rw [← Measure.map_id (μ := grandCanonical ε μ f), Measure.map_congr (f := id) hae,
    Measure.map_const, measure_univ, one_smul]

/-- **All moments of the number of particles are finite.** If `μ ∫ f` is infinite, then the grand
canonical measure is `0`. -/
theorem integrable_fst_pow_grandCanonical (hf : AEMeasurable f) (ε : ℝ) (μ : ℝ≥0) (k : ℕ) :
    Integrable (fun p ↦ (p.1 : ℝ) ^ k) (grandCanonical ε μ f) := by
  by_cases h0 : μ * ∫⁻ z, f z = 0
  · rw [grandCanonical_eq_dirac hf h0]
    exact integrable_dirac' (Measurable.of_discrete.comp (g := fun N : ℕ ↦ (N : ℝ) ^ k)
      TauCeti.measurable_sigmaFst).stronglyMeasurable (by simp)
  by_cases hfi : ∫⁻ z, f z = ∞
  · rw [grandCanonical_eq_zero (top_le_iff.1 (le_trans ?_ (one_add_le_partitionFunction ε μ f)))]
    · exact integrable_zero_measure
    · rw [hfi, ENNReal.mul_top (left_ne_zero_of_mul h0), add_top]
  let r : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  have hm {g : ℕ → ℝ} : Measurable fun p : (Σ N : ℕ, Fin N → X × V) ↦ g p.1 :=
    Measurable.of_discrete.comp TauCeti.measurable_sigmaFst
  have hr : Integrable (fun p ↦ (r : ℝ) ^ p.1) (grandCanonical ε μ f) := by
    refine ⟨(hm (g := fun N ↦ (r : ℝ) ^ N)).aestronglyMeasurable, ?_⟩
    have h (p : Σ N : ℕ, Fin N → X × V) : ‖(r : ℝ) ^ p.1‖ₑ = (r : ℝ≥0∞) ^ p.1 := by
      rw [eNorm_pow, Real.eNorm_eq_ofReal r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    simp only [HasFiniteIntegral, h, lintegral_pow_fst_grandCanonical hf]
    exact ENNReal.div_lt_top (partitionFunction_ne_top hf hfi ε _)
      (partitionFunction_ne_zero ε μ f)
  refine (hr.const_mul (k ! : ℝ)).mono' (hm (g := fun N ↦ (N : ℝ) ^ k)).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := Real.pow_div_factorial_le_exp (p.1 : ℝ) p.1.cast_nonneg k
  rw [div_le_iff₀' (by positivity)] at this
  rwa [← mul_one (p.1 : ℝ), Real.exp_natCast_mul, mul_one] at this

end Integral

end HardSphere
