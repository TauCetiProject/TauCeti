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
import TauCeti.Dynamics.HardSphere.Configurations.Integral
import TauCeti.Dynamics.HardSphere.Configurations.Measure
public import TauCeti.MeasureTheory.Measure.Sigma
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.MeasureTheory.MeasurableSpace.Sigma
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Moments.IntegrableExpMul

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
over the number of particles (`TauCeti.HardSphere.lintegral_grandCanonical`). The number of
particles has the generating function `r ↦ 𝒵 (r μ) / 𝒵 (μ)`, so all its moments are finite.

The position space is a pseudometric space with a σ-finite measure, and the velocity space any
measurable space with a σ-finite measure. The density `f` is almost everywhere measurable. The
results on probabilities and integrals also need that `X` is second countable with measurable open
sets, so that the hard-core set is measurable. The formulas for the number of particles hold for
every `f` and without σ-finiteness.

## Main definitions

* `TauCeti.HardSphere.partitionFunction ε μ f`: the partition function `𝒵`.
* `TauCeti.HardSphere.grandCanonicalDensity ε μ f N`: the density
  `μ ^ N ∏ᵢ f (zᵢ) / 𝒵` on the hard-core set, without the factor `1 / N!`.
* `TauCeti.HardSphere.grandCanonical ε μ f`: the grand canonical measure on `Σ N, Fin N → X × V`.

## Main results

* `TauCeti.HardSphere.one_add_le_partitionFunction`, `TauCeti.HardSphere.partitionFunction_le_exp`:
  the bounds for the partition function. It is nonincreasing in the diameter
  (`TauCeti.HardSphere.antitone_partitionFunction`), and the upper bound is its value for `ε ≤ 0`
  (`TauCeti.HardSphere.partitionFunction_of_nonpos`).
* `TauCeti.HardSphere.isProbabilityMeasure_grandCanonical`: the ensemble is a probability measure.
* `TauCeti.HardSphere.measurePreserving_relabel_grandCanonical`: it is exchangeable.
* `TauCeti.HardSphere.grandCanonical_image_sigmaMk`,
  `TauCeti.HardSphere.grandCanonical_preimage_fst`: the mass of the event of `N` particles in a set,
  and of `N` particles in all.
* `TauCeti.HardSphere.integrable_fst_pow_grandCanonical`: all moments of the number of particles are
  finite.
* `TauCeti.HardSphere.grandCanonical_eq_dirac`: for `μ ∫ f = 0` there are no particles. For `μ = 0`
  this holds for every `f` (`TauCeti.HardSphere.grandCanonical_zero_activity`).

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

namespace TauCeti.HardSphere

open _root_.HardSphere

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

/-- The terms with at most one particle of the partition function feel no exclusion: their sum is
`1 + μ ∫ f`. -/
theorem sum_range_two_partitionFunction (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    ∑ N ∈ Finset.range 2, (μ : ℝ≥0∞) ^ N / N ! * ∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i) =
      1 + μ * ∫⁻ z, f z := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, setLIntegral_hardCoreSet_zero,
    setLIntegral_hardCoreSet_one]
  simp

/-- The partition function is at least `1 + μ ∫ f`, the sum of its terms with `N ≤ 1`. -/
theorem one_add_le_partitionFunction (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    1 + μ * ∫⁻ z, f z ≤ partitionFunction ε μ f := by
  rw [partitionFunction_def, ← sum_range_two_partitionFunction ε]
  exact sum_le_tsum _

/-- The partition function is not `0`. -/
@[simp]
theorem partitionFunction_ne_zero (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) :
    partitionFunction ε μ f ≠ 0 :=
  (zero_lt_one.trans_le (le_self_add.trans (one_add_le_partitionFunction ε μ f))).ne'

/-- **No activity.** For `μ = 0` the partition function is `1`, for every `f`. -/
@[simp]
theorem partitionFunction_zero_activity (ε : ℝ) (f : X × V → ℝ≥0∞) :
    partitionFunction ε 0 f = 1 := by
  rw [partitionFunction_def, tsum_eq_single 0 fun N hN ↦ by simp [hN],
    setLIntegral_hardCoreSet_zero]
  simp

section SigmaFinite

variable [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)]

/-- **The partition function of the ideal gas** is `exp (μ ∫ f)`, for a density `f` with a finite
integral and `ε ≤ 0`. -/
theorem partitionFunction_of_nonpos (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (hε : ε ≤ 0)
    (μ : ℝ≥0) :
    partitionFunction ε μ f = ENNReal.ofReal (Real.exp (μ * (∫⁻ z, f z).toReal)) := by
  rw [partitionFunction_def, ← ENNReal.tsum_ofReal_pow_div_factorial (by positivity)]
  refine tsum_congr fun N ↦ ?_
  rw [setLIntegral_hardCoreSet_prod_of_nonpos hf hε, ENNReal.ofReal_mul μ.coe_nonneg,
    ENNReal.ofReal_toReal hfi, ENNReal.ofReal_coe_nnreal, mul_pow, ENNReal.mul_div_right_comm]

/-- The partition function is at most `exp (μ ∫ f)`, its value for the ideal gas, for a density `f`
with a finite integral. -/
theorem partitionFunction_le_exp (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (ε : ℝ) (μ : ℝ≥0) :
    partitionFunction ε μ f ≤ ENNReal.ofReal (Real.exp (μ * (∫⁻ z, f z).toReal)) := by
  exact (antitone_partitionFunction μ f (min_le_left ε 0)).trans_eq
    (partitionFunction_of_nonpos hf hfi (min_le_right ε 0) μ)

/-- The partition function is finite for a density `f` with a finite integral. -/
theorem partitionFunction_ne_top (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (ε : ℝ) (μ : ℝ≥0) :
    partitionFunction ε μ f ≠ ∞ :=
  ((partitionFunction_le_exp hf hfi ε μ).trans_lt ENNReal.ofReal_lt_top).ne

/-- For `μ ∫ f = 0` the partition function is `1`, for an almost everywhere measurable `f`. For
`μ = 0` no measurability is needed (`TauCeti.HardSphere.partitionFunction_zero_activity`). -/
theorem partitionFunction_eq_one (hf : AEMeasurable f) (h : μ * ∫⁻ z, f z = 0) (ε : ℝ) :
    partitionFunction ε μ f = 1 := by
  rcases mul_eq_zero.1 h with hμ | hf0
  · rw [ENNReal.coe_eq_zero.1 hμ, partitionFunction_zero_activity]
  · refine le_antisymm ?_ (le_self_add.trans (one_add_le_partitionFunction ε μ f))
    simpa [hf0] using partitionFunction_le_exp hf (by simp [hf0]) ε μ

end SigmaFinite

/-! ### The density -/

/-- The density vanishes off the hard-core set. -/
@[simp]
theorem grandCanonicalDensity_of_notMem {N : ℕ} {Z : Fin N → X × V} (hZ : Z ∉ hardCoreSet ε N) :
    grandCanonicalDensity ε μ f N Z = 0 := by
  rw [grandCanonicalDensity_def, indicator_of_notMem hZ, ENNReal.zero_div]

/-- The density does not depend on the labels of the particles. -/
@[simp]
theorem grandCanonicalDensity_comp_perm (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (Z : Fin N → X × V) :
    grandCanonicalDensity ε μ f N (Z ∘ σ) = grandCanonicalDensity ε μ f N Z := by
  have hZ := comp_mem_hardCoreSet_iff (ε := ε) σ Z
  by_cases h : Z ∈ hardCoreSet ε N
  · simp only [grandCanonicalDensity_def, indicator_of_mem h, indicator_of_mem (hZ.2 h), comp_apply,
      Equiv.prod_comp σ fun i ↦ f (Z i)]
  · rw [grandCanonicalDensity_of_notMem h, grandCanonicalDensity_of_notMem (mt hZ.1 h)]

/-- The density is measurable for a measurable one-particle density. -/
@[fun_prop]
theorem measurable_grandCanonicalDensity [SecondCountableTopology X] [OpensMeasurableSpace X]
    (hf : Measurable f) (ε : ℝ) (μ : ℝ≥0) (N : ℕ) :
    Measurable (grandCanonicalDensity ε μ f N) := by
  simp only [funext (grandCanonicalDensity_def ε μ f N)]
  exact ((by fun_prop : Measurable fun Z : Fin N → X × V ↦
    (μ : ℝ≥0∞) ^ N * ∏ i, f (Z i)).indicator (measurableSet_hardCoreSet ε N)).div_const _

/-- The density is almost everywhere measurable for an almost everywhere measurable one-particle
density. -/
theorem aemeasurable_grandCanonicalDensity [SecondCountableTopology X] [OpensMeasurableSpace X]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)] (hf : AEMeasurable f)
    (ε : ℝ) (μ : ℝ≥0) (N : ℕ) : AEMeasurable (grandCanonicalDensity ε μ f N) := by
  have hprod : AEMeasurable (fun Z : Fin N → X × V ↦ ∏ i, f (Z i)) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦
      hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  simp only [funext (grandCanonicalDensity_def ε μ f N)]
  exact ((hprod.const_mul _).indicator (measurableSet_hardCoreSet ε N)).div_const _

/-! ### The measure -/

/-- The restriction of the grand canonical measure to the configurations of `N` particles. -/
theorem comap_sigmaMk_grandCanonical (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (N : ℕ) :
    (grandCanonical ε μ f).comap (Sigma.mk N) =
      volume.withDensity fun Z ↦ grandCanonicalDensity ε μ f N Z / N ! := by
  rw [grandCanonical_def, TauCeti.comap_sigmaMk_sum_map]

/-- If the partition function is infinite, then the grand canonical measure is `0`. -/
theorem grandCanonical_eq_zero (h : partitionFunction ε μ f = ∞) : grandCanonical ε μ f = 0 := by
  rw [grandCanonical_def, Measure.sum_eq_zero]
  intro N
  have h0 : (fun Z : Fin N → X × V ↦ grandCanonicalDensity ε μ f N Z / N !) = 0 := by
    ext Z
    simp [grandCanonicalDensity_def, h]
  rw [h0, withDensity_zero, Measure.map_zero]

/-- If the partition function is `1` and the densities with at least one particle vanish almost
everywhere, then the grand canonical measure is the Dirac measure at the vacuum. -/
private theorem grandCanonical_eq_dirac_of_ae_eq_zero (hZ : partitionFunction ε μ f = 1)
    (h : ∀ N ≠ 0, grandCanonicalDensity ε μ f N =ᵐ[volume] 0) :
    grandCanonical ε μ f = Measure.dirac ⟨0, Fin.elim0⟩ := by
  have h₁ : (fun Z : Fin 0 → X × V ↦ grandCanonicalDensity ε μ f 0 Z / 0 !) = 1 := by
    ext Z
    simp [grandCanonicalDensity_def, hardCoreSet_eq_univ_of_le_one, hZ]
  have h₀ {N : ℕ} (hN : N ≠ 0) : (volume : Measure (Fin N → X × V)).withDensity
      (fun Z ↦ grandCanonicalDensity ε μ f N Z / N !) = 0 := by
    rw [← withDensity_zero]
    refine withDensity_congr_ae ?_
    filter_upwards [h N hN] with Z hZ
    simp [hZ]
  ext s hs
  rw [grandCanonical_def, Measure.sum_apply _ hs, tsum_eq_single 0 fun N hN ↦ by simp [h₀ hN], h₁,
    withDensity_one, Measure.volume_pi_eq_dirac Fin.elim0,
    Measure.map_dirac' (TauCeti.measurable_sigmaMk 0)]

/-- **The vacuum at zero activity.** For `μ = 0` the grand canonical measure is the Dirac measure at
the configuration without particles, for every `f`. -/
@[simp]
theorem grandCanonical_zero_activity (ε : ℝ) (f : X × V → ℝ≥0∞) :
    grandCanonical ε 0 f = Measure.dirac ⟨0, Fin.elim0⟩ :=
  grandCanonical_eq_dirac_of_ae_eq_zero (partitionFunction_zero_activity ε f) fun N hN ↦
    .of_forall fun Z ↦ by simp [grandCanonicalDensity_def, hN]

/-- **The vacuum.** For `μ ∫ f = 0` the grand canonical measure is the Dirac measure at the
configuration without particles, for an almost everywhere measurable `f`. For `μ = 0` no
measurability is needed (`TauCeti.HardSphere.grandCanonical_zero_activity`). -/
theorem grandCanonical_eq_dirac [SigmaFinite (volume : Measure X)]
    [SigmaFinite (volume : Measure V)] (hf : AEMeasurable f) (h : μ * ∫⁻ z, f z = 0) (ε : ℝ) :
    grandCanonical ε μ f = Measure.dirac ⟨0, Fin.elim0⟩ := by
  rcases mul_eq_zero.1 h with hμ | hf0
  · rw [ENNReal.coe_eq_zero.1 hμ, grandCanonical_zero_activity]
  · refine grandCanonical_eq_dirac_of_ae_eq_zero (partitionFunction_eq_one hf h ε) fun N hN ↦ ?_
    have : NeZero N := ⟨hN⟩
    filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ volume) 0).ae
      ((lintegral_eq_zero_iff' hf).1 hf0)] with Z hZ
    have h0 : ∏ i, f (Z i) = 0 := Finset.prod_eq_zero (Finset.mem_univ 0) hZ
    simp [grandCanonicalDensity_def, h0]

/-- The mass of the event that there are `N` particles and their configuration is in the measurable
set `A`. It is a probability when the partition function is finite and all the hard-core sets are
measurable, as in `TauCeti.HardSphere.isProbabilityMeasure_grandCanonical_of_ne_top`. -/
theorem grandCanonical_image_sigmaMk (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) {N : ℕ}
    {A : Set (Fin N → X × V)} (hA : MeasurableSet A) :
    grandCanonical ε μ f (Sigma.mk N '' A) =
      (N ! : ℝ≥0∞)⁻¹ * ∫⁻ Z in A, grandCanonicalDensity ε μ f N Z := by
  rw [← (TauCeti.measurableEmbedding_sigmaMk N).comap_apply, comap_sigmaMk_grandCanonical,
    withDensity_apply _ hA, ← lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]
  simp only [div_eq_mul_inv, mul_comm]

/-- **Exchangeability.** Relabelling the particles, by a permutation for each number of particles,
preserves the grand canonical measure. -/
theorem measurePreserving_relabel_grandCanonical [SigmaFinite (volume : Measure X)]
    [SigmaFinite (volume : Measure V)] (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞)
    (σ : ∀ N, Equiv.Perm (Fin N)) :
    MeasurePreserving (Sigma.map id fun N (Z : Fin N → X × V) ↦ Z ∘ σ N)
      (grandCanonical ε μ f) (grandCanonical ε μ f) := by
  refine TauCeti.measurePreserving_sigmaMap_iff.2 fun N ↦ ?_
  rw [comap_sigmaMk_grandCanonical, volume_pi]
  exact TauCeti.measurePreserving_comp_perm_withDensity_pi fun Z ↦ by
    rw [grandCanonicalDensity_comp_perm]

/-! ### The number of particles -/

/-- The mass of the event that there are `N` particles, if the closed hard-core set of `N` particles
is measurable. No measurability of `f` is needed. -/
theorem grandCanonical_preimage_fst_of_measurableSet (μ : ℝ≥0) (f : X × V → ℝ≥0∞) {N : ℕ}
    (hD : MeasurableSet (hardCoreSet ε N : Set (Fin N → X × V))) :
    grandCanonical ε μ f (Sigma.fst ⁻¹' {N}) =
      (μ : ℝ≥0∞) ^ N / N ! * (∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i)) / partitionFunction ε μ f := by
  rw [← range_sigmaMk, ← image_univ, grandCanonical_image_sigmaMk ε μ f .univ,
    Measure.restrict_univ]
  simp only [grandCanonicalDensity_def, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (partitionFunction_ne_zero ε μ f)),
    lintegral_indicator hD, lintegral_const_mul' _ _ (by simp)]
  ring

section Measurable

variable [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- The mass of the event that there are `N` particles, for every `f`. It is a probability when the
partition function is finite. -/
theorem grandCanonical_preimage_fst (ε : ℝ) (μ : ℝ≥0) (f : X × V → ℝ≥0∞) (N : ℕ) :
    grandCanonical ε μ f (Sigma.fst ⁻¹' {N}) =
      (μ : ℝ≥0∞) ^ N / N ! * (∫⁻ Z in hardCoreSet ε N, ∏ i, f (Z i)) / partitionFunction ε μ f :=
  grandCanonical_preimage_fst_of_measurableSet μ f (measurableSet_hardCoreSet ε N)

/-- The generating function of the number of particles at `r` is the quotient of the partition
functions at the activities `r μ` and `μ`. -/
theorem lintegral_pow_fst_grandCanonical (ε : ℝ) (μ r : ℝ≥0) (f : X × V → ℝ≥0∞) :
    ∫⁻ p, (r : ℝ≥0∞) ^ p.1 ∂grandCanonical ε μ f =
      partitionFunction ε (r * μ) f / partitionFunction ε μ f := by
  rw [← lintegral_map (f := fun N : ℕ ↦ (r : ℝ≥0∞) ^ N) .of_discrete TauCeti.measurable_sigmaFst,
    lintegral_countable', partitionFunction_def ε (r * μ), div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun N ↦ ?_
  rw [Measure.map_apply TauCeti.measurable_sigmaFst (measurableSet_singleton N),
    grandCanonical_preimage_fst, ENNReal.coe_mul, mul_pow]
  simp only [div_eq_mul_inv]
  ring

/-- The grand canonical measure is a probability measure if the partition function is finite. -/
theorem isProbabilityMeasure_grandCanonical_of_ne_top (h : partitionFunction ε μ f ≠ ∞) :
    IsProbabilityMeasure (grandCanonical ε μ f) := by
  refine ⟨?_⟩
  have h₁ := lintegral_pow_fst_grandCanonical ε μ 1 f
  simp only [ENNReal.coe_one, one_pow, lintegral_one, one_mul] at h₁
  rw [h₁, ENNReal.div_self (partitionFunction_ne_zero ε μ f) h]

variable [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure V)]

/-- **The grand canonical measure is a probability measure** for a density `f` with a finite
integral. -/
theorem isProbabilityMeasure_grandCanonical (hf : AEMeasurable f) (hfi : ∫⁻ z, f z ≠ ∞) (ε : ℝ)
    (μ : ℝ≥0) : IsProbabilityMeasure (grandCanonical ε μ f) :=
  isProbabilityMeasure_grandCanonical_of_ne_top (partitionFunction_ne_top hf hfi ε μ)

/-- Integrals against the grand canonical measure as series over the number of particles, for every
nonnegative function `F`. -/
theorem lintegral_grandCanonical (hf : AEMeasurable f) (ε : ℝ) (μ : ℝ≥0)
    (F : (Σ N : ℕ, Fin N → X × V) → ℝ≥0∞) :
    ∫⁻ p, F p ∂grandCanonical ε μ f = (∑' N : ℕ, (μ : ℝ≥0∞) ^ N / N ! *
      ∫⁻ Z in hardCoreSet ε N, (∏ i, f (Z i)) * F ⟨N, Z⟩) / partitionFunction ε μ f := by
  by_cases hZ : partitionFunction ε μ f = ∞
  · rw [grandCanonical_eq_zero hZ, hZ, lintegral_zero_measure, ENNReal.div_top]
  have := isProbabilityMeasure_grandCanonical_of_ne_top hZ
  rw [← (grandCanonical ε μ f).sum_map_sigmaMk_comap, lintegral_sum_measure, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun N ↦ ?_
  have hW : AEMeasurable fun Z : Fin N → X × V ↦ grandCanonicalDensity ε μ f N Z / N ! :=
    (aemeasurable_grandCanonicalDensity hf ε μ N).div_const _
  -- The component has finite mass, so its density is finite almost everywhere.
  have hfin : ∀ᵐ Z : Fin N → X × V, grandCanonicalDensity ε μ f N Z / N ! < ∞ := by
    refine ae_lt_top' hW ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← comap_sigmaMk_grandCanonical,
      (TauCeti.measurableEmbedding_sigmaMk N).comap_apply]
    exact measure_ne_top _ _
  rw [(TauCeti.measurableEmbedding_sigmaMk N).lintegral_map, comap_sigmaMk_grandCanonical,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hW hfin,
    ← lintegral_indicator (measurableSet_hardCoreSet ε N), mul_right_comm,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp)
      (by simp [Nat.factorial_ne_zero])) (ENNReal.inv_ne_top.2 (partitionFunction_ne_zero ε μ f)))]
  refine lintegral_congr fun Z ↦ ?_
  by_cases hZ : Z ∈ hardCoreSet ε N
  · simp only [Pi.mul_apply, grandCanonicalDensity_def, indicator_of_mem hZ, div_eq_mul_inv]
    ring
  · simp [grandCanonicalDensity_of_notMem hZ, indicator_of_notMem hZ]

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
  obtain ⟨r, hr1⟩ : ∃ r : ℝ≥0, (r : ℝ) = Real.exp 1 :=
    ⟨(Real.exp 1).toNNReal, Real.coe_toNNReal _ (Real.exp_pos 1).le⟩
  have hm {g : ℕ → ℝ} : Measurable fun p : (Σ N : ℕ, Fin N → X × V) ↦ g p.1 :=
    Measurable.of_discrete.comp TauCeti.measurable_sigmaFst
  have hr : Integrable (fun p ↦ (r : ℝ) ^ p.1) (grandCanonical ε μ f) := by
    refine ⟨(hm (g := fun N ↦ (r : ℝ) ^ N)).aestronglyMeasurable, ?_⟩
    have h (p : Σ N : ℕ, Fin N → X × V) : ‖(r : ℝ) ^ p.1‖ₑ = (r : ℝ≥0∞) ^ p.1 := by
      rw [eNorm_pow, Real.eNorm_eq_ofReal r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    simp only [HasFiniteIntegral, h, lintegral_pow_fst_grandCanonical]
    exact ENNReal.div_lt_top (partitionFunction_ne_top hf hfi ε _)
      (partitionFunction_ne_zero ε μ f)
  by_contra h
  refine TauCeti.not_integrable_exp_mul_of_not_integrable_pow k
    (.of_forall fun p ↦ p.1.cast_nonneg) h one_pos (hr.congr (.of_forall fun p ↦ ?_))
  simp only [hr1, Real.exp_one_pow, one_mul]

end Measurable

end TauCeti.HardSphere
