/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential.APriori
public import TauCeti.Probability.Gibbs.Potential.NearestNeighbour
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Single-site laws

Let `Φ` be a potential on the configurations `I → E` with an a priori measure `ρ` on the spin
space `E`. The *single-site density* at the site `i` with boundary condition `ω`
(`TauCeti.Potential.singleSiteDensity`) is

`y ↦ exp (-H_{{i}}(y ω_{-i})) / Z_{{i}}(ω)`,

where `y ω_{-i}` is the configuration `Function.update ω i y`, and the *single-site law*
(`TauCeti.Potential.singleSiteLaw`) is the measure with this density with respect to `ρ`. It is
the law of the spin at `i` under the Gibbs distribution in `{i}`
(`TauCeti.Potential.map_eval_gibbsDistributionWith_singleton`), and a probability measure for an
admissible potential on countably many sites and a σ-finite nonzero a priori measure
(`TauCeti.Potential.map_gibbsKernelWith_singleton`).

For a nearest-neighbour potential (`TauCeti.Potential.IsNearestNeighbour`, defined in
`TauCeti.Probability.Gibbs.Potential.NearestNeighbour`), the single-site density at `i` depends
on the boundary condition only through the neighbours of `i`
(`TauCeti.Potential.singleSiteDensity_eq_of_eqOn_neighborSet`). This is the Markov property of
the single-site laws.

## Main definitions

* `TauCeti.Potential.singleSiteDensity`, `TauCeti.Potential.singleSiteLaw`.

## Main results

* `TauCeti.Potential.partitionFunctionWith_singleton`:
  `Z_{{i}}(ω) = ∫ exp (-H_{{i}}(y ω_{-i})) ρ(dy)`.
* `TauCeti.Potential.singleSiteLaw_eq_smul`: the single-site law is `Z_{{i}}(ω)⁻¹` times the
  Boltzmann weight times `ρ`.
* `TauCeti.Potential.isZeroOrProbabilityMeasure_singleSiteLaw`: the single-site law is zero
  or a probability measure.
* `TauCeti.Potential.measurable_singleSiteDensity`: for fixed boundary conditions the density
  is measurable in the spin if the singleton Hamiltonian is measurable.
* `TauCeti.Potential.IsAdmissible.sigmaFinite`: an a priori measure for which some potential on a
  nonempty countable set of sites is admissible is σ-finite.
* `TauCeti.Potential.gibbsDistributionWith_zero`: without a priori mass, the Gibbs distribution in
  a nonempty volume is zero.
* `TauCeti.Potential.IsAdmissible.measurable_uncurry_singleSiteDensity`,
  `TauCeti.Potential.IsAdmissible.stronglyMeasurable_integral_update_singleSiteLaw`: joint
  measurability of the density, and measurability of integrals over one spin in the boundary
  condition.
* `TauCeti.Potential.gibbsDistributionWith_singleton`: the Gibbs distribution in one site is the
  image of the single-site law, which depends measurably on the boundary condition
  (`TauCeti.Potential.IsAdmissible.measurable_gibbsDistributionWith_singleton`).
* `TauCeti.Potential.gibbsDistributionWith_bind_singleton`,
  `TauCeti.Potential.lintegral_lintegral_update_singleSiteLaw`,
  `TauCeti.Potential.integral_integral_update_singleSiteLaw`: resampling one spin of `Λ` leaves the
  Gibbs distribution in `Λ` invariant.
* `TauCeti.Potential.pow_smul_map_pi_le_gibbsDistributionWith` and
  `TauCeti.Potential.pow_card_mul_pi_le_gibbsDistributionWith_image`: if the single-site laws in
  `Λ` are at least `c • ρ`, the Gibbs distribution in `Λ` is at least `c ^ #Λ` times the
  product measure.
* `TauCeti.Potential.map_gibbsKernelWith_singleton`: the single-site marginal of the Gibbs
  kernel, and `TauCeti.Potential.gibbsKernelWith_singleton_apply_setOf_mem` its masses.
* `TauCeti.Potential.singleSiteDensity_eq_of_eqOn_neighborSet`: locality of the single-site
  density of a nearest-neighbour potential.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011), (2.8),
  p. 27, and (2.17), p. 30.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), Definition 2.1,
  pp. 55–56.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] (Φ : Potential I E) (ρ : Measure E)

/-- The partition function in a single site is the integral of the Boltzmann weight over the
spin at that site. -/
theorem partitionFunctionWith_singleton (i : I) (ω : I → E) :
    Φ.partitionFunctionWith ρ {i} ω =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i} (update ω i y))) ∂ρ := by
  rw [partitionFunctionWith_eq_lmarginal, lmarginal_singleton]

/-! ### Single-site laws -/

/-- The single-site density `y ↦ exp (-H_{{i}}(y ω_{-i})) / Z_{{i}}(ω)` of the spin at `i` with
respect to the a priori measure `ρ`, with boundary condition `ω`. -/
def singleSiteDensity (i : I) (ω : I → E) (y : E) : ℝ :=
  Real.exp (-Φ.hamiltonian {i} (update ω i y)) / (Φ.partitionFunctionWith ρ {i} ω).toReal

theorem singleSiteDensity_def (i : I) (ω : I → E) (y : E) :
    Φ.singleSiteDensity ρ i ω y =
      Real.exp (-Φ.hamiltonian {i} (update ω i y)) / (Φ.partitionFunctionWith ρ {i} ω).toReal := by
  rfl

theorem singleSiteDensity_nonneg (i : I) (ω : I → E) (y : E) :
    0 ≤ Φ.singleSiteDensity ρ i ω y :=
  div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- The single-site density is strictly positive when the partition function is finite and
nonzero. -/
theorem singleSiteDensity_pos {i : I} {ω : I → E} (y : E)
    (h₀ : Φ.partitionFunctionWith ρ {i} ω ≠ 0) (h : Φ.partitionFunctionWith ρ {i} ω ≠ ∞) :
    0 < Φ.singleSiteDensity ρ i ω y :=
  div_pos (Real.exp_pos _) (ENNReal.toReal_pos h₀ h)

/-- The single-site density at `i` depends on the boundary condition only off `i`. -/
theorem singleSiteDensity_congr (i : I) {ω η : I → E} (h : ∀ j, j ≠ i → ω j = η j) :
    Φ.singleSiteDensity ρ i ω = Φ.singleSiteDensity ρ i η := by
  have hu (y : E) : update ω i y = update η i y := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp only [update_of_ne hj, h j hj]
  funext y
  rw [singleSiteDensity_def, singleSiteDensity_def, hu,
    Φ.partitionFunctionWith_congr ρ (by simpa using h)]

/-- Updating the boundary spin at `i` leaves the single-site density at `i` unchanged. -/
@[simp]
theorem singleSiteDensity_update_self (i : I) (ω : I → E) (z : E) :
    Φ.singleSiteDensity ρ i (update ω i z) = Φ.singleSiteDensity ρ i ω :=
  Φ.singleSiteDensity_congr ρ i fun _ hj ↦ update_of_ne hj z ω

/-- The single-site law at `i` with boundary condition `ω`: the measure with density
`Φ.singleSiteDensity ρ i ω` with respect to `ρ`. -/
def singleSiteLaw (i : I) (ω : I → E) : Measure E :=
  ρ.withDensity fun y ↦ ENNReal.ofReal (Φ.singleSiteDensity ρ i ω y)

theorem singleSiteLaw_def (i : I) (ω : I → E) :
    Φ.singleSiteLaw ρ i ω = ρ.withDensity fun y ↦ ENNReal.ofReal (Φ.singleSiteDensity ρ i ω y) := by
  rfl

/-- The single-site law at `i` depends on the boundary condition only off `i`. -/
theorem singleSiteLaw_congr (i : I) {ω η : I → E} (h : ∀ j, j ≠ i → ω j = η j) :
    Φ.singleSiteLaw ρ i ω = Φ.singleSiteLaw ρ i η := by
  rw [singleSiteLaw_def, singleSiteLaw_def, Φ.singleSiteDensity_congr ρ i h]

/-- Updating the boundary spin at `i` leaves the single-site law at `i` unchanged. -/
@[simp]
theorem singleSiteLaw_update_self (i : I) (ω : I → E) (z : E) :
    Φ.singleSiteLaw ρ i (update ω i z) = Φ.singleSiteLaw ρ i ω :=
  Φ.singleSiteLaw_congr ρ i fun _ hj ↦ update_of_ne hj z ω

/-- The single-site law is the Boltzmann weight `exp (-H_{{i}}(y ω_{-i}))` times `ρ`, normalised
by the partition function. -/
theorem singleSiteLaw_eq_smul (i : I) (ω : I → E) :
    Φ.singleSiteLaw ρ i ω = (Φ.partitionFunctionWith ρ {i} ω)⁻¹ •
      ρ.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i} (update ω i y))) := by
  set Z := Φ.partitionFunctionWith ρ {i} ω with hZ
  ext A hA
  rw [singleSiteLaw_def, _root_.smul_apply, withDensity_apply _ hA, withDensity_apply _ hA,
    smul_eq_mul]
  rcases eq_or_ne Z ∞ with hZtop | hZtop
  · simp [singleSiteDensity_def, ← hZ, hZtop]
  rcases eq_or_ne Z 0 with hZ0 | hZ0
  · -- the Boltzmann weight integrates to `Z = 0`, so its integral over `A` vanishes too
    have h : ∫⁻ y in A, ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i} (update ω i y))) ∂ρ = 0 :=
      le_antisymm ((setLIntegral_le_lintegral _ _).trans
        (by rw [← partitionFunctionWith_singleton, ← hZ, hZ0])) bot_le
    simp [singleSiteDensity_def, ← hZ, hZ0, h]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0)]
  refine lintegral_congr fun y ↦ ?_
  rw [singleSiteDensity_def, ← hZ, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ0 hZtop),
    ENNReal.ofReal_toReal hZtop, div_eq_mul_inv, mul_comm]

/-- The single-site law is a probability measure when the partition function is finite and
nonzero. -/
theorem isProbabilityMeasure_singleSiteLaw {i : I} {ω : I → E}
    (h₀ : Φ.partitionFunctionWith ρ {i} ω ≠ 0) (h : Φ.partitionFunctionWith ρ {i} ω ≠ ∞) :
    IsProbabilityMeasure (Φ.singleSiteLaw ρ i ω) := by
  constructor
  rw [singleSiteLaw_eq_smul, _root_.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← partitionFunctionWith_singleton, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h₀ h

/-- **The Gibbs distribution in one site** is the image of the single-site law under
`y ↦ y ω_{-i}`. -/
theorem gibbsDistributionWith_singleton (i : I) (ω : I → E) :
    Φ.gibbsDistributionWith ρ {i} ω = (Φ.singleSiteLaw ρ i ω).map (update ω i) := by
  ext A hA
  have hA' : MeasurableSet (update ω i ⁻¹' A) := measurable_update ω hA
  rw [Measure.map_apply (measurable_update ω) hA, gibbsDistributionWith_apply _ _ _ _ hA,
    singleSiteLaw_eq_smul, _root_.smul_apply, smul_eq_mul, withDensity_apply _ hA',
    ← lintegral_indicator hA']
  congr 1
  -- The product integral is `lmarginal` by definition; expose it to use `lmarginal_singleton`.
  change lmarginal (fun _ ↦ ρ) {i} _ ω = _
  rw [lmarginal_singleton]
  exact lintegral_congr fun y ↦ (indicator_comp_right (update ω i)).symm

/-- **The single-site marginal.** The law of the spin at `i` under the Gibbs distribution in
`{i}` is the single-site law. -/
@[simp]
theorem map_eval_gibbsDistributionWith_singleton (i : I) (ω : I → E) :
    (Φ.gibbsDistributionWith ρ {i} ω).map (fun x ↦ x i) = Φ.singleSiteLaw ρ i ω := by
  have h : (fun x : I → E ↦ x i) ∘ update ω i = id := funext fun y ↦ by simp
  rw [gibbsDistributionWith_singleton, Measure.map_map (measurable_pi_apply i)
    (measurable_update ω), h, Measure.map_id]

/-- The single-site law is zero or a probability measure, as it is a Gibbs marginal. -/
instance isZeroOrProbabilityMeasure_singleSiteLaw (i : I) (ω : I → E) :
    IsZeroOrProbabilityMeasure (Φ.singleSiteLaw ρ i ω) := by
  rw [← map_eval_gibbsDistributionWith_singleton]
  infer_instance

section Kernel

variable [Countable I] [SigmaFinite ρ] {Φ ρ}
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- The mass that `γ_{{i}}(· | ω)` gives to the spin at `i` lying in a measurable set `A` is the
single-site law of `A`. -/
theorem gibbsKernelWith_singleton_apply_setOf_mem (hΦ : Φ.IsAdmissible ρ) (i : I)
    (ω : (⊤ : Subshift Γ I E)) {A : Set E} (hA : MeasurableSet A) :
    gibbsKernelWith Γ hΦ {i} ω {x | x.val i ∈ A} = Φ.singleSiteLaw ρ i ω.val A := by
  rw [← map_eval_gibbsDistributionWith_singleton, Measure.map_apply (measurable_pi_apply i) hA,
    ← gibbsKernelWith_apply_preimage Γ hΦ]
  -- `{x | x.val i ∈ A}` is the preimage of `A` under `x ↦ x.val i`, by definition.
  rfl

/-- **The single-site marginal of the Gibbs kernel.** For an admissible potential and a σ-finite
nonzero a priori measure, the law of the spin at `i` under `γ_{{i}}(· | ω)` is the single-site
law, a probability measure. -/
theorem map_gibbsKernelWith_singleton [NeZero ρ] (hΦ : Φ.IsAdmissible ρ) (i : I)
    (ω : (⊤ : Subshift Γ I E)) :
    (gibbsKernelWith Γ hΦ {i} ω).map (fun x ↦ x.val i) = Φ.singleSiteLaw ρ i ω.val ∧
      IsProbabilityMeasure (Φ.singleSiteLaw ρ i ω.val) := by
  refine ⟨?_, Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero _ _)
    (hΦ.partitionFunctionWith_ne_top _ _)⟩
  rw [← map_eval_gibbsDistributionWith_singleton, ← map_val_gibbsKernelWith,
    Measure.map_map (measurable_pi_apply i) measurable_subtypeVal]
  rfl

end Kernel

variable {Φ}

/-- **Locality of the single-site density.** The single-site density at `i` of a
nearest-neighbour potential depends on the boundary condition only through the neighbours of
`i`. -/
theorem singleSiteDensity_eq_of_eqOn_neighborSet {G : SimpleGraph I}
    (hΦ : Φ.IsNearestNeighbour G) (i : I) {ω η : I → E} (h : ∀ j, G.Adj i j → ω j = η j) :
    Φ.singleSiteDensity ρ i ω = Φ.singleSiteDensity ρ i η := by
  have hH (y : E) : Φ.hamiltonian {i} (update ω i y) = Φ.hamiltonian {i} (update η i y) := by
    refine hΦ.hamiltonian_eq (fun j hj ↦ ?_) fun k hk j hj ↦ ?_
    · rw [Finset.mem_singleton.mp hj, update_self, update_self]
    · rw [Finset.mem_singleton.mp hk] at hj
      rw [update_of_ne hj.ne', update_of_ne hj.ne', h j hj]
  funext y
  simp only [singleSiteDensity_def, partitionFunctionWith_singleton, hH]

/-- The single-site law at `i` of a nearest-neighbour potential depends on the boundary condition
only through the neighbours of `i`. -/
theorem singleSiteLaw_eq_of_eqOn_neighborSet {G : SimpleGraph I}
    (hΦ : Φ.IsNearestNeighbour G) (i : I) {ω η : I → E} (h : ∀ j, G.Adj i j → ω j = η j) :
    Φ.singleSiteLaw ρ i ω = Φ.singleSiteLaw ρ i η := by
  rw [singleSiteLaw_def, singleSiteLaw_def, singleSiteDensity_eq_of_eqOn_neighborSet ρ hΦ i h]

/-- For fixed boundary conditions the single-site density is measurable in the spin
whenever the singleton Hamiltonian is measurable. -/
theorem measurable_singleSiteDensity (Φ : Potential I E) (ρ : Measure E) {i : I}
    (h : Measurable (Φ.hamiltonian {i})) (ω : I → E) :
    Measurable (Φ.singleSiteDensity ρ i ω) := by
  rw [funext (Φ.singleSiteDensity_def ρ i ω)]
  exact (Real.measurable_exp.comp (h.comp (measurable_update ω)).neg).div_const _

/-! ### Joint measurability and lower bounds in finite volume -/

section FiniteVolume

variable {ρ}

/-- Without a priori mass, the Gibbs distribution in a nonempty volume is zero. -/
@[simp]
theorem gibbsDistributionWith_zero {Λ : Finset I} (hΛ : Λ.Nonempty) (ω : I → E) :
    Φ.gibbsDistributionWith 0 Λ ω = 0 := by
  obtain ⟨i, hi⟩ := hΛ
  rw [gibbsDistributionWith_def, Measure.pi_eq_zero_of_eq_zero (k := (⟨i, hi⟩ : Λ)) rfl,
    withDensity_zero_left, Measure.map_zero, smul_zero]

variable [Countable I]

/-- An a priori measure for which some potential on a nonempty countable set of sites is admissible
is σ-finite: the single-site partition function is the finite integral of a positive function. -/
theorem IsAdmissible.sigmaFinite (hΦ : Φ.IsAdmissible ρ) (i : I) : SigmaFinite ρ := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨y⟩⟩
  · rw [Measure.eq_zero_of_isEmpty ρ]
    infer_instance
  set w : E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i} (update (fun _ ↦ y) i z)))
  have hw : Measurable w :=
    (hΦ.measurable_ofReal_exp_neg_hamiltonian {i}).comp (measurable_update _)
  have : IsFiniteMeasure (ρ.withDensity w) := isFiniteMeasure_withDensity <| by
    rw [← partitionFunctionWith_singleton]
    exact hΦ.partitionFunctionWith_ne_top {i} _
  rw [← withDensity_inv_same (μ := ρ) hw
    (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    (ae_of_all _ fun z ↦ ENNReal.ofReal_ne_top)]
  exact SigmaFinite.withDensity_of_ne_top
    (ae_of_all _ fun z ↦ ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')

/-- The single-site density of an admissible potential is jointly measurable in the boundary
condition and the spin. -/
theorem IsAdmissible.measurable_uncurry_singleSiteDensity (hΦ : Φ.IsAdmissible ρ) (i : I) :
    Measurable (uncurry (Φ.singleSiteDensity ρ i)) := by
  have := hΦ.sigmaFinite i
  have hZ : Measurable (Φ.partitionFunctionWith ρ {i}) :=
    (hΦ.measurable_partitionFunctionWith {i}).mono (cylinderEvents_le_pi) le_rfl
  simp only [uncurry_def, singleSiteDensity_def]
  exact (Real.measurable_exp.comp
    ((hΦ.measurable_hamiltonian {i}).comp measurable_update').neg).div
      (hZ.comp measurable_fst).ennreal_toReal

/-- For an admissible potential, integrating a strongly measurable function of the configuration
over the spin at `i`, with respect to the single-site law, gives a strongly measurable function of
the boundary condition. -/
theorem IsAdmissible.stronglyMeasurable_integral_update_singleSiteLaw {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hΦ : Φ.IsAdmissible ρ) (i : I) {f : (I → E) → F}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun ω ↦ ∫ y, f (update ω i y) ∂Φ.singleSiteLaw ρ i ω := by
  have := hΦ.sigmaFinite i
  have h (ω : I → E) : ∫ y, f (update ω i y) ∂Φ.singleSiteLaw ρ i ω =
      ∫ y, Φ.singleSiteDensity ρ i ω y • f (update ω i y) ∂ρ := by
    rw [singleSiteLaw_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_singleSiteDensity Φ ρ (hΦ.measurable_hamiltonian {i}) ω).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Φ.singleSiteDensity_nonneg ρ i ω _)]
  simp_rw [h]
  exact StronglyMeasurable.integral_prod_right'
    ((hΦ.measurable_uncurry_singleSiteDensity i).stronglyMeasurable.smul
      (hf.comp_measurable measurable_update'))

/-- The single-site Gibbs distributions of an admissible potential depend measurably on the
boundary condition. -/
theorem IsAdmissible.measurable_gibbsDistributionWith_singleton (hΦ : Φ.IsAdmissible ρ) (i : I) :
    Measurable (Φ.gibbsDistributionWith ρ {i}) :=
  have := hΦ.sigmaFinite i
  Measure.measurable_of_measurable_coe _ fun _ hA ↦
    (measurable_gibbsDistributionWith_apply hΦ {i} hA).mono (cylinderEvents_le_pi) le_rfl

/-- **Resampling one spin.** For `i ∈ Λ`, the Gibbs distribution in `Λ` is the mixture of the
Gibbs distributions in `{i}` over its own configurations. -/
theorem gibbsDistributionWith_bind_singleton (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {i : I}
    (hi : i ∈ Λ) (ω : I → E) :
    (Φ.gibbsDistributionWith ρ Λ ω).bind (Φ.gibbsDistributionWith ρ {i}) =
      Φ.gibbsDistributionWith ρ Λ ω := by
  have := hΦ.sigmaFinite i
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [gibbsDistributionWith_zero ⟨i, hi⟩, Measure.bind_zero_left]
  ext A hA
  rw [Measure.bind_apply hA (hΦ.measurable_gibbsDistributionWith_singleton i).aemeasurable]
  exact lintegral_gibbsDistributionWith_gibbsDistributionWith ρ hΦ
    (Finset.singleton_subset_iff.2 hi) ω hA

/-- Resampling the spin at `i ∈ Λ` from its single-site law does not change the lower integral of a
function against the Gibbs distribution in `Λ`. -/
theorem lintegral_lintegral_update_singleSiteLaw (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {i : I}
    (hi : i ∈ Λ) (ω : I → E) {f : (I → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (update x i y) ∂Φ.singleSiteLaw ρ i x ∂Φ.gibbsDistributionWith ρ Λ ω =
      ∫⁻ x, f x ∂Φ.gibbsDistributionWith ρ Λ ω := by
  conv_rhs => rw [← gibbsDistributionWith_bind_singleton hΦ hi ω, Measure.lintegral_bind
    (hΦ.measurable_gibbsDistributionWith_singleton i).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun x ↦ by
    rw [gibbsDistributionWith_singleton, lintegral_map hf (measurable_update x)]

/-- Resampling the spin at `i ∈ Λ` from its single-site law does not change the integral of a
strongly measurable integrable function against the Gibbs distribution in `Λ`. -/
theorem integral_integral_update_singleSiteLaw {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {i : I} (hi : i ∈ Λ) (ω : I → E)
    {f : (I → E) → F} (hf : StronglyMeasurable f)
    (hint : Integrable f (Φ.gibbsDistributionWith ρ Λ ω)) :
    ∫ x, ∫ y, f (update x i y) ∂Φ.singleSiteLaw ρ i x ∂Φ.gibbsDistributionWith ρ Λ ω =
      ∫ x, f x ∂Φ.gibbsDistributionWith ρ Λ ω := by
  have hb := gibbsDistributionWith_bind_singleton hΦ hi ω
  conv_rhs => rw [← hb, Measure.integral_bind
    (hΦ.measurable_gibbsDistributionWith_singleton i).aemeasurable (by rwa [hb])]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [gibbsDistributionWith_singleton,
      integral_map (measurable_update x).aemeasurable hf.aestronglyMeasurable])

/-- If the single-site laws at the sites of `Λ` are at least `c • ρ` for every boundary condition,
then under the Gibbs distribution in `Λ` the integral of `f` is at least `c ^ #s` times that of its
marginal over the spins in `s ⊆ Λ`. -/
private theorem pow_mul_lintegral_lmarginal_le (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {c : ℝ≥0∞}
    (hc : ∀ i ∈ Λ, ∀ x, c • ρ ≤ Φ.singleSiteLaw ρ i x) (ω : I → E) {f : (I → E) → ℝ≥0∞}
    (hf : Measurable f) {s : Finset I} (hs : s ⊆ Λ) :
    c ^ s.card * ∫⁻ x, (∫⋯∫⁻_s, f ∂fun _ ↦ ρ) x ∂Φ.gibbsDistributionWith ρ Λ ω ≤
      ∫⁻ x, f x ∂Φ.gibbsDistributionWith ρ Λ ω := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have := hΦ.sigmaFinite i
    have hg : Measurable (∫⋯∫⁻_s, f ∂fun _ ↦ ρ) := hf.lmarginal _
    have hi : i ∈ Λ := hs (Finset.mem_insert_self i s)
    refine le_trans ?_ (ih ((Finset.subset_insert i s).trans hs))
    rw [Finset.card_insert_of_notMem his, pow_succ, mul_assoc]
    gcongr
    refine (lintegral_const_mul_le _ _).trans ?_
    rw [← lintegral_lintegral_update_singleSiteLaw hΦ hi ω hg]
    refine lintegral_mono fun x ↦ ?_
    rw [lmarginal_insert _ hf his, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' (hc i hi x) le_rfl

/-- **A product lower bound for the Gibbs distributions.** Let `Φ` be an admissible potential. If
the single-site laws at the sites of `Λ` are at least `c • ρ` for every boundary condition, then
the Gibbs distribution in `Λ` is at least `c ^ #Λ` times the image of `ρ^Λ` under
`ζ ↦ ζ ω_{Λᶜ}`. -/
theorem pow_smul_map_pi_le_gibbsDistributionWith (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I}
    {c : ℝ≥0∞} (hc : ∀ i ∈ Λ, ∀ x, c • ρ ≤ Φ.singleSiteLaw ρ i x) (ω : I → E) :
    c ^ Λ.card • (Measure.pi fun _ : Λ ↦ ρ).map (updateFinset ω Λ) ≤
      Φ.gibbsDistributionWith ρ Λ ω := by
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ
  · rw [Finset.card_empty, pow_zero, one_smul, gibbsDistributionWith_empty, Measure.pi_of_empty]
    exact ((Measure.map_dirac' measurable_updateFinset _).trans (by rw [updateFinset_empty])).le
  obtain ⟨i, hi⟩ := hΛ
  have := hΦ.sigmaFinite i
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [Measure.pi_eq_zero_of_eq_zero (k := (⟨i, hi⟩ : Λ)) rfl, Measure.map_zero,
      smul_zero]
    exact Measure.zero_le _
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hf : Measurable (A.indicator (1 : (I → E) → ℝ≥0∞)) := measurable_one.indicator hA
  have h := pow_mul_lintegral_lmarginal_le hΦ hc ω hf Finset.Subset.rfl
  -- under the Gibbs distribution in `Λ` the marginal over `Λ` is constant
  have hconst : ∫⁻ x, (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) x ∂Φ.gibbsDistributionWith ρ Λ ω =
      (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) ω := by
    have hu (ζ : Λ → E) : (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) (updateFinset ω Λ ζ) =
        (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) ω :=
      lmarginal_congr _ _ fun j hj ↦ updateFinset_apply_of_notMem hj
    have hw : Measurable fun ζ : Λ → E ↦
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ))) :=
      (hΦ.measurable_ofReal_exp_neg_hamiltonian Λ).comp measurable_updateFinset
    rw [lintegral_gibbsDistributionWith ρ hΦ Λ ω (hf.lmarginal _)]
    simp_rw [hu]
    rw [lintegral_mul_const _ hw, ← partitionFunctionWith_def, ← mul_assoc,
      ENNReal.inv_mul_cancel (hΦ.partitionFunctionWith_ne_zero Λ ω)
        (hΦ.partitionFunctionWith_ne_top Λ ω), one_mul]
  rw [hconst, lintegral_indicator_one hA] at h
  rwa [_root_.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA,
    lintegral_map hf measurable_updateFinset]

/-- **A product lower bound for the spins at finitely many sites.** Let `Φ` be an admissible
potential and let `nb : κ → I` enumerate finitely many sites without repetition. If the single-site
laws at these sites are at least `c • ρ` for every boundary condition, then the Gibbs distribution
in the set of these sites gives the spins there a joint law of at least `c ^ #κ • ρ^κ`. The set `A`
need not be measurable. -/
theorem pow_card_mul_pi_le_gibbsDistributionWith_image {κ : Type*} [Fintype κ]
    (hΦ : Φ.IsAdmissible ρ) {nb : κ → I} (hnb : Injective nb) {c : ℝ≥0∞}
    (hc : ∀ k x, c • ρ ≤ Φ.singleSiteLaw ρ (nb k) x) (ω : I → E) (A : Set (κ → E)) :
    c ^ Fintype.card κ * (Measure.pi fun _ : κ ↦ ρ) A ≤
      Φ.gibbsDistributionWith ρ (Finset.univ.image nb) ω {x | (fun k ↦ x (nb k)) ∈ A} := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨k₀⟩⟩
  · -- without sites `A` is empty or the whole space, and both sides are point masses
    rw [Fintype.card_eq_zero, pow_zero, one_mul, Measure.pi_of_empty, Finset.univ_eq_empty,
      Finset.image_empty, gibbsDistributionWith_empty]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · simp [hA.eq_univ]
  have := hΦ.sigmaFinite (nb k₀)
  set Λ : Finset I := Finset.univ.image nb
  have hmem (k : κ) : nb k ∈ Λ := Finset.mem_image_of_mem nb (Finset.mem_univ k)
  let e : κ ≃ Λ := Equiv.ofBijective (fun k ↦ ⟨nb k, hmem k⟩)
    ⟨fun _ _ h ↦ hnb (Subtype.ext_iff.1 h), fun ⟨i, hi⟩ ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      exact ⟨k, rfl⟩⟩
  have h := pow_smul_map_pi_le_gibbsDistributionWith hΦ (Λ := Λ) (c := c)
    (fun i hi x ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      exact hc k x) ω {x | (fun k ↦ x (nb k)) ∈ A}
  rw [_root_.smul_apply, smul_eq_mul, Finset.card_image_of_injective _ hnb, Finset.card_univ] at h
  refine le_trans ?_ h
  gcongr
  refine le_of_eq_of_le ?_ (Measure.le_map_apply measurable_updateFinset.aemeasurable _)
  rw [← (measurePreserving_piCongrLeft (fun _ : Λ ↦ ρ) e).symm.measure_preimage_equiv A]
  congr 1
  ext ζ
  simp only [mem_preimage, mem_ofPred_eq, updateFinset_apply_of_mem (hmem _)]
  -- the inverse of `piCongrLeft` is, by definition, the composition with `e`
  rfl

end FiniteVolume

end TauCeti.Potential
