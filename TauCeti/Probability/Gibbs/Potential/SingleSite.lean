/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Update
public import TauCeti.Probability.Gibbs.Potential.APriori
public import TauCeti.Probability.Gibbs.Potential.NearestNeighbour
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Measurability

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
* `TauCeti.Potential.IsAdmissible.measurable_uncurry_singleSiteDensity`,
  `TauCeti.Potential.IsAdmissible.stronglyMeasurable_integral_update_singleSiteLaw`: joint
  measurability of the density, and measurability of integrals over one spin in the boundary
  condition.
* `TauCeti.Potential.gibbsDistributionWith_singleton`: the Gibbs distribution in one site is the
  image of the single-site law under the spin update.
* `TauCeti.Potential.lintegral_lintegral_update_singleSiteLaw`,
  `TauCeti.Potential.integral_integral_update_singleSiteLaw`: for an admissible potential on a
  countable set of sites, resampling one spin of `Λ` leaves the Gibbs distribution in `Λ` invariant.
* `TauCeti.Potential.pow_smul_map_pi_le_gibbsDistributionWith` and
  `TauCeti.Potential.pow_card_mul_pi_le_gibbsDistributionWith_image`: under the same assumptions,
  if the single-site laws in `Λ` dominate `c • ρ` almost everywhere under the Gibbs distribution
  in `Λ`, that distribution dominates `c ^ #Λ` times the product measure on the spins in `Λ`
  with the boundary fixed.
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

/-- For a nearest-neighbour potential, the single-site law at a site of an independent set `Λ`
does not depend on the spins in `Λ`. -/
theorem singleSiteLaw_updateFinset_of_isIndepSet {G : SimpleGraph I} {Λ : Finset I}
    (hnn : Φ.IsNearestNeighbour G)
    (hΛ : G.IsIndepSet (Λ : Set I)) {i : I} (hi : i ∈ Λ) (ω : I → E) (ζ : Λ → E) :
    Φ.singleSiteLaw ρ i (updateFinset ω Λ ζ) = Φ.singleSiteLaw ρ i ω :=
  singleSiteLaw_eq_of_eqOn_neighborSet ρ hnn i fun _ hj ↦
    hΛ.eqOn_updateFinset_neighborSet hi ω ζ hj

/-- For fixed boundary conditions the single-site density is measurable in the spin
whenever the singleton Hamiltonian is measurable. -/
theorem measurable_singleSiteDensity (Φ : Potential I E) (ρ : Measure E) {i : I}
    (h : Measurable (Φ.hamiltonian {i})) (ω : I → E) :
    Measurable (Φ.singleSiteDensity ρ i ω) := by
  rw [funext (Φ.singleSiteDensity_def ρ i ω)]
  exact (Real.measurable_exp.comp (h.comp (measurable_update ω)).neg).div_const _

/-! ### Joint measurability and lower bounds in finite volume

Throughout this section the set of sites is countable and the potential is admissible
for the a priori measure `ρ`. -/

section FiniteVolume

variable {ρ}

variable [Countable I]

/-- The a priori measure is absolutely continuous with respect to every single-site law
of an admissible potential. -/
theorem IsAdmissible.absolutelyContinuous_singleSiteLaw (hΦ : Φ.IsAdmissible ρ)
    (i : I) (ω : I → E) : ρ ≪ Φ.singleSiteLaw ρ i ω := by
  have := hΦ.sigmaFinite i
  rcases eq_zero_or_neZero ρ with rfl | _
  · exact Measure.AbsolutelyContinuous.zero _
  rw [singleSiteLaw_def]
  exact withDensity_absolutelyContinuous'
    (measurable_singleSiteDensity Φ ρ (hΦ.measurable_hamiltonian {i}) ω).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.2 (Φ.singleSiteDensity_pos ρ y
      (hΦ.partitionFunctionWith_ne_zero _ _) (hΦ.partitionFunctionWith_ne_top _ _))).ne')

/-- A property holding almost surely under a Gibbs measure persists after replacing the spin
at a fixed site by almost any spin under the a priori measure. -/
theorem ae_ae_update_of_isGibbs [SigmaFinite ρ] [NeZero ρ]
    (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E] {hΦ : Φ.IsAdmissible ρ}
    {μ : Measure (⊤ : Subshift Γ I E)} (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (i : I) {p : (I → E) → Prop} (hp : ∀ᵐ ω ∂μ, p ω.val) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂ρ, p (update ω.val i y) := by
  filter_upwards [ae_ae_gibbsDistributionWith_of_isGibbs Γ hμ {i} hp] with ω hω
  rw [gibbsDistributionWith_singleton] at hω
  exact (hΦ.absolutelyContinuous_singleSiteLaw i ω.val).ae_le
    (ae_of_ae_map (measurable_update ω.val).aemeasurable hω)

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
  have hm := hf.integral_measure.comp_measurable (hΦ.measurable_gibbsDistributionWith {i})
  simpa only [Function.comp_def, gibbsDistributionWith_singleton,
    integral_map (measurable_update _).aemeasurable hf.aestronglyMeasurable] using hm

/-- If a function is a.e. strongly measurable after resampling a spin, its single-site
mean is a.e. strongly measurable under the original boundary law. -/
theorem IsAdmissible.aestronglyMeasurable_integral_update_singleSiteLaw {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hΦ : Φ.IsAdmissible ρ) (i : I)
    {ν : Measure (I → E)} {f : (I → E) → F}
    (hf : AEStronglyMeasurable f (ν.bind (Φ.gibbsDistributionWith ρ {i}))) :
    AEStronglyMeasurable (fun ω ↦ ∫ y, f (update ω i y) ∂Φ.singleSiteLaw ρ i ω) ν := by
  refine ⟨_, hΦ.stronglyMeasurable_integral_update_singleSiteLaw i hf.stronglyMeasurable_mk, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_bind
    (hΦ.measurable_gibbsDistributionWith {i}).aemeasurable hf.ae_eq_mk] with ω hω
  rw [gibbsDistributionWith_singleton] at hω
  exact integral_congr_ae (ae_of_ae_map (measurable_update ω).aemeasurable hω)

/-- Resampling the spin at `i ∈ Λ` from its single-site law does not change the lower integral of a
nonnegative extended-real function measurable almost everywhere under the Gibbs distribution
in `Λ`. -/
theorem lintegral_lintegral_update_singleSiteLaw (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {i : I}
    (hi : i ∈ Λ) (ω : I → E) {f : (I → E) → ℝ≥0∞}
    (hf : AEMeasurable f (Φ.gibbsDistributionWith ρ Λ ω)) :
    ∫⁻ x, ∫⁻ y, f (update x i y) ∂Φ.singleSiteLaw ρ i x ∂Φ.gibbsDistributionWith ρ Λ ω =
      ∫⁻ x, f x ∂Φ.gibbsDistributionWith ρ Λ ω := by
  have hb := gibbsDistributionWith_bind hΦ (Finset.singleton_subset_iff.2 hi) ω
  have hm := hΦ.measurable_gibbsDistributionWith {i}
  rw [funext (Φ.gibbsDistributionWith_singleton ρ i)] at hb hm
  conv_rhs => rw [← hb]
  exact (Measure.lintegral_bind_map hm.aemeasurable
    (ae_of_all _ fun x ↦ (measurable_update x).aemeasurable) (by rwa [hb])).symm

/-- Resampling the spin at `i ∈ Λ` from its single-site law does not change the integral of a
Bochner integrable function against the Gibbs distribution in `Λ`. -/
theorem integral_integral_update_singleSiteLaw {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {i : I} (hi : i ∈ Λ) (ω : I → E)
    {f : (I → E) → F} (hf : Integrable f (Φ.gibbsDistributionWith ρ Λ ω)) :
    ∫ x, ∫ y, f (update x i y) ∂Φ.singleSiteLaw ρ i x ∂Φ.gibbsDistributionWith ρ Λ ω =
      ∫ x, f x ∂Φ.gibbsDistributionWith ρ Λ ω := by
  have hb := gibbsDistributionWith_bind hΦ (Finset.singleton_subset_iff.2 hi) ω
  have hm := hΦ.measurable_gibbsDistributionWith {i}
  rw [funext (Φ.gibbsDistributionWith_singleton ρ i)] at hb hm
  conv_rhs => rw [← hb]
  exact (Measure.integral_bind_map hm.aemeasurable
    (ae_of_all _ fun x ↦ (measurable_update x).aemeasurable) (by rwa [hb])).symm

/-- If the single-site laws in `Λ` are at least `c • ρ` a.e. under the Gibbs law in `Λ`,
then for measurable nonnegative extended-real `f`, its integral under the Gibbs distribution
in `Λ` is at least `c ^ #s` times that of its marginal over the spins in `s ⊆ Λ`. -/
private theorem pow_mul_lintegral_lmarginal_le (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I} {c : ℝ≥0∞}
    (ω : I → E)
    (hc : ∀ i ∈ Λ, ∀ᵐ x ∂Φ.gibbsDistributionWith ρ Λ ω, c • ρ ≤ Φ.singleSiteLaw ρ i x)
    {f : (I → E) → ℝ≥0∞}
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
    rw [← lintegral_lintegral_update_singleSiteLaw hΦ hi ω hg.aemeasurable]
    refine lintegral_mono_ae ((hc i hi).mono fun x hx ↦ ?_)
    rw [lmarginal_insert _ hf his, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hx le_rfl

/-- **A product lower bound for the Gibbs distributions.** Let `Φ` be an admissible potential. If
the single-site laws at the sites of `Λ` are at least `c • ρ` a.e. under the Gibbs law in `Λ`, then
the Gibbs distribution in `Λ` is at least `c ^ #Λ` times the image of `ρ^Λ` under
`ζ ↦ ζ ω_{Λᶜ}`. -/
theorem pow_smul_map_pi_le_gibbsDistributionWith (hΦ : Φ.IsAdmissible ρ) {Λ : Finset I}
    {c : ℝ≥0∞} (ω : I → E)
    (hc : ∀ i ∈ Λ, ∀ᵐ x ∂Φ.gibbsDistributionWith ρ Λ ω, c • ρ ≤ Φ.singleSiteLaw ρ i x) :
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
  have h := pow_mul_lintegral_lmarginal_le hΦ ω hc hf Finset.Subset.rfl
  -- under the Gibbs distribution in `Λ` the marginal over `Λ` is constant
  have hconst : ∫⁻ x, (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) x ∂Φ.gibbsDistributionWith ρ Λ ω =
      (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) ω := by
    have hu (ζ : Λ → E) : (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) (updateFinset ω Λ ζ) =
        (∫⋯∫⁻_Λ, A.indicator 1 ∂fun _ ↦ ρ) ω :=
      lmarginal_congr _ _ fun j hj ↦ updateFinset_apply_of_notMem hj
    have := isProbabilityMeasure_gibbsDistributionWith ρ hΦ Λ ω
    apply lintegral_eq_const
    rw [gibbsDistributionWith_eq_map_tilted ρ hΦ Λ ω]
    exact (ae_map_iff measurable_updateFinset.aemeasurable
      (measurableSet_eq_fun (hf.lmarginal _) measurable_const)).2 (ae_of_all _ hu)
  rw [hconst, lintegral_indicator_one hA] at h
  rwa [_root_.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA,
    lintegral_map hf measurable_updateFinset]

/-- **A product lower bound for the spins at finitely many sites.** Let `Φ` be an admissible
potential and let `nb : κ → I` enumerate finitely many sites without repetition. If the single-site
laws at these sites are at least `c • ρ` a.e. under the block Gibbs law, then the Gibbs law
in the set of these sites gives the spins there a joint law of at least `c ^ #κ • ρ^κ`. The set `A`
need not be measurable. -/
theorem pow_card_mul_pi_le_gibbsDistributionWith_image {κ : Type*} [Fintype κ]
    (hΦ : Φ.IsAdmissible ρ) {nb : κ → I} (hnb : Injective nb) {c : ℝ≥0∞}
    (ω : I → E) (hc : ∀ k, ∀ᵐ x ∂Φ.gibbsDistributionWith ρ (Finset.univ.image nb) ω,
      c • ρ ≤ Φ.singleSiteLaw ρ (nb k) x) (A : Set (κ → E)) :
    c ^ Fintype.card κ * (Measure.pi fun _ : κ ↦ ρ) A ≤
      Φ.gibbsDistributionWith ρ (Finset.univ.image nb) ω {x | (fun k ↦ x (nb k)) ∈ A} := by
  set Λ : Finset I := Finset.univ.image nb
  have hmem (k : κ) : nb k ∈ Λ := Finset.mem_image_of_mem nb (Finset.mem_univ k)
  let e : κ ≃ Λ := (Equiv.ofInjective nb hnb).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_image_univ_iff_mem_range.symm)
  have h := pow_smul_map_pi_le_gibbsDistributionWith hΦ (Λ := Λ) (c := c) ω
    (fun i hi ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      exact hc k) {x | (fun k ↦ x (nb k)) ∈ A}
  rw [_root_.smul_apply, smul_eq_mul, Finset.card_image_of_injective _ hnb, Finset.card_univ] at h
  refine le_trans ?_ h
  gcongr
  refine le_of_eq_of_le ?_ (Measure.le_map_apply measurable_updateFinset.aemeasurable _)
  have hemb : MeasurableEmbedding (fun (x : Λ → E) i ↦ x (e i)) :=
    MeasurableEquiv.coe_arrowCongr'_symm_refl (β := E) e ▸
      (MeasurableEquiv.arrowCongr' e.symm (.refl E)).measurableEmbedding
  rw [← (TauCeti.measurePreserving_pi_comp_equiv (fun _ : Λ ↦ ρ) e).measure_preimage_emb hemb A]
  congr 1
  ext ζ
  simp only [mem_preimage, mem_ofPred_eq, updateFinset_apply_of_mem (hmem _)]
  simp [e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, Equiv.ofInjective_apply]

end FiniteVolume

end TauCeti.Potential
