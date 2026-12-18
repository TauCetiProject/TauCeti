/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Gibbs.Potential.APriori
public import TauCeti.Probability.Gibbs.Potential.NearestNeighbour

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

section Tilted

variable [Countable I] {Φ ρ}

/-- Admissibility makes the single-site Boltzmann weight integrable. -/
theorem integrable_exp_neg_hamiltonian_singleton (hΦ : Φ.IsAdmissible ρ) (i : I) (ω : I → E) :
    Integrable (fun y ↦ Real.exp (-Φ.hamiltonian {i} (update ω i y))) ρ := by
  have hm : AEStronglyMeasurable (fun y ↦ Real.exp (-Φ.hamiltonian {i} (update ω i y))) ρ :=
    (Real.measurable_exp.comp ((hΦ.measurable_hamiltonian {i}).comp
      (measurable_update ω)).neg).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[ρ] fun y ↦ Real.exp (-Φ.hamiltonian {i} (update ω i y)) :=
    ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  rw [← partitionFunctionWith_singleton]
  exact (hΦ.partitionFunctionWith_ne_top {i} ω).lt_top

/-- The single-site law is the exponential tilt by minus the single-site energy. -/
theorem singleSiteLaw_eq_tilted (hΦ : Φ.IsAdmissible ρ) (i : I) (ω : I → E) :
    Φ.singleSiteLaw ρ i ω = ρ.tilted fun y ↦ -Φ.hamiltonian {i} (update ω i y) := by
  have hm := (integrable_exp_neg_hamiltonian_singleton hΦ i ω).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[ρ] fun y ↦ Real.exp (-Φ.hamiltonian {i} (update ω i y)) :=
    ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  have hZ : (Φ.partitionFunctionWith ρ {i} ω).toReal =
      ∫ y, Real.exp (-Φ.hamiltonian {i} (update ω i y)) ∂ρ := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm, partitionFunctionWith_singleton]
  ext A hA
  rw [singleSiteLaw_def, withDensity_apply _ hA, tilted_apply' _ _ hA]
  simp only [singleSiteDensity_def, hZ]

end Tilted

/-- The single-site law is a probability measure when the partition function is finite and
nonzero. -/
theorem isProbabilityMeasure_singleSiteLaw {i : I} {ω : I → E}
    (h₀ : Φ.partitionFunctionWith ρ {i} ω ≠ 0) (h : Φ.partitionFunctionWith ρ {i} ω ≠ ∞) :
    IsProbabilityMeasure (Φ.singleSiteLaw ρ i ω) := by
  constructor
  rw [singleSiteLaw_eq_smul, _root_.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← partitionFunctionWith_singleton, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h₀ h

/-- **The single-site marginal.** The law of the spin at `i` under the Gibbs distribution in
`{i}` is the single-site law. -/
@[simp]
theorem map_eval_gibbsDistributionWith_singleton (i : I) (ω : I → E) :
    (Φ.gibbsDistributionWith ρ {i} ω).map (fun x ↦ x i) = Φ.singleSiteLaw ρ i ω := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA,
    gibbsDistributionWith_apply _ _ _ _ (measurable_pi_apply i hA), singleSiteLaw_eq_smul,
    _root_.smul_apply, smul_eq_mul, withDensity_apply _ hA, ← lintegral_indicator hA]
  congr 1
  -- The product integral is `lmarginal` by definition; expose it to use `lmarginal_singleton`.
  change lmarginal (fun _ ↦ ρ) {i} _ ω = _
  rw [lmarginal_singleton]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ A <;> simp [hy]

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

end TauCeti.Potential
