/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Gibbs.Potential.Specification
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Marginal
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Gibbs distributions of a potential with an a priori measure

Let `Φ` be a potential on the configurations `I → E` (`TauCeti.Potential`), where the spin space
`E` is an arbitrary measurable space carrying an *a priori* (single-spin) measure `ρ`. For a finite
volume `Λ` and a boundary condition `ω`, write `ζ ω_{Λᶜ}` for the configuration
`Function.updateFinset ω Λ ζ` equal to `ζ : Λ → E` on `Λ` and to `ω` off `Λ`. Then:

* the *partition function* (`TauCeti.Potential.partitionFunctionWith`) is
  `Z_Λ(ω) = ∫ exp (-H_Λ(ζ ω_{Λᶜ})) ρ^Λ(dζ)`, a value in `ℝ≥0∞`, where `ρ^Λ` is the product
  measure `MeasureTheory.Measure.pi`;
* `Φ` is `ρ`-*admissible* (`TauCeti.Potential.IsAdmissible`) when its energies are measurable,
  every Hamiltonian series converges, and every partition function is finite;
* the *Gibbs distribution* in `Λ` with boundary condition `ω`
  (`TauCeti.Potential.gibbsDistributionWith`) is the law of `ζ ω_{Λᶜ}` when `ζ` has density
  `exp (-H_Λ(ζ ω_{Λᶜ})) / Z_Λ(ω)` with respect to `ρ^Λ`, that is, the image of Mathlib's
  exponential tilt of `ρ^Λ` by `-H_Λ(ζ ω_{Λᶜ})`
  (`TauCeti.Potential.gibbsDistributionWith_eq_map_tilted`). The finite-window marginal
  has the corresponding scaled density with respect to `ρ^Λ`
  (`TauCeti.Potential.map_restrict_gibbsDistributionWith`).

For an admissible potential on countably many sites and a σ-finite nonzero `ρ`, these laws form
the Gibbsian specification of `Φ` on the full shift
(`TauCeti.Potential.gibbsSpecificationWith`), whose Gibbs measures are the measures `μ` with
`∫ γ_Λ(A | ω) dμ(ω) = μ(A)` for every finite `Λ` and measurable `A`
(`TauCeti.Potential.isGibbs_gibbsSpecificationWith_iff`):

* each Gibbs distribution is a probability measure
  (`TauCeti.Potential.isProbabilityMeasure_gibbsDistributionWith`);
* each Gibbs distribution keeps the boundary condition: an event depending only on the spins off
  `Λ` has mass `1` if it holds for `ω` and `0` otherwise
  (`TauCeti.Potential.gibbsDistributionWith_inter_eq_indicator_mul`), the properness of the
  kernel `ω ↦ γ_Λ(· | ω)`;
* the mass `γ_Λ(A | ω)` of a measurable set is measurable in `ω` for the σ-algebra of the spins
  off `Λ` (`TauCeti.Potential.measurable_gibbsDistributionWith_apply`);
* the family is consistent, `∫ γ_Λ(A | y) dγ_Δ(y | ω) = γ_Δ(A | ω)` for `Λ ⊆ Δ`
  (`TauCeti.Potential.lintegral_gibbsDistributionWith_gibbsDistributionWith`): the weight
  `exp (-H_Δ)` is `exp (-H_Λ)` times a factor that does not see the spins in `Λ`, so integrating
  out the spins in `Λ` (Mathlib's `MeasureTheory.lmarginal`) gives the same function on both
  sides, and `MeasureTheory.lmarginal_eq_of_subset` integrates out the rest of `Δ`.

Further:

* `TauCeti.Potential.gibbsDistributionWith_zero` gives the zero law for zero a priori measure
  in a nonempty volume. On a nonempty countable set of sites, admissibility implies
  σ-finiteness of the a priori measure (`TauCeti.Potential.IsAdmissible.sigmaFinite`).
* For an admissible potential on a countable set of sites, the Gibbs distribution is measurable
  in the boundary condition (`TauCeti.Potential.IsAdmissible.measurable_gibbsDistributionWith`).
  Resampling any block `Δ ⊆ Λ` then leaves the Gibbs distribution in `Λ` invariant
  (`TauCeti.Potential.gibbsDistributionWith_bind`).

* for a finite a priori measure, an absolutely summable potential with bounded measurable energies
  is admissible (`TauCeti.Potential.IsAbsSummable.isAdmissible`): `|H_Λ|` is bounded by
  `∑_{i ∈ Λ} ∑_{B ∋ i} ‖Φ_B‖∞`, so `Z_Λ(ω)` is at most a constant times `ρ(E)^{|Λ|}`;
* for a finite spin space with counting measure the partition function, the Gibbs
  distribution, the Gibbs kernels and the specification are those of the finite-spin theory,
  `TauCeti.Potential.partitionFunction`, `TauCeti.Potential.gibbsDistribution`,
  `TauCeti.Potential.gibbsKernel` and `TauCeti.Potential.gibbsSpecification`
  (`TauCeti.Potential.partitionFunctionWith_count`,
  `TauCeti.Potential.gibbsDistributionWith_count`, `TauCeti.Potential.gibbsKernelWith_count`,
  `TauCeti.Potential.gibbsSpecificationWith_count`), so the finite-spin theorems apply to them;
  there every absolutely summable potential is admissible
  (`TauCeti.Potential.IsAbsSummable.isAdmissible_count`);
* in the empty volume the partition function is `1` and the Gibbs distribution is the point mass
  at the boundary condition (`TauCeti.Potential.partitionFunctionWith_empty`,
  `TauCeti.Potential.gibbsDistributionWith_empty`).

## Implementation notes

The Gibbs distribution is built as `Z_Λ(ω)⁻¹ • ((ρ^Λ).withDensity w).map (ζ ↦ ζ ω_{Λᶜ})` with the
Boltzmann weight `w(ζ) = exp (-H_Λ(ζ ω_{Λᶜ}))`, so that its definition needs no hypothesis on `Φ`
or `ρ`; for a potential that is not admissible it is a junk measure. The partition function lives
in `ℝ≥0∞` because it is infinite for some potentials, for instance for the zero potential and
Lebesgue measure on `ℝ`.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  Definition (2.2), Proposition (2.5), (2.6)–(2.9) and (2.11)–(2.14), pp. 27–29.

## Related work

M. Cipollina's GibbsMeasure (`github.com/or4nge19/GibbsMeasure`) builds the Gibbsian
specification of a potential admissible for a σ-finite nonzero a priori measure
(`gibbsSpecificationOfSigmaFiniteAdmissible`, `GibbsMeasure/Potential/FiniteReference.lean`) on
the full product space, with potentials carrying an inverse temperature. Here the potentials are
Tau Ceti's, the finite-volume laws are measures on the configurations, and the finite-spin laws of
`TauCeti.Potential.gibbsDistribution` are recovered for counting measure. No code from that
project is used.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] (Φ : Potential I E) (ρ : Measure E)

/-! ### The partition function and the Gibbs distribution -/

/-- The partition function `Z_Λ(ω) = ∫ exp (-H_Λ(ζ ω_{Λᶜ})) ρ^Λ(dζ)` of the potential `Φ` with a
priori measure `ρ`, in the finite volume `Λ` with boundary condition `ω`. Here `ζ ω_{Λᶜ}` is the
configuration `Function.updateFinset ω Λ ζ`, equal to `ζ` on `Λ` and to `ω` off `Λ`. As a
function of `ω` it is the marginal `MeasureTheory.lmarginal` over the spins in `Λ` of the
Boltzmann weight `exp (-H_Λ)`. -/
def partitionFunctionWith (Λ : Finset I) : (I → E) → ℝ≥0∞ :=
  ∫⋯∫⁻_Λ, (fun x ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x))) ∂fun _ ↦ ρ

theorem partitionFunctionWith_eq_lmarginal (Λ : Finset I) :
    Φ.partitionFunctionWith ρ Λ =
      ∫⋯∫⁻_Λ, (fun x ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x))) ∂fun _ ↦ ρ :=
  (rfl)

theorem partitionFunctionWith_def (Λ : Finset I) (ω : I → E) :
    Φ.partitionFunctionWith ρ Λ ω =
      ∫⁻ ζ : Λ → E, ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)))
        ∂Measure.pi fun _ ↦ ρ :=
  (rfl)

/-- The potential `Φ` is admissible for the a priori measure `ρ` when every energy is measurable,
every Hamiltonian series converges, and every partition function is finite. -/
structure IsAdmissible : Prop where
  /-- Every energy is measurable. -/
  measurable : ∀ B, Measurable (Φ B)
  /-- The series defining every Hamiltonian converges at every configuration. -/
  summable : ∀ (Λ : Finset I) (ω : I → E),
    Summable fun B : {B : Finset I | ¬Disjoint B Λ} ↦ Φ B ω
  /-- Every partition function is finite. -/
  partitionFunctionWith_ne_top : ∀ (Λ : Finset I) (ω : I → E),
    Φ.partitionFunctionWith ρ Λ ω ≠ ∞

/-- The Gibbs distribution `γ_Λ(· | ω)` of the potential `Φ` with a priori measure `ρ`, in the
finite volume `Λ` with boundary condition `ω`: the law of the configuration `ζ ω_{Λᶜ}` when the
spins `ζ` in `Λ` have density `exp (-H_Λ(ζ ω_{Λᶜ})) / Z_Λ(ω)` with respect to `ρ^Λ`. Its mass of
a measurable set `A` is `Z_Λ(ω)⁻¹ ∫ 1_A(ζ ω_{Λᶜ}) exp (-H_Λ(ζ ω_{Λᶜ})) ρ^Λ(dζ)`
(`TauCeti.Potential.gibbsDistributionWith_apply`). -/
def gibbsDistributionWith (Λ : Finset I) (ω : I → E) : Measure (I → E) :=
  (Φ.partitionFunctionWith ρ Λ ω)⁻¹ •
    ((Measure.pi fun _ : Λ ↦ ρ).withDensity fun ζ ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)))).map (updateFinset ω Λ)

theorem gibbsDistributionWith_def (Λ : Finset I) (ω : I → E) :
    Φ.gibbsDistributionWith ρ Λ ω = (Φ.partitionFunctionWith ρ Λ ω)⁻¹ •
      ((Measure.pi fun _ : Λ ↦ ρ).withDensity fun ζ ↦
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)))).map
          (updateFinset ω Λ) :=
  (rfl)

/-- The marginal of the Gibbs distribution on the spins in the window `Λ` is the a priori
product with the Boltzmann density, scaled by the inverse partition function. -/
theorem map_restrict_gibbsDistributionWith (Λ : Finset I) (ω : I → E) :
    (Φ.gibbsDistributionWith ρ Λ ω).map (Λ.restrict (π := fun _ ↦ E)) =
      (Φ.partitionFunctionWith ρ Λ ω)⁻¹ •
        ((Measure.pi fun _ : Λ ↦ ρ).withDensity fun ζ ↦
          ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)))) := by
  have hr : Measurable (Λ.restrict (π := fun _ ↦ E)) := Λ.measurable_restrict
  have hrestrict : Λ.restrict (π := fun _ ↦ E) ∘ updateFinset ω Λ = id :=
    funext fun ζ ↦ restrict_updateFinset ω ζ
  rw [gibbsDistributionWith_def, Measure.map_smul _ hr.aemeasurable,
    Measure.map_map hr (measurable_updateFinset (X := fun _ ↦ E)), hrestrict, Measure.map_id]

/-- The partition function in `Λ` depends on the boundary condition only off `Λ`. -/
theorem partitionFunctionWith_congr {Λ : Finset I} {ω η : I → E} (h : ∀ i ∉ Λ, ω i = η i) :
    Φ.partitionFunctionWith ρ Λ ω = Φ.partitionFunctionWith ρ Λ η :=
  lmarginal_congr _ _ h

/-- The Gibbs distribution in `Λ` depends on the boundary condition only off `Λ`. -/
theorem gibbsDistributionWith_congr {Λ : Finset I} {ω η : I → E} (h : ∀ i ∉ Λ, ω i = η i) :
    Φ.gibbsDistributionWith ρ Λ ω = Φ.gibbsDistributionWith ρ Λ η := by
  rw [gibbsDistributionWith_def, gibbsDistributionWith_def, Φ.partitionFunctionWith_congr ρ h,
    updateFinset_eq_of_eqOn_compl h]

/-- **The mass of a set under the Gibbs distribution**:
`γ_Λ(A | ω) = Z_Λ(ω)⁻¹ ∫ 1_A(ζ ω_{Λᶜ}) exp (-H_Λ(ζ ω_{Λᶜ})) ρ^Λ(dζ)` for measurable `A`. -/
theorem gibbsDistributionWith_apply (Λ : Finset I) (ω : I → E) {A : Set (I → E)}
    (hA : MeasurableSet A) :
    Φ.gibbsDistributionWith ρ Λ ω A = (Φ.partitionFunctionWith ρ Λ ω)⁻¹ *
      ∫⁻ ζ : Λ → E, A.indicator (fun x ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x)))
        (updateFinset ω Λ ζ) ∂Measure.pi fun _ ↦ ρ := by
  have hA' : MeasurableSet (updateFinset ω Λ ⁻¹' A) := measurable_updateFinset hA
  rw [gibbsDistributionWith_def, _root_.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_updateFinset hA, withDensity_apply _ hA',
    ← lintegral_indicator hA']
  exact congrArg _ (lintegral_congr fun ζ ↦
    indicator_comp_right (g := fun x ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x))) _)

/-! ### Admissible potentials -/

namespace IsAdmissible

variable {Φ ρ}

/-- On countably many sites, the Hamiltonians of an admissible potential are measurable. -/
theorem measurable_hamiltonian [Countable I] (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) :
    Measurable (Φ.hamiltonian Λ) :=
  Potential.measurable_hamiltonian hΦ.measurable (hΦ.summable Λ)

/-- On countably many sites, the Boltzmann weight `exp (-H_Λ)` of an admissible potential is
measurable. -/
theorem measurable_ofReal_exp_neg_hamiltonian [Countable I] (hΦ : Φ.IsAdmissible ρ)
    (Λ : Finset I) :
    Measurable fun x ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x)) :=
  (Real.measurable_exp.comp (hΦ.measurable_hamiltonian Λ).neg).ennreal_ofReal

/-- For a σ-finite nonzero a priori measure, the partition functions of an admissible potential
on countably many sites are nonzero. -/
theorem partitionFunctionWith_ne_zero [Countable I] [SigmaFinite ρ] [NeZero ρ]
    (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) (ω : I → E) :
    Φ.partitionFunctionWith ρ Λ ω ≠ 0 := by
  have hpi : Measure.pi (fun _ : Λ ↦ ρ) univ ≠ 0 := by
    rw [Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ Measure.measure_univ_ne_zero.2 (NeZero.ne ρ)
  have hw : Measurable fun ζ : Λ → E ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ))) :=
    (hΦ.measurable_ofReal_exp_neg_hamiltonian Λ).comp measurable_updateFinset
  rw [partitionFunctionWith_def, Ne, lintegral_eq_zero_iff hw]
  intro h
  refine hpi (measure_mono_null (fun ζ _ ↦ ?_) (ae_iff.1 h))
  simp [Real.exp_pos]

end IsAdmissible

/-- The total mass of a Gibbs distribution is `Z_Λ(ω)⁻¹ Z_Λ(ω)`, which is `0` or `1`, whatever the
potential and the a priori measure: the partition function is the total mass of the unnormalised
measure, so this is Mathlib's `MeasureTheory.isZeroOrProbabilityMeasureSMul`. -/
instance isZeroOrProbabilityMeasure_gibbsDistributionWith (Λ : Finset I) (ω : I → E) :
    IsZeroOrProbabilityMeasure (Φ.gibbsDistributionWith ρ Λ ω) := by
  set ν := ((Measure.pi fun _ : Λ ↦ ρ).withDensity fun ζ ↦
    ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)))).map (updateFinset ω Λ)
    with hν
  have hZ : Φ.partitionFunctionWith ρ Λ ω = ν univ := by
    rw [hν, Measure.map_apply (measurable_updateFinset (X := fun _ : I ↦ E)) MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      partitionFunctionWith_def]
  rw [gibbsDistributionWith_def, hZ]
  infer_instance

/-- **Gibbs distributions are probability measures.** For a σ-finite nonzero a priori measure,
the Gibbs distributions of an admissible potential on countably many sites are probability
measures. -/
theorem isProbabilityMeasure_gibbsDistributionWith [Countable I] [SigmaFinite ρ] [NeZero ρ]
    {Φ : Potential I E} (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) (ω : I → E) :
    IsProbabilityMeasure (Φ.gibbsDistributionWith ρ Λ ω) := by
  constructor
  rw [Φ.gibbsDistributionWith_apply ρ Λ ω MeasurableSet.univ]
  simp only [indicator_univ]
  exact ENNReal.inv_mul_cancel (hΦ.partitionFunctionWith_ne_zero Λ ω)
    (hΦ.partitionFunctionWith_ne_top Λ ω)

/-- **The Gibbs distribution is an exponential tilt.** For an admissible potential on countably
many sites and a σ-finite nonzero a priori measure, `γ_Λ(· | ω)` is the image under
`ζ ↦ ζ ω_{Λᶜ}` of Mathlib's exponential tilt of `ρ^Λ` by `ζ ↦ -H_Λ(ζ ω_{Λᶜ})`. -/
theorem gibbsDistributionWith_eq_map_tilted [Countable I] [SigmaFinite ρ] [NeZero ρ]
    {Φ : Potential I E} (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) (ω : I → E) :
    Φ.gibbsDistributionWith ρ Λ ω = ((Measure.pi fun _ : Λ ↦ ρ).tilted fun ζ ↦
      -Φ.hamiltonian Λ (updateFinset ω Λ ζ)).map (updateFinset ω Λ) := by
  have hH : Measurable fun ζ : Λ → E ↦ -Φ.hamiltonian Λ (updateFinset ω Λ ζ) :=
    ((hΦ.measurable_hamiltonian Λ).comp measurable_updateFinset).neg
  have hZ₀ := hΦ.partitionFunctionWith_ne_zero Λ ω
  have hZ := hΦ.partitionFunctionWith_ne_top Λ ω
  -- the normalising constant of the tilt is the partition function
  have hint : ∫ ζ, Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) ∂Measure.pi (fun _ : Λ ↦ ρ) =
      (Φ.partitionFunctionWith ρ Λ ω).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Real.measurable_exp.comp hH).aestronglyMeasurable, partitionFunctionWith_def]
  ext A hA
  have hA' : MeasurableSet (updateFinset ω Λ ⁻¹' A) := measurable_updateFinset hA
  rw [Measure.map_apply measurable_updateFinset hA, tilted_apply' _ _ hA', hint,
    gibbsDistributionWith_def, _root_.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_updateFinset hA, withDensity_apply _ hA',
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ₀)]
  refine lintegral_congr fun ζ ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ₀ hZ), ENNReal.ofReal_toReal hZ,
    div_eq_mul_inv, mul_comm]

/-- **Integrals against the Gibbs distribution.** For an admissible potential on countably many
sites and a measurable `f`, `∫ f dγ_Λ(· | ω) = Z_Λ(ω)⁻¹ ∫ exp (-H_Λ(ζ ω_{Λᶜ})) f(ζ ω_{Λᶜ}) ρ^Λ(dζ)`.
-/
theorem lintegral_gibbsDistributionWith [Countable I] {Φ : Potential I E}
    (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) (ω : I → E) {f : (I → E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂Φ.gibbsDistributionWith ρ Λ ω = (Φ.partitionFunctionWith ρ Λ ω)⁻¹ *
      ∫⁻ ζ : Λ → E, ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ))) *
        f (updateFinset ω Λ ζ) ∂Measure.pi fun _ ↦ ρ := by
  have hw : Measurable fun ζ : Λ → E ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ))) :=
    (hΦ.measurable_ofReal_exp_neg_hamiltonian Λ).comp measurable_updateFinset
  have hg : Measurable fun ζ : Λ → E ↦ f (updateFinset ω Λ ζ) := hf.comp measurable_updateFinset
  rw [gibbsDistributionWith_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf measurable_updateFinset, lintegral_withDensity_eq_lintegral_mul _ hw hg]
  simp only [Pi.mul_apply]

/-! ### The Gibbs distribution keeps the boundary condition -/

/-- **Properness of the Gibbs distributions.** An event `B` depending only on the spins off `Λ`
(measurable for `cylinderEvents Λᶜ`) holds `γ_Λ(· | ω)`-almost surely when it holds for `ω`, and
fails almost surely otherwise: `γ_Λ(A ∩ B | ω) = 1_B(ω) γ_Λ(A | ω)` for every set `A`. -/
theorem gibbsDistributionWith_inter_eq_indicator_mul {Λ : Finset I} {B : Set (I → E)}
    (hB : MeasurableSet[cylinderEvents (Λ : Set I)ᶜ] B) (ω : I → E) (A : Set (I → E)) :
    Φ.gibbsDistributionWith ρ Λ ω (A ∩ B) = B.indicator 1 ω * Φ.gibbsDistributionWith ρ Λ ω A := by
  have hB' : MeasurableSet B := cylinderEvents_le_pi _ hB
  -- every configuration `ζ ω_{Λᶜ}` lies in `B` exactly when `ω` does
  have hmem (ζ : Λ → E) : (updateFinset ω Λ ζ ∈ B) = (ω ∈ B) :=
    hB.dependsOn_of_cylinderEvents fun i hi ↦ updateFinset_apply_of_notMem (by simpa using hi)
  -- the mass of a measurable set none of whose points is of the form `ζ ω_{Λᶜ}` vanishes
  have hnull {C : Set (I → E)} (hC : MeasurableSet C) (h : ∀ ζ, updateFinset ω Λ ζ ∉ C) :
      Φ.gibbsDistributionWith ρ Λ ω C = 0 := by
    rw [gibbsDistributionWith_def, _root_.smul_apply, Measure.map_apply measurable_updateFinset hC,
      show updateFinset ω Λ ⁻¹' C = ∅ from eq_empty_of_forall_notMem h]
    simp
  by_cases hωB : ω ∈ B
  · rw [indicator_of_mem hωB, Pi.one_apply, one_mul]
    exact measure_inter_conull (hnull hB'.compl fun ζ h ↦ h (hmem ζ ▸ hωB))
  · rw [indicator_of_notMem hωB, zero_mul]
    exact measure_mono_null inter_subset_right (hnull hB' fun ζ h ↦ hωB (hmem ζ ▸ h))

/-! ### Measurability in the boundary condition -/

section Measurability

variable [SigmaFinite ρ] {Φ ρ}

/-- The partition function of an admissible potential is measurable in the boundary condition
for the σ-algebra of the spins off `Λ`. -/
theorem IsAdmissible.measurable_partitionFunctionWith [Countable I] (hΦ : Φ.IsAdmissible ρ)
    (Λ : Finset I) :
    Measurable[cylinderEvents (Λ : Set I)ᶜ] (Φ.partitionFunctionWith ρ Λ) := by
  rw [partitionFunctionWith_eq_lmarginal]
  exact (hΦ.measurable_ofReal_exp_neg_hamiltonian Λ).lmarginal_cylinderEvents _ Λ

/-- **Measurability of the Gibbs distributions.** For an admissible potential, the mass
`γ_Λ(A | ω)` of a measurable set is measurable in the boundary condition `ω` for the σ-algebra of
the spins off `Λ`. -/
theorem measurable_gibbsDistributionWith_apply [Countable I] (hΦ : Φ.IsAdmissible ρ)
    (Λ : Finset I) {A : Set (I → E)} (hA : MeasurableSet A) :
    Measurable[cylinderEvents (Λ : Set I)ᶜ] fun ω ↦ Φ.gibbsDistributionWith ρ Λ ω A := by
  simp_rw [Φ.gibbsDistributionWith_apply ρ Λ _ hA]
  -- the integral is, by definition, the marginal `∫⋯∫⁻_Λ, 1_A exp (-H_Λ)` at `ω`
  exact (hΦ.measurable_partitionFunctionWith Λ).inv.mul
    (((hΦ.measurable_ofReal_exp_neg_hamiltonian Λ).indicator hA).lmarginal_cylinderEvents
      (fun _ ↦ ρ) Λ)

end Measurability

/-! ### Consistency -/

/-- **Consistency of the Gibbs distributions.** For an admissible potential on countably many
sites, a σ-finite nonzero a priori measure and `Λ ⊆ Δ`, resampling `Λ` from `γ_Λ` inside a
configuration drawn from `γ_Δ(· | ω)` gives `γ_Δ(· | ω)` back:
`∫ γ_Λ(A | y) dγ_Δ(y | ω) = γ_Δ(A | ω)` for measurable `A`. -/
theorem lintegral_gibbsDistributionWith_gibbsDistributionWith [Countable I] [SigmaFinite ρ]
    [NeZero ρ] {Φ : Potential I E} (hΦ : Φ.IsAdmissible ρ) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    (ω : I → E) {A : Set (I → E)} (hA : MeasurableSet A) :
    ∫⁻ y, Φ.gibbsDistributionWith ρ Λ y A ∂Φ.gibbsDistributionWith ρ Δ ω =
      Φ.gibbsDistributionWith ρ Δ ω A := by
  set w : Finset I → (I → E) → ℝ≥0∞ := fun Λ x ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x))
  have hwm (Λ : Finset I) : Measurable (w Λ) := hΦ.measurable_ofReal_exp_neg_hamiltonian Λ
  have hγ : Measurable fun y ↦ Φ.gibbsDistributionWith ρ Λ y A :=
    (measurable_gibbsDistributionWith_apply hΦ Λ hA).mono cylinderEvents_le_pi le_rfl
  -- `exp (-H_Δ) = exp (-H_Λ) exp (-(H_Δ - H_Λ))`, where `H_Δ - H_Λ` does not see the spins in `Λ`
  set K : (I → E) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (-(Φ.hamiltonian Δ x - Φ.hamiltonian Λ x)))
  have hdep := Φ.dependsOn_hamiltonian_sub_hamiltonian h (hΦ.summable Δ)
  have hw (x : I → E) (ζ : Λ → E) :
      w Δ (updateFinset x Λ ζ) = w Λ (updateFinset x Λ ζ) * K x := by
    have hK : Φ.hamiltonian Δ (updateFinset x Λ ζ) - Φ.hamiltonian Λ (updateFinset x Λ ζ) =
        Φ.hamiltonian Δ x - Φ.hamiltonian Λ x :=
      hdep fun i hi ↦ updateFinset_apply_of_notMem (by simpa using hi)
    simp only [w, K, ← hK, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  -- Integrating out the spins in `Λ` turns `exp (-H_Δ) γ_Λ(A | ·)` and `1_A exp (-H_Δ)` into the
  -- same function, `K Z_Λ γ_Λ(A | ·)`.
  have key : ∫⋯∫⁻_Λ, (fun x ↦ w Δ x * Φ.gibbsDistributionWith ρ Λ x A) ∂(fun _ ↦ ρ) =
      ∫⋯∫⁻_Λ, A.indicator (w Δ) ∂(fun _ ↦ ρ) := by
    ext x
    have hind (ζ : Λ → E) : A.indicator (w Δ) (updateFinset x Λ ζ) =
        A.indicator (w Λ) (updateFinset x Λ ζ) * K x := by
      by_cases hx : updateFinset x Λ ζ ∈ A
      · simp only [indicator_of_mem hx, hw]
      · simp only [indicator_of_notMem hx, zero_mul]
    have hcongr (ζ : Λ → E) : Φ.gibbsDistributionWith ρ Λ (updateFinset x Λ ζ) A =
        Φ.gibbsDistributionWith ρ Λ x A := by
      rw [Φ.gibbsDistributionWith_congr ρ fun i hi ↦ updateFinset_apply_of_notMem hi]
    have h₁ : Measurable fun ζ : Λ → E ↦ w Λ (updateFinset x Λ ζ) :=
      (hwm Λ).comp measurable_updateFinset
    have h₂ : Measurable fun ζ : Λ → E ↦ A.indicator (w Λ) (updateFinset x Λ ζ) :=
      ((hwm Λ).indicator hA).comp measurable_updateFinset
    simp only [lmarginal, hw, hind, hcongr]
    rw [lintegral_mul_const _ (h₁.mul_const _), lintegral_mul_const _ h₁,
      lintegral_mul_const _ h₂, Φ.gibbsDistributionWith_apply ρ Λ x hA,
      ← partitionFunctionWith_def, mul_right_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel (hΦ.partitionFunctionWith_ne_zero Λ x)
        (hΦ.partitionFunctionWith_ne_top Λ x), one_mul]
  have := congrFun (lmarginal_eq_of_subset h ((hwm Δ).mul hγ) ((hwm Δ).indicator hA) key) ω
  simp only [lmarginal, Pi.mul_apply] at this
  rw [lintegral_gibbsDistributionWith ρ hΦ Δ ω hγ, Φ.gibbsDistributionWith_apply ρ Δ ω hA]
  exact congrArg _ this

/-! ### Absolutely summable potentials are admissible -/

variable {ρ} in
/-- **Absolutely summable potentials are admissible.** For a finite a priori measure, an
absolutely summable potential with bounded measurable energies is admissible. -/
theorem IsAbsSummable.isAdmissible [IsFiniteMeasure ρ] {Φ : Potential I E}
    (hΦ : Φ.IsAbsSummable) (hm : ∀ B, Measurable (Φ B))
    (hb : ∀ B, BddAbove (range fun ω ↦ |Φ B ω|)) : Φ.IsAdmissible ρ where
  measurable := hm
  summable Λ ω := (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ hb B) ω).summable
  partitionFunctionWith_ne_top Λ ω := by
    set C := ∑ i ∈ Λ, ∑' B : {B : Finset I | i ∈ B}, Φ.supNorm B
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp C) * Measure.pi (fun _ : Λ ↦ ρ) univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
    rw [partitionFunctionWith_def, ← lintegral_const]
    refine lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact (neg_le_abs _).trans (hΦ.abs_hamiltonian_le hb Λ _)

/-! ### Finite spins and the empty volume -/

section Count

variable [Finite E] [MeasurableSingletonClass E]

/-- **Agreement with finite spins: the partition function.** For a finite spin space with counting
measure, `Z_Λ(ω)` is the finite-spin partition function `TauCeti.Potential.partitionFunction`. -/
theorem partitionFunctionWith_count (Λ : Finset I) (ω : I → E) :
    Φ.partitionFunctionWith Measure.count Λ ω = ENNReal.ofReal (Φ.partitionFunction Λ ω) := by
  cases nonempty_fintype E
  rw [partitionFunctionWith_def, lintegral_fintype, partitionFunction_eq_sum_updateFinset,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  simp [Measure.pi_singleton]

/-- **Agreement with finite spins: the Gibbs distribution.** For a finite spin space with counting
measure, `γ_Λ(· | ω)` is the finite-spin Gibbs distribution
`TauCeti.Potential.gibbsDistribution`. -/
theorem gibbsDistributionWith_count (Λ : Finset I) (ω : I → E) :
    Φ.gibbsDistributionWith Measure.count Λ ω = Φ.gibbsDistribution Λ ω := by
  cases nonempty_fintype E
  ext A hA
  have hZ := Φ.partitionFunction_pos Λ ω
  rw [Φ.gibbsDistributionWith_apply _ Λ ω hA, partitionFunctionWith_count, lintegral_fintype,
    gibbsDistribution_eq_sum, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_toFinset_setOf_forall_notMem_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one, mul_one,
    _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  by_cases h : updateFinset ω Λ ζ ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one,
      ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]
  · simp [indicator_of_notMem h]

/-- Over a finite spin space with counting measure, every absolutely summable potential is
admissible. -/
theorem IsAbsSummable.isAdmissible_count {Φ : Potential I E} (hΦ : Φ.IsAbsSummable) :
    Φ.IsAdmissible Measure.count :=
  hΦ.isAdmissible Φ.measurable_apply Φ.bddAbove_range_abs_apply

end Count

/-- In the empty volume the partition function is `1`. -/
@[simp]
theorem partitionFunctionWith_empty (ω : I → E) : Φ.partitionFunctionWith ρ ∅ ω = 1 := by
  simp [partitionFunctionWith_eq_lmarginal]

/-- In the empty volume the Gibbs distribution is the point mass at the boundary condition. -/
@[simp]
theorem gibbsDistributionWith_empty (ω : I → E) :
    Φ.gibbsDistributionWith ρ ∅ ω = Measure.dirac ω := by
  rw [gibbsDistributionWith_def, partitionFunctionWith_empty, inv_one, one_smul,
    Measure.pi_of_empty]
  simp only [hamiltonian_empty, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  rw [← Pi.one_def, withDensity_one]
  exact (Measure.map_dirac' measurable_updateFinset _).trans (by rw [updateFinset_empty])

section Resampling

variable {Φ}

/-- Without a priori mass, the Gibbs distribution in a nonempty volume is zero. -/
@[simp]
theorem gibbsDistributionWith_zero {Λ : Finset I} (hΛ : Λ.Nonempty) (ω : I → E) :
    Φ.gibbsDistributionWith 0 Λ ω = 0 := by
  obtain ⟨i, hi⟩ := hΛ
  rw [gibbsDistributionWith_def, Measure.pi_eq_zero_of_eq_zero (k := (⟨i, hi⟩ : Λ)) rfl,
    withDensity_zero_left, Measure.map_zero, smul_zero]

variable [Countable I] {ρ}

/-- An a priori measure for which some potential on a nonempty countable set of sites is admissible
is σ-finite: the single-site partition function is the finite integral of a positive function. -/
theorem IsAdmissible.sigmaFinite (hΦ : Φ.IsAdmissible ρ) (i : I) : SigmaFinite ρ := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨y⟩⟩
  · rw [Measure.eq_zero_of_isEmpty ρ]
    infer_instance
  apply Measure.sigmaFinite_of_integrable_exp
    (f := fun z ↦ -Φ.hamiltonian {i} (update (fun _ ↦ y) i z))
  refine ⟨(Real.measurable_exp.comp
    ((hΦ.measurable_hamiltonian {i}).comp (measurable_update _)).neg).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2 ?_⟩
  simpa only [partitionFunctionWith_eq_lmarginal, lmarginal_singleton] using
    (hΦ.partitionFunctionWith_ne_top {i} (fun _ ↦ y)).lt_top

/-- Finite-volume Gibbs distributions depend measurably on the boundary condition. -/
theorem IsAdmissible.measurable_gibbsDistributionWith (hΦ : Φ.IsAdmissible ρ) (Δ : Finset I) :
    Measurable (Φ.gibbsDistributionWith ρ Δ) := by
  rcases Δ.eq_empty_or_nonempty with rfl | ⟨i, _⟩
  · rw [funext (Φ.gibbsDistributionWith_empty ρ)]
    exact Measure.measurable_dirac
  have := hΦ.sigmaFinite i
  exact Measure.measurable_of_measurable_coe _ fun _ hA ↦
    (measurable_gibbsDistributionWith_apply hΦ Δ hA).mono cylinderEvents_le_pi le_rfl

/-- For an admissible potential on a countable set of sites, resampling a block contained
in a finite volume preserves the Gibbs distribution in that volume. -/
theorem gibbsDistributionWith_bind (hΦ : Φ.IsAdmissible ρ) {Δ Λ : Finset I}
    (h : Δ ⊆ Λ) (ω : I → E) :
    (Φ.gibbsDistributionWith ρ Λ ω).bind (Φ.gibbsDistributionWith ρ Δ) =
      Φ.gibbsDistributionWith ρ Λ ω := by
  rcases Δ.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [funext (Φ.gibbsDistributionWith_empty ρ), Measure.bind_dirac]
  have := hΦ.sigmaFinite i
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [gibbsDistributionWith_zero ⟨i, h hi⟩, Measure.bind_zero_left]
  ext A hA
  rw [Measure.bind_apply hA (hΦ.measurable_gibbsDistributionWith Δ).aemeasurable]
  exact lintegral_gibbsDistributionWith_gibbsDistributionWith ρ hΦ h ω hA

end Resampling

/-! ### The Gibbsian specification on the full shift -/

section Specification

variable [Countable I] [SigmaFinite ρ] {Φ ρ}
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- The kernel `γ_Λ` of an admissible potential on the full shift: the Gibbs distribution
`γ_Λ(· | ω)` with a priori measure `ρ`, measurable in `ω` for the exterior σ-algebra of `Λ`. -/
def gibbsKernelWith (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) :
    Kernel[(⊤ : Subshift Γ I E).exterior Λ] (⊤ : Subshift Γ I E) (⊤ : Subshift Γ I E) :=
  (⊤ : Subshift Γ I E).comapValKernel Subshift.measurableSet_coe_top Λ
    (Φ.gibbsDistributionWith ρ Λ) fun _ hA ↦ by
      rw [Subshift.exterior_def]
      exact (measurable_gibbsDistributionWith_apply hΦ Λ hA).comp (comap_measurable _)

/-- The kernel `γ_Λ` gives a set of configurations the Gibbs mass of its image. -/
@[simp]
theorem gibbsKernelWith_apply (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) (ω : (⊤ : Subshift Γ I E))
    (C : Set (⊤ : Subshift Γ I E)) :
    gibbsKernelWith Γ hΦ Λ ω C = Φ.gibbsDistributionWith ρ Λ ω.val (Subtype.val '' C) :=
  Subshift.comapValKernel_apply ω C

/-- The kernel `γ_Λ` gives the trace of a set of configurations its Gibbs mass. -/
theorem gibbsKernelWith_apply_preimage (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I)
    (ω : (⊤ : Subshift Γ I E)) (A : Set (I → E)) :
    gibbsKernelWith Γ hΦ Λ ω (Subtype.val ⁻¹' A) = Φ.gibbsDistributionWith ρ Λ ω.val A := by
  rw [gibbsKernelWith_apply, image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  simp

/-- Pushing `γ_Λ(· | ω)` forward along the inclusion of the full shift into the configurations
gives the Gibbs distribution. -/
theorem map_val_gibbsKernelWith (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) (ω : (⊤ : Subshift Γ I E)) :
    (gibbsKernelWith Γ hΦ Λ ω).map Subtype.val = Φ.gibbsDistributionWith ρ Λ ω.val :=
  Subshift.map_val_comapValKernel (ae_of_all _ Subshift.mem_top)

/-- Integrating against `γ_Λ(· | ω)` on the full shift is integrating against the Gibbs
distribution. -/
theorem lintegral_gibbsKernelWith (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I)
    (ω : (⊤ : Subshift Γ I E)) (f : (I → E) → ℝ≥0∞) :
    ∫⁻ x, f x.val ∂gibbsKernelWith Γ hΦ Λ ω = ∫⁻ x, f x ∂Φ.gibbsDistributionWith ρ Λ ω.val :=
  Subshift.lintegral_comapValKernel (ae_of_all _ Subshift.mem_top) f

instance isMarkovKernel_gibbsKernelWith [NeZero ρ] (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) :
    IsMarkovKernel (gibbsKernelWith Γ hΦ Λ) :=
  ⟨fun ω ↦ ⟨by
    rw [← preimage_univ, gibbsKernelWith_apply_preimage,
      (isProbabilityMeasure_gibbsDistributionWith ρ hΦ Λ ω.val).measure_univ]⟩⟩

/-- The kernel `γ_Λ` is proper: an event of the exterior σ-algebra of `Λ` holds
`γ_Λ(· | ω)`-almost surely when it holds for `ω`, and fails almost surely otherwise. -/
theorem isProper_gibbsKernelWith (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) :
    (gibbsKernelWith Γ hΦ Λ).IsProper := by
  refine (Kernel.isProper_iff_inter_eq_indicator_mul
    ((⊤ : Subshift Γ I E).exterior_le Λ)).2 fun A _ B hB ω ↦ ?_
  rw [Subshift.exterior_def, MeasurableSpace.measurableSet_comap] at hB
  obtain ⟨B, hB, rfl⟩ := hB
  rw [gibbsKernelWith_apply, gibbsKernelWith_apply, image_inter_preimage,
    Φ.gibbsDistributionWith_inter_eq_indicator_mul ρ hB, ← indicator_comp_right Subtype.val,
    Pi.one_comp]

/-- **Consistency of the Gibbs kernels**: `γ_Λ ∘ γ_Δ = γ_Δ` for `Λ ⊆ Δ`. -/
theorem gibbsKernelWith_comp_eq [NeZero ρ] (hΦ : Φ.IsAdmissible ρ) {Λ Δ : Finset I} (h : Λ ⊆ Δ) :
    (gibbsKernelWith Γ hΦ Λ).comap id
        (measurable_id'' ((⊤ : Subshift Γ I E).exterior_le Λ)) ∘ₖ gibbsKernelWith Γ hΦ Δ =
      gibbsKernelWith Γ hΦ Δ := by
  ext ω A hA
  have hA' : MeasurableSet (Subtype.val '' A) :=
    (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).measurableSet_image.2 hA
  rw [Kernel.comp_apply' _ _ _ hA]
  simp only [Kernel.comap_apply, id, gibbsKernelWith_apply]
  rw [lintegral_gibbsKernelWith Γ hΦ Δ ω fun y ↦ Φ.gibbsDistributionWith ρ Λ y (Subtype.val '' A),
    lintegral_gibbsDistributionWith_gibbsDistributionWith ρ hΦ h _ hA']

/-- **The Gibbsian specification** of a potential `Φ` admissible for the a priori measure `ρ`, on
the full shift: its kernel at a finite set `Λ` is the Gibbs distribution `γ_Λ(· | ω)`. -/
def gibbsSpecificationWith [NeZero ρ] (hΦ : Φ.IsAdmissible ρ) :
    Specification (⊤ : Subshift Γ I E) where
  kernel Λ := gibbsKernelWith Γ hΦ Λ
  isMarkovKernel Λ := isMarkovKernel_gibbsKernelWith Γ hΦ Λ
  isProper Λ := isProper_gibbsKernelWith Γ hΦ Λ
  comp_eq _ _ h := gibbsKernelWith_comp_eq Γ hΦ h

@[simp]
theorem gibbsSpecificationWith_kernel [NeZero ρ] (hΦ : Φ.IsAdmissible ρ) (Λ : Finset I) :
    (gibbsSpecificationWith Γ hΦ).kernel Λ = gibbsKernelWith Γ hΦ Λ :=
  (rfl)

/-- **The DLR equations of an admissible potential.** A measure `μ` on the full shift is Gibbs for
the specification of `Φ` iff `∫ γ_Λ(A | ω) dμ(ω) = μ(A)` for every finite `Λ` and measurable
`A`. -/
theorem isGibbs_gibbsSpecificationWith_iff [NeZero ρ] (hΦ : Φ.IsAdmissible ρ)
    {μ : Measure (⊤ : Subshift Γ I E)} :
    (gibbsSpecificationWith Γ hΦ).IsGibbs μ ↔ ∀ (Λ : Finset I) (A : Set (⊤ : Subshift Γ I E)),
      MeasurableSet A → ∫⁻ ω, Φ.gibbsDistributionWith ρ Λ ω.val (Subtype.val '' A) ∂μ = μ A := by
  simp only [Specification.isGibbs_iff, Measure.ext_iff]
  refine forall_congr' fun Λ ↦ forall₂_congr fun A hA ↦ ?_
  rw [Measure.bind_apply hA ((gibbsSpecificationWith Γ hΦ).measurable_kernel Λ).aemeasurable]
  simp only [gibbsSpecificationWith_kernel, gibbsKernelWith_apply]

/-- The configuration law of a Gibbs measure is invariant under finite-volume resampling. -/
theorem bind_gibbsDistributionWith_of_isGibbs [NeZero ρ] {hΦ : Φ.IsAdmissible ρ}
    {μ : Measure (⊤ : Subshift Γ I E)} (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (Λ : Finset I) :
    (μ.map Subtype.val).bind (Φ.gibbsDistributionWith ρ Λ) = μ.map Subtype.val := by
  rw [Measure.bind_map measurable_subtypeVal.aemeasurable
    (hΦ.measurable_gibbsDistributionWith Λ).aemeasurable]
  conv_rhs => rw [← hμ.bind_kernel Λ]
  rw [Measure.map_bind ((gibbsSpecificationWith Γ hΦ).measurable_kernel Λ).aemeasurable
    measurable_subtypeVal.aemeasurable]
  simp only [gibbsSpecificationWith_kernel, map_val_gibbsKernelWith]

/-- A property holding almost everywhere for a Gibbs measure holds almost everywhere under
the finite-volume Gibbs distribution for almost every boundary sampled from that measure. -/
theorem ae_ae_gibbsDistributionWith_of_isGibbs [NeZero ρ] {hΦ : Φ.IsAdmissible ρ}
    {μ : Measure (⊤ : Subshift Γ I E)} (hμ : (gibbsSpecificationWith Γ hΦ).IsGibbs μ)
    (Λ : Finset I) {p : (I → E) → Prop} (hp : ∀ᵐ ω ∂μ, p ω.val) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂Φ.gibbsDistributionWith ρ Λ ω.val, p x := by
  filter_upwards [hμ.ae_ae_kernel Λ hp] with ω hω
  rw [ae_iff, ← gibbsKernelWith_apply_preimage Γ hΦ Λ ω]
  rw [gibbsSpecificationWith_kernel] at hω
  exact ae_iff.1 hω

/-- **Agreement with finite spins: the Gibbs kernels.** For a finite spin space with counting
measure, the Gibbs kernels of an absolutely summable potential are the finite-spin kernels
`TauCeti.Potential.gibbsKernel`. -/
theorem gibbsKernelWith_count [Finite E] [MeasurableSingletonClass E] (hΦ : Φ.IsAbsSummable)
    (Λ : Finset I) : gibbsKernelWith Γ hΦ.isAdmissible_count Λ = gibbsKernel Γ hΦ Λ :=
  Kernel.ext fun ω ↦ Measure.ext fun C _ ↦ by
    rw [gibbsKernelWith_apply, gibbsKernel_apply, gibbsDistributionWith_count]

/-- **Agreement with finite spins: the specification.** For a finite nonempty spin space with
counting measure, the Gibbsian specification of an absolutely summable potential is the
finite-spin specification `TauCeti.Potential.gibbsSpecification`. -/
theorem gibbsSpecificationWith_count [Finite E] [Nonempty E] [MeasurableSingletonClass E]
    (hΦ : Φ.IsAbsSummable) :
    gibbsSpecificationWith Γ hΦ.isAdmissible_count = gibbsSpecification Γ hΦ :=
  Specification.ext fun Λ ↦ by
    rw [gibbsSpecificationWith_kernel, gibbsSpecification_kernel, gibbsKernelWith_count]

end Specification

end TauCeti.Potential
