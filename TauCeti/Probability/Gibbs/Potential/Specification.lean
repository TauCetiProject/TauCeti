/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Update
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.Gibbs.Existence
public import TauCeti.Probability.Gibbs.Potential
import TauCeti.Topology.Constructions.Pi

/-!
# The Gibbsian specification of a potential

Let `Φ` be a potential on the configurations `I → S` over a finite spin space `S`
(`TauCeti.Potential`), with Hamiltonians `H_Λ = ∑_{B ∩ Λ ≠ ∅} Φ_B`. For a finite volume `Λ` and a
boundary condition `ω`, the *completions* of `ω` in `Λ` are the configurations equal to `ω` off `Λ`,
a finite set (`Finset.finite_setOf_forall_notMem_eq`). The *finite-volume Gibbs
distribution* `γ_Λ(· | ω)` (`TauCeti.Potential.gibbsDistribution`) gives each completion `x` the
Boltzmann weight `exp (-H_Λ(x)) / Z_Λ(ω)`, where the partition function
`Z_Λ(ω) = ∑_x exp (-H_Λ(x))` (`TauCeti.Potential.partitionFunction`) runs over the completions.
It is the finite Boltzmann measure (`TauCeti.finiteBoltzmannMeasure`) of the completion set for
the weight `exp (-H_Λ)`, and a probability measure; as a sum over the spins `ζ : Λ → S` placed in
`Λ`, it is `∑_ζ exp (-H_Λ(ζ ω_{Λᶜ})) / Z_Λ(ω) · δ_{ζ ω_{Λᶜ}}`, with `ζ ω_{Λᶜ}` the configuration
`Function.updateFinset ω Λ ζ` (`TauCeti.Potential.gibbsDistribution_apply_eq_sum_updateFinset`).

If a map `e` of the configurations is injective on the completions lying in `A`, sends them to
completions lying in `B`, and lowers their energy by at least `c`, then
`γ_Λ(A | ω) ≤ e^{-c} γ_Λ(B | ω)` (`TauCeti.Potential.gibbsDistribution_apply_le_of_injOn`).

For an absolutely summable potential these laws form a quasilocal specification on the full shift
(`TauCeti.Potential.gibbsSpecification`, `TauCeti.Potential.isQuasilocal_gibbsSpecification`):

* the mass `γ_Λ(A | ω)` of a measurable set is measurable in `ω` for the exterior σ-algebra of
  `Λ`, because the Hamiltonian is measurable and `ω ↦ ζ ω_{Λᶜ}` only reads `ω` off `Λ`
  (`TauCeti.Potential.measurable_gibbsDistribution_apply`);
* each kernel is proper, since every completion of `ω` agrees with `ω` off `Λ`;
* the family is consistent, `γ_Λ ∘ γ_Δ = γ_Δ` for `Λ ⊆ Δ`
  (`TauCeti.Potential.lintegral_gibbsDistribution_gibbsDistribution`): the difference
  `H_Δ - H_Λ` does not depend on the spins in `Λ`
  (`TauCeti.Potential.dependsOn_hamiltonian_sub_hamiltonian`), so resampling `Λ` inside a
  configuration drawn from `γ_Δ(· | ω)` reweights by `exp (-H_Λ)` only, and the weights of the
  completions in `Λ` sum to the partition function;
* the mass of a cylinder event is continuous in `ω`, because the Hamiltonian is continuous
  (`TauCeti.Potential.IsAbsSummable.continuous_hamiltonian`) and a cylinder event is clopen.

The Gibbs measures of `TauCeti.Potential.gibbsSpecification` are thus the measures `μ` with
`∫ γ_Λ(A | ω) dμ(ω) = μ(A)` for every finite `Λ` and measurable `A`
(`TauCeti.Potential.isGibbs_gibbsSpecification_iff`). By quasilocality and compactness, a Gibbs
probability measure exists (`TauCeti.Potential.exists_isGibbs_gibbsSpecification`).

A measurable map of the configurations that sends the completions of one boundary condition
bijectively onto those of another, and on them carries one Hamiltonian to the other, maps the Gibbs
distributions accordingly
(`TauCeti.Potential.map_gibbsDistribution_eq`, `TauCeti.Potential.map_gibbsKernel_eq`). In
particular the specification of a potential invariant under a group acting on the sites is
equivariant (`TauCeti.Potential.isEquivariant_gibbsSpecification`).

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, (6.30)–(6.31), p. 278, Lemma 6.15, p. 278, and Lemma 6.28, p. 285.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011),
  (2.9)–(2.11) and Proposition (2.20).

## Related work

M. Cipollina's GibbsMeasure (`github.com/or4nge19/GibbsMeasure`, a fork of the GibbsMeasure
project of Yaël Dillies and Matteo Cipollina, `github.com/YaelDillies/gibbs-measure`) builds the
Gibbsian specification of an absolutely summable potential (`gibbsSpecificationOfAbsolutelySummable`
in `GibbsMeasure/Potential/QuasilocalSpecification.lean`) and proves it quasilocal. There the spin
space carries an a priori probability measure and the specification lives on the full product
space. Here the spin space is finite with counting reference measure, the finite-volume laws are
Tau Ceti's finite Boltzmann measures, and the specification lives on the full shift as a subshift.
No code from that project is used.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal

namespace TauCeti.Potential

variable {I S : Type*} (Φ : Potential I S)

/-! ### Completions, the partition function and the Gibbs distribution -/

section Finite

variable [Finite S]

/-- The partition function `Z_Λ(ω) = ∑ exp (-H_Λ(x))` in the finite volume `Λ` with boundary
condition `ω`: the sum runs over the configurations `x` equal to `ω` off `Λ`. -/
def partitionFunction (Λ : Finset I) (ω : I → S) : ℝ :=
  ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset, Real.exp (-Φ.hamiltonian Λ x)

theorem partitionFunction_def (Λ : Finset I) (ω : I → S) :
    Φ.partitionFunction Λ ω =
      ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset, Real.exp (-Φ.hamiltonian Λ x) :=
  (rfl)

/-- The partition function as a sum over the spins `ζ : Λ → S` placed in `Λ`. -/
theorem partitionFunction_eq_sum_updateFinset [Fintype S] [DecidableEq I] (Λ : Finset I)
    (ω : I → S) :
    Φ.partitionFunction Λ ω = ∑ ζ : Λ → S, Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) :=
  Λ.sum_toFinset_setOf_forall_notMem_eq ω _

/-- The partition function in `Λ` depends on the boundary condition only off `Λ`. -/
theorem partitionFunction_congr {Λ : Finset I} {ω η : I → S} (h : ∀ i ∉ Λ, ω i = η i) :
    Φ.partitionFunction Λ ω = Φ.partitionFunction Λ η := by
  simp only [partitionFunction_def, Finset.setOf_forall_notMem_eq_congr h]

theorem partitionFunction_pos (Λ : Finset I) (ω : I → S) : 0 < Φ.partitionFunction Λ ω :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨ω, by simp⟩

variable [MeasurableSpace S]

/-- **The finite-volume Gibbs distribution** `γ_Λ(· | ω)` of a potential: the measure on the
configurations `x` equal to `ω` off `Λ` giving each of them the Boltzmann weight
`exp (-H_Λ(x)) / Z_Λ(ω)`. It is the finite Boltzmann measure of these configurations for the
weight `exp (-H_Λ)`. -/
def gibbsDistribution (Λ : Finset I) (ω : I → S) : Measure (I → S) :=
  finiteBoltzmannMeasure (Λ.finite_setOf_forall_notMem_eq ω) fun x ↦
    Real.exp (-Φ.hamiltonian Λ x)

theorem gibbsDistribution_def (Λ : Finset I) (ω : I → S) :
    Φ.gibbsDistribution Λ ω = finiteBoltzmannMeasure (Λ.finite_setOf_forall_notMem_eq ω)
      fun x ↦ Real.exp (-Φ.hamiltonian Λ x) :=
  (rfl)

/-- `γ_Λ(· | ω)` is the sum, over the configurations `x` equal to `ω` off `Λ`, of the Dirac
measures at `x` with masses `exp (-H_Λ(x)) / Z_Λ(ω)`. -/
theorem gibbsDistribution_eq_sum (Λ : Finset I) (ω : I → S) :
    Φ.gibbsDistribution Λ ω = ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω) •
        Measure.dirac x := by
  rw [gibbsDistribution_def, finiteBoltzmannMeasure_def, partitionFunction_def]

instance isProbabilityMeasure_gibbsDistribution (Λ : Finset I) (ω : I → S) :
    IsProbabilityMeasure (Φ.gibbsDistribution Λ ω) :=
  isProbabilityMeasure_finiteBoltzmannMeasure _ (fun _ _ ↦ (Real.exp_pos _).le)
    (Φ.partitionFunction_pos Λ ω)

/-- The Gibbs distribution in `Λ` depends on the boundary condition only off `Λ`. -/
theorem gibbsDistribution_congr {Λ : Finset I} {ω η : I → S} (h : ∀ i ∉ Λ, ω i = η i) :
    Φ.gibbsDistribution Λ ω = Φ.gibbsDistribution Λ η := by
  simp only [gibbsDistribution_def, Finset.setOf_forall_notMem_eq_congr h]

/-- The mass of a measurable event under the finite-volume Gibbs distribution, as a sum
indexed by the spins placed in the volume. This formula allows arbitrary site types. -/
theorem gibbsDistribution_apply_eq_sum_updateFinset_of_measurableSet
    [Fintype S] [DecidableEq I] (Λ : Finset I) (ω : I → S) (A : Set (I → S))
    (hA : MeasurableSet A) :
    Φ.gibbsDistribution Λ ω A = ∑ ζ : Λ → S, A.indicator (fun x ↦ ENNReal.ofReal
      (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x)) (updateFinset ω Λ ζ) := by
  rw [gibbsDistribution_def, finiteBoltzmannMeasure_apply' _ _ hA, ← partitionFunction_def,
    Finset.sum_toFinset_setOf_forall_notMem_eq]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  by_cases hA : updateFinset ω Λ ζ ∈ A
  · simp only [Set.indicator_of_mem hA, Φ.partitionFunction_congr (ω := updateFinset ω Λ ζ)
      (η := ω) fun _ hi ↦ updateFinset_apply_of_notMem hi]
  · simp only [Set.indicator_of_notMem hA]

/-- **The single-site Gibbs law on the full configuration space.** The probability of a
measurable spin event `A` at `i` is its normalized Boltzmann weight. -/
theorem gibbsDistribution_singleton_apply_setOf_mem [Fintype S] [DecidableEq I]
    (i : I) (ω : I → S) (A : Finset S) (hA : MeasurableSet (A : Set S)) :
    Φ.gibbsDistribution {i} ω {x | x i ∈ A} = ENNReal.ofReal
      ((∑ s ∈ A, Real.exp (-Φ.hamiltonian {i} (update ω i s))) /
        ∑ s, Real.exp (-Φ.hamiltonian {i} (update ω i s))) := by
  classical
  let e := Equiv.funUnique ({i} : Finset I) S
  have he (ζ : ({i} : Finset I) → S) : e ζ = ζ ⟨i, Finset.mem_singleton_self i⟩ := by
    rw [Equiv.funUnique_apply]
    exact congrArg ζ (Subsingleton.elim _ _)
  have hu (ζ : ({i} : Finset I) → S) : updateFinset ω {i} ζ = update ω i (e ζ) := by
    rw [updateFinset_singleton, he]
  have hm (ζ : ({i} : Finset I) → S) : updateFinset ω {i} ζ ∈ {x | x i ∈ A} ↔ e ζ ∈ A := by
    simp [hu]
  have hZ : Φ.partitionFunction {i} ω = ∑ s, Real.exp (-Φ.hamiltonian {i} (update ω i s)) := by
    rw [partitionFunction_eq_sum_updateFinset]
    exact Fintype.sum_equiv e _ _ fun ζ ↦ by rw [hu]
  have hAm : MeasurableSet {x : I → S | x i ∈ A} :=
    hA.preimage (measurable_pi_apply i)
  rw [Φ.gibbsDistribution_apply_eq_sum_updateFinset_of_measurableSet {i} ω _ hAm,
    Finset.sum_div,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)),
    ← Finset.sum_indicator_subset _ (Finset.subset_univ A)]
  refine Fintype.sum_equiv e _ _ fun ζ ↦ ?_
  have hden := Φ.partitionFunction_congr (ω := updateFinset ω {i} ζ)
    (η := ω) fun _ hi ↦ updateFinset_apply_of_notMem hi
  by_cases hs : e ζ ∈ A
  · rw [Set.indicator_of_mem ((hm ζ).2 hs), Set.indicator_of_mem hs, hden, hZ, hu]
  · rw [Set.indicator_of_notMem (mt (hm ζ).1 hs), Set.indicator_of_notMem hs]

variable [Countable I] [MeasurableSingletonClass S]

/-- The Gibbs distribution in `Λ` with boundary condition `ω` is carried by the configurations
equal to `ω` off `Λ`. -/
theorem gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero (Λ : Finset I) (ω : I → S) :
    Φ.gibbsDistribution Λ ω {x | ∀ i ∉ Λ, x i = ω i}ᶜ = 0 :=
  finiteBoltzmannMeasure_compl_eq_zero _ _

/-- The mass of a set under `γ_Λ(· | ω)` is the sum of the Boltzmann weights of the
configurations in it that are equal to `ω` off `Λ`. -/
theorem gibbsDistribution_apply (Λ : Finset I) (ω : I → S) (A : Set (I → S)) :
    Φ.gibbsDistribution Λ ω A = ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
      A.indicator (fun x ↦ ENNReal.ofReal
        (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω)) x := by
  rw [gibbsDistribution_def, finiteBoltzmannMeasure_apply, partitionFunction_def]

/-- Integrating against `γ_Λ(· | ω)` is the weighted sum of the values at the configurations
equal to `ω` off `Λ`. -/
theorem lintegral_gibbsDistribution (Λ : Finset I) (ω : I → S) (f : (I → S) → ℝ≥0∞) :
    ∫⁻ x, f x ∂Φ.gibbsDistribution Λ ω =
      ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω) * f x := by
  rw [gibbsDistribution_eq_sum, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- **Energy comparison for the Gibbs distribution.** Suppose that `e` maps the completions of `ω`
in `Λ` that lie in `A` injectively to completions that lie in `B`, and lowers the energy `H_Λ` by at
least `c`. Then `γ_Λ(A | ω) ≤ e^{-c} γ_Λ(B | ω)`. This is the estimate behind Peierls-type
arguments, where `e` flips the spins inside a contour. -/
theorem gibbsDistribution_apply_le_of_injOn {Λ : Finset I} {ω : I → S} {A B : Set (I → S)}
    {e : (I → S) → (I → S)} {c : ℝ}
    (hmaps : MapsTo e (A ∩ {x | ∀ i ∉ Λ, x i = ω i}) (B ∩ {x | ∀ i ∉ Λ, x i = ω i}))
    (hinj : InjOn e (A ∩ {x | ∀ i ∉ Λ, x i = ω i}))
    (hH : ∀ x ∈ A, (∀ i ∉ Λ, x i = ω i) → Φ.hamiltonian Λ (e x) + c ≤ Φ.hamiltonian Λ x) :
    Φ.gibbsDistribution Λ ω A ≤
      ENNReal.ofReal (Real.exp (-c)) * Φ.gibbsDistribution Λ ω B := by
  classical
  have hA (x : I → S) : x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset.filter (· ∈ A) ↔
      x ∈ A ∩ {x | ∀ i ∉ Λ, x i = ω i} := by simp [and_comm]
  have hB (x : I → S) : x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset.filter (· ∈ B) ↔
      x ∈ B ∩ {x | ∀ i ∉ Λ, x i = ω i} := by simp [and_comm]
  simp only [gibbsDistribution_apply, indicator_apply, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn e (fun x hx y hy ↦ hinj ((hA x).1 hx) ((hA y).1 hy))
    (Finset.image_subset_iff.2 fun x hx ↦ (hB _).2 (hmaps ((hA x).1 hx))) (fun x hx ↦ ?_)
    fun _ _ _ ↦ zero_le
  have hx := (hA x).1 hx
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (Φ.partitionFunction_pos Λ ω).le)
  linarith [hH x hx.1 hx.2]

/-- **The Gibbs distribution as a sum over the spins in `Λ`.** The mass of a set `A` under
`γ_Λ(· | ω)` is the sum over `ζ : Λ → S` of the Boltzmann weight of `ζ ω_{Λᶜ}` if it lies in `A`,
where `ζ ω_{Λᶜ} = Function.updateFinset ω Λ ζ`. The weight is written with `Z_Λ(ζ ω_{Λᶜ})`,
which is `Z_Λ(ω)`, so that it is a function of the configuration alone. -/
theorem gibbsDistribution_apply_eq_sum_updateFinset [Fintype S] [DecidableEq I] (Λ : Finset I)
    (ω : I → S) (A : Set (I → S)) :
    Φ.gibbsDistribution Λ ω A = ∑ ζ : Λ → S, A.indicator (fun x ↦ ENNReal.ofReal
      (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x)) (updateFinset ω Λ ζ) := by
  classical
  let C := {x : I → S | ∀ i ∉ Λ, x i = ω i}
  have hC : C.Finite := Λ.finite_setOf_forall_notMem_eq ω
  rw [← measure_inter_conull (Φ.gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero Λ ω),
    Φ.gibbsDistribution_apply_eq_sum_updateFinset_of_measurableSet Λ ω (A ∩ C)
      (hC.subset Set.inter_subset_right).measurableSet]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  have hζ : updateFinset ω Λ ζ ∈ C := fun _ hi ↦ updateFinset_apply_of_notMem hi
  by_cases ha : updateFinset ω Λ ζ ∈ A <;> simp [ha, hζ]

end Finite

/-! ### Consistency -/

section Consistency

variable [Finite S] {Φ}

/-- For `Λ ⊆ Δ`, the Boltzmann weight in `Δ` of a configuration `y` equal to `x` off `Λ` is its
weight in `Λ` times a factor depending only on `x`: `exp (-H_Δ) = exp (-H_Λ) exp (-(H_Δ - H_Λ))`,
and `H_Δ - H_Λ` does not depend on the spins in `Λ`. -/
private theorem exp_neg_hamiltonian_eq_mul (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    {x y : I → S} (hxy : ∀ i ∉ Λ, y i = x i) :
    Real.exp (-Φ.hamiltonian Δ y) = Real.exp (-Φ.hamiltonian Λ y) *
      Real.exp (-(Φ.hamiltonian Δ x - Φ.hamiltonian Λ x)) := by
  have hdep := Φ.dependsOn_hamiltonian_sub_hamiltonian h fun ω ↦
    (hΦ.hasSum_hamiltonian Δ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) ω).summable
  have hyx : Φ.hamiltonian Δ y - Φ.hamiltonian Λ y = Φ.hamiltonian Δ x - Φ.hamiltonian Λ x :=
    hdep fun i hi ↦ hxy i hi
  rw [← hyx, ← Real.exp_add]
  ring_nf

/-- For `Λ ⊆ Δ` and a configuration `x` equal to `ω` off `Δ`, resampling `Λ` inside `γ_Δ(· | ω)`
gives back the Boltzmann weight of `x`:
`∑_y γ_Δ({y} | ω) γ_Λ({x} | y) = γ_Δ({x} | ω)`, the sum running over the `y` equal to `x`
off `Λ`. -/
private theorem sum_ofReal_mul_ofReal_eq (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I} (h : Λ ⊆ Δ)
    (ω x : I → S) :
    ∑ y ∈ (Λ.finite_setOf_forall_notMem_eq x).toFinset,
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ y) / Φ.partitionFunction Δ ω) *
          ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ y) =
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ x) / Φ.partitionFunction Δ ω) := by
  set ZΔ := Φ.partitionFunction Δ ω
  set ZΛ := Φ.partitionFunction Λ x
  set K := Real.exp (-(Φ.hamiltonian Δ x - Φ.hamiltonian Λ x))
  set a := Real.exp (-Φ.hamiltonian Λ x)
  have hZΔ : 0 < ZΔ := Φ.partitionFunction_pos Δ ω
  have hZΛ : 0 < ZΛ := Φ.partitionFunction_pos Λ x
  have hc : 0 ≤ K / ZΔ * (a / ZΛ) :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hZΔ.le) (div_nonneg (Real.exp_pos _).le hZΛ.le)
  calc ∑ y ∈ (Λ.finite_setOf_forall_notMem_eq x).toFinset,
        ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ y) / ZΔ) *
          ENNReal.ofReal (a / Φ.partitionFunction Λ y)
      = ∑ y ∈ (Λ.finite_setOf_forall_notMem_eq x).toFinset,
          ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ y) * (K / ZΔ * (a / ZΛ))) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hy
        rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZΔ.le),
          Φ.partitionFunction_congr hy, exp_neg_hamiltonian_eq_mul hΦ h hy]
        congr 1
        ring
    _ = ENNReal.ofReal (ZΛ * (K / ZΔ * (a / ZΛ))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Real.exp_pos _).le hc,
          ← Finset.sum_mul, ← partitionFunction_def]
    _ = ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ x) / ZΔ) := by
        rw [exp_neg_hamiltonian_eq_mul hΦ h (x := x) (y := x) fun _ _ ↦ rfl]
        congr 1
        simp only [K, a]
        field_simp

variable [MeasurableSpace S] [Countable I] [MeasurableSingletonClass S]

/-- **Consistency of the Gibbs distributions.** For an absolutely summable potential and
`Λ ⊆ Δ`, resampling `Λ` from `γ_Λ` inside a configuration drawn from `γ_Δ(· | ω)` gives
`γ_Δ(· | ω)` back: `∫ γ_Λ(A | y) dγ_Δ(y | ω) = γ_Δ(A | ω)`. -/
theorem lintegral_gibbsDistribution_gibbsDistribution (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I}
    (h : Λ ⊆ Δ) (ω : I → S) (A : Set (I → S)) :
    ∫⁻ y, Φ.gibbsDistribution Λ y A ∂Φ.gibbsDistribution Δ ω = Φ.gibbsDistribution Δ ω A := by
  rw [lintegral_gibbsDistribution, gibbsDistribution_apply]
  simp_rw [gibbsDistribution_apply Φ Λ _ A, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := (Δ.finite_setOf_forall_notMem_eq ω).toFinset)
    (s' := fun x ↦ (Λ.finite_setOf_forall_notMem_eq x).toFinset) ?_]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hA : x ∈ A
    · simp only [indicator_of_mem hA]
      exact sum_ofReal_mul_ofReal_eq hΦ h ω x
    · simp [indicator_of_notMem hA]
  · intro y x
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun ⟨hy, hx⟩ ↦ ⟨fun i hi ↦ (hx i hi).symm,
        fun i hi ↦ (hx i fun hΛ ↦ hi (h hΛ)).trans (hy i hi)⟩,
      fun ⟨hyx, hx⟩ ↦ ⟨fun i hi ↦ (hyx i fun hΛ ↦ hi (h hΛ)).trans (hx i hi),
        fun i hi ↦ (hyx i hi).symm⟩⟩

end Consistency

/-! ### Measurability and continuity in the boundary condition -/

section Regularity

variable {Φ} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]

/-- The normalised Boltzmann weight `exp (-H_Λ(x)) / Z_Λ(x)` of a configuration. -/
private theorem measurable_ofReal_exp_div_partitionFunction (hΦ : Φ.IsAbsSummable)
    (Λ : Finset I) :
    Measurable fun x : I → S ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x) := by
  classical
  cases nonempty_fintype S
  have hH : Measurable fun x ↦ Real.exp (-Φ.hamiltonian Λ x) :=
    Real.measurable_exp.comp (measurable_hamiltonian Φ.measurable_apply fun ω ↦
      (hΦ.hasSum_hamiltonian Λ (fun B _ ↦ Φ.bddAbove_range_abs_apply B) ω).summable).neg
  have hZ : Measurable (Φ.partitionFunction Λ) := by
    simp_rw [funext (Φ.partitionFunction_eq_sum_updateFinset Λ)]
    exact Finset.measurable_sum _ fun ζ _ ↦ hH.comp measurable_updateFinset_left
  exact (hH.div hZ).ennreal_ofReal

variable {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- The mass `γ_Λ(A | ω)` of a measurable set is measurable in `ω` for the exterior σ-algebra of
`Λ`, on any subshift. -/
theorem measurable_gibbsDistribution_apply (hΦ : Φ.IsAbsSummable) (X : Subshift Γ I S)
    (Λ : Finset I) {A : Set (I → S)} (hA : MeasurableSet A) :
    Measurable[X.exterior Λ] fun ω : X ↦ Φ.gibbsDistribution Λ ω.val A := by
  classical
  cases nonempty_fintype S
  let : MeasurableSpace X := X.exterior Λ
  simp_rw [Φ.gibbsDistribution_apply_eq_sum_updateFinset Λ _ A]
  exact Finset.measurable_sum _ fun ζ _ ↦
    ((measurable_ofReal_exp_div_partitionFunction hΦ Λ).indicator hA).comp
      (X.measurable_updateFinset_exterior Λ ζ)

variable [DiscreteTopology S]

/-- For an absolutely summable potential, the mass `γ_Λ(A | ω)` of a clopen set is continuous in
the boundary condition `ω`. -/
theorem continuous_gibbsDistribution_apply (hΦ : Φ.IsAbsSummable) (Λ : Finset I)
    {A : Set (I → S)} (hA : IsClopen A) :
    Continuous fun ω ↦ Φ.gibbsDistribution Λ ω A := by
  classical
  cases nonempty_fintype S
  have hH : Continuous fun x ↦ Real.exp (-Φ.hamiltonian Λ x) :=
    Real.continuous_exp.comp (hΦ.continuous_hamiltonian Φ.bddAbove_range_abs_apply Λ).neg
  have hZ : Continuous (Φ.partitionFunction Λ) := by
    simp_rw [funext (Φ.partitionFunction_eq_sum_updateFinset Λ)]
    exact continuous_finsetSum _ fun ζ _ ↦ hH.comp continuous_updateFinset_left
  have hw : Continuous fun x : I → S ↦
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ x) :=
    ENNReal.continuous_ofReal.comp
      (hH.div hZ fun x ↦ (Φ.partitionFunction_pos Λ x).ne')
  simp_rw [Φ.gibbsDistribution_apply_eq_sum_updateFinset Λ _ A]
  exact continuous_finsetSum _ fun ζ _ ↦
    (hA.continuous_indicator hw).comp continuous_updateFinset_left

end Regularity

/-! ### The specification on the full shift -/

section Specification

variable {Φ} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-- The kernel `γ_Λ` of an absolutely summable potential on the full shift: the Gibbs distribution
`γ_Λ(· | ω)`, measurable in `ω` for the exterior σ-algebra of `Λ`. -/
def gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    Kernel[(⊤ : Subshift Γ I S).exterior Λ] (⊤ : Subshift Γ I S) (⊤ : Subshift Γ I S) :=
  (⊤ : Subshift Γ I S).comapValKernel Subshift.measurableSet_coe_top Λ (Φ.gibbsDistribution Λ)
    fun _ hA ↦ measurable_gibbsDistribution_apply hΦ ⊤ Λ hA

/-- The kernel `γ_Λ` gives a set of configurations the Gibbs mass of its image. -/
@[simp]
theorem gibbsKernel_apply (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S))
    (C : Set (⊤ : Subshift Γ I S)) :
    gibbsKernel Γ hΦ Λ ω C = Φ.gibbsDistribution Λ ω.val (Subtype.val '' C) :=
  Subshift.comapValKernel_apply ω C

/-- The kernel `γ_Λ` gives the trace of a set of configurations its Gibbs mass. -/
theorem gibbsKernel_apply_preimage (hΦ : Φ.IsAbsSummable) (Λ : Finset I)
    (ω : (⊤ : Subshift Γ I S)) (A : Set (I → S)) :
    gibbsKernel Γ hΦ Λ ω (Subtype.val ⁻¹' A) = Φ.gibbsDistribution Λ ω.val A := by
  rw [gibbsKernel_apply, image_preimage_eq_inter_range, Subtype.range_coe_subtype]
  simp

/-- Pushing `γ_Λ(· | ω)` forward along the inclusion of the full shift into the configurations
gives the Gibbs distribution. -/
theorem map_val_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S)) :
    (gibbsKernel Γ hΦ Λ ω).map Subtype.val = Φ.gibbsDistribution Λ ω.val :=
  Subshift.map_val_comapValKernel (ae_of_all _ Subshift.mem_top)

/-- Integrating against `γ_Λ(· | ω)` on the full shift is integrating against the Gibbs
distribution. -/
theorem lintegral_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S))
    (f : (I → S) → ℝ≥0∞) :
    ∫⁻ x, f x.val ∂gibbsKernel Γ hΦ Λ ω = ∫⁻ x, f x ∂Φ.gibbsDistribution Λ ω.val :=
  Subshift.lintegral_comapValKernel (ae_of_all _ Subshift.mem_top) f

instance isMarkovKernel_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    IsMarkovKernel (gibbsKernel Γ hΦ Λ) :=
  ⟨fun ω ↦ ⟨by rw [← preimage_univ, gibbsKernel_apply_preimage, measure_univ]⟩⟩

/-- The kernel `γ_Λ` is proper: every configuration charged by `γ_Λ(· | ω)` agrees with `ω` off
`Λ`, so an event of the exterior σ-algebra of `Λ` holds for it exactly when it holds for `ω`. -/
theorem isProper_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    (gibbsKernel Γ hΦ Λ).IsProper :=
  Subshift.isProper_comapValKernel fun ω ↦
    Φ.gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero Λ ω.val

/-- **Consistency of the Gibbs kernels**: `γ_Λ ∘ γ_Δ = γ_Δ` for `Λ ⊆ Δ`. -/
theorem gibbsKernel_comp_eq (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I} (h : Λ ⊆ Δ) :
    (gibbsKernel Γ hΦ Λ).comap id
        (measurable_id'' ((⊤ : Subshift Γ I S).exterior_le Λ)) ∘ₖ gibbsKernel Γ hΦ Δ =
      gibbsKernel Γ hΦ Δ := by
  ext ω A hA
  rw [Kernel.comp_apply' _ _ _ hA]
  simp only [Kernel.comap_apply, id, gibbsKernel_apply]
  rw [lintegral_gibbsKernel Γ hΦ Δ ω fun y ↦ Φ.gibbsDistribution Λ y (Subtype.val '' A),
    lintegral_gibbsDistribution_gibbsDistribution hΦ h]

/-- **The Gibbsian specification** of an absolutely summable potential `Φ` on the full shift: its
kernel at a finite set `Λ` is the finite-volume Gibbs distribution `γ_Λ(· | ω)`. -/
def gibbsSpecification (hΦ : Φ.IsAbsSummable) : Specification (⊤ : Subshift Γ I S) where
  kernel Λ := gibbsKernel Γ hΦ Λ
  isMarkovKernel Λ := isMarkovKernel_gibbsKernel Γ hΦ Λ
  isProper Λ := isProper_gibbsKernel Γ hΦ Λ
  comp_eq _ _ h := gibbsKernel_comp_eq Γ hΦ h

@[simp]
theorem gibbsSpecification_kernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) :
    (gibbsSpecification Γ hΦ).kernel Λ = gibbsKernel Γ hΦ Λ :=
  (rfl)

/-- **The DLR equations of a potential.** A measure `μ` on the full shift is Gibbs for the
specification of `Φ` iff `∫ γ_Λ(A | ω) dμ(ω) = μ(A)` for every finite `Λ` and measurable `A`. -/
theorem isGibbs_gibbsSpecification_iff (hΦ : Φ.IsAbsSummable) {μ : Measure (⊤ : Subshift Γ I S)} :
    (gibbsSpecification Γ hΦ).IsGibbs μ ↔ ∀ (Λ : Finset I) (A : Set (⊤ : Subshift Γ I S)),
      MeasurableSet A → ∫⁻ ω, Φ.gibbsDistribution Λ ω.val (Subtype.val '' A) ∂μ = μ A := by
  simp only [Specification.isGibbs_iff, Measure.ext_iff]
  refine forall_congr' fun Λ ↦ forall₂_congr fun A hA ↦ ?_
  rw [Measure.bind_apply hA ((gibbsSpecification Γ hΦ).measurable_kernel Λ).aemeasurable]
  simp only [gibbsSpecification_kernel, gibbsKernel_apply]

variable [DiscreteTopology S]

/-- **The specification of an absolutely summable potential is quasilocal**: the mass
`γ_Λ(C | ω)` of a cylinder event `C` is continuous in the boundary condition `ω`. -/
theorem isQuasilocal_gibbsSpecification (hΦ : Φ.IsAbsSummable) :
    (gibbsSpecification Γ hΦ).IsQuasilocal := by
  refine Specification.isQuasilocal_iff.2 fun Λ s t _ ↦ ?_
  simp only [gibbsSpecification_kernel, gibbsKernel_apply_preimage]
  exact (continuous_gibbsDistribution_apply hΦ Λ
    ((isClopen_discrete t).preimage (Finset.continuous_restrict s))).comp continuous_subtypeVal

/-- **Existence of Gibbs measures for a potential.** An absolutely summable potential over a
nonempty finite spin space has a Gibbs probability measure. -/
theorem exists_isGibbs_gibbsSpecification [Nonempty S] (hΦ : Φ.IsAbsSummable) :
    ∃ μ : Measure (⊤ : Subshift Γ I S),
      IsProbabilityMeasure μ ∧ (gibbsSpecification Γ hΦ).IsGibbs μ :=
  have : Nonempty (⊤ : Subshift Γ I S) := ⟨⟨fun _ ↦ Classical.arbitrary S, Subshift.mem_top _⟩⟩
  Specification.exists_isGibbs_of_isQuasilocal (isQuasilocal_gibbsSpecification Γ hΦ)

end Specification

/-! ### Symmetries of the Gibbs distribution -/

section Symmetry

variable {Φ} [Finite S] [MeasurableSpace S]

/-- **Symmetries of the Gibbs distribution.** A measurable map `e` of the configurations that maps
the completions of `ω` in `Λ` bijectively onto the completions of `ω'` in `Λ'`, and on them
carries the Hamiltonian `H_Λ` of `Φ` to the Hamiltonian `H_{Λ'}` of `Ψ`, maps `γ_Λ(· | ω)` for `Φ`
to `γ_{Λ'}(· | ω')` for `Ψ`. -/
theorem map_gibbsDistribution_eq {Ψ : Potential I S} {e : (I → S) → (I → S)} (he : Measurable e)
    {Λ Λ' : Finset I} {ω ω' : I → S}
    (hbij : Set.BijOn e {x | ∀ i ∉ Λ, x i = ω i} {x | ∀ i ∉ Λ', x i = ω' i})
    (hH : ∀ x, (∀ i ∉ Λ, x i = ω i) → Ψ.hamiltonian Λ' (e x) = Φ.hamiltonian Λ x) :
    (Φ.gibbsDistribution Λ ω).map e = Ψ.gibbsDistribution Λ' ω' := by
  rw [gibbsDistribution_def, gibbsDistribution_def]
  exact map_finiteBoltzmannMeasure_of_bijOn _ _ he hbij fun x hx ↦ by rw [hH x hx]

variable {Γ : Type*} [Group Γ] [MulAction Γ I]
variable [MeasurableSingletonClass S] [Countable I] [TopologicalSpace S]

/-- **Symmetries of the Gibbs kernels.** Suppose `F` acts on the completions of `ω` in `Λ` by a
bijection `e` onto the completions of `ω'` in `Λ'` that carries `H_Λ` of `Φ` to `H_{Λ'}` of `Ψ`.
Then `F` maps `γ_Λ(· | ω)` for `Φ` to `γ_{Λ'}(· | ω')` for `Ψ`. -/
theorem map_gibbsKernel_eq {Ψ : Potential I S} (hΦ : Φ.IsAbsSummable) (hΨ : Ψ.IsAbsSummable)
    {e : (I → S) → (I → S)} {F : (⊤ : Subshift Γ I S) → (⊤ : Subshift Γ I S)}
    {Λ Λ' : Finset I} {ω ω' : (⊤ : Subshift Γ I S)}
    (hF : ∀ x : (⊤ : Subshift Γ I S), (∀ i ∉ Λ, x.val i = ω.val i) → (F x).val = e x.val)
    (hbij : Set.BijOn e {x | ∀ i ∉ Λ, x i = ω.val i} {x | ∀ i ∉ Λ', x i = ω'.val i})
    (hH : ∀ x, (∀ i ∉ Λ, x i = ω.val i) → Ψ.hamiltonian Λ' (e x) = Φ.hamiltonian Λ x) :
    (gibbsKernel Γ hΦ Λ ω).map F = gibbsKernel Γ hΨ Λ' ω' := by
  classical
  -- Extend the bijection measurably off the finite set supporting the kernel.
  let C := {x : I → S | ∀ i ∉ Λ, x i = ω.val i}
  let f := C.piecewise e (fun _ ↦ ω'.val)
  have hef : Set.EqOn e f C := fun x hx ↦ (Set.piecewise_eq_of_mem _ _ _ hx).symm
  have hf : Measurable f := by
    refine (measurable_const (a := ω'.val)).measurable_of_countable_ne
      ((Λ.finite_setOf_forall_notMem_eq ω.val).countable.mono ?_)
    exact fun x hx ↦ by_contra fun h ↦ hx (Set.piecewise_eq_of_notMem C e (fun _ ↦ ω'.val) h).symm
  let G : (⊤ : Subshift Γ I S) → (⊤ : Subshift Γ I S) :=
    fun x ↦ ⟨f x.val, Subshift.mem_top _⟩
  have hG : Measurable G := (hf.comp measurable_subtypeVal).subtype_mk
  have hae : ∀ᵐ x ∂gibbsKernel Γ hΦ Λ ω, x.val ∈ C := by
    rw [ae_iff]
    exact (gibbsKernel_apply_preimage Γ hΦ Λ ω Cᶜ).trans
      (Φ.gibbsDistribution_compl_setOf_forall_notMem_eq_eq_zero Λ ω.val)
  rw [Measure.map_congr (show F =ᵐ[gibbsKernel Γ hΦ Λ ω] G from
    hae.mono fun x hx ↦ Subtype.ext ((hF x hx).trans (hef hx)))]
  refine (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).map_injective ?_
  refine (Measure.map_map measurable_subtypeVal hG).trans ?_
  rw [show Subtype.val ∘ G = f ∘ Subtype.val from rfl,
    ← Measure.map_map hf measurable_subtypeVal, map_val_gibbsKernel, map_val_gibbsKernel]
  exact map_gibbsDistribution_eq hf (hbij.congr hef) fun x hx ↦ by rw [← hef hx, hH x hx]

open scoped Pointwise in
/-- **The specification of an invariant potential is equivariant.** If `Φ_{g • B}(g • x) = Φ_B(x)`
for every `g : Γ`, the Gibbs kernels satisfy `γ_Λ(· | ω) ∘ (g • ·)⁻¹ = γ_{g • Λ}(· | g • ω)`. -/
theorem isEquivariant_gibbsSpecification [DecidableEq I] (hΦ : Φ.IsAbsSummable)
    (hinv : ∀ (g : Γ) (B : Finset I) (x : I → S), Φ (g • B) (fun i ↦ x (g⁻¹ • i)) = Φ B x) :
    (gibbsSpecification Γ hΦ).IsEquivariant := by
  refine Specification.isEquivariant_iff.2 fun g Λ ω ↦ ?_
  simp only [gibbsSpecification_kernel]
  -- The action of `g` on the configurations `I → S`, `(e x) i = x (g⁻¹ • i)`.
  let e : (I → S) ≃ (I → S) := Equiv.piCongrLeft' (fun _ ↦ S) (MulAction.toPerm g)
  have he (x : I → S) (i : I) : e x i = x (g⁻¹ • i) := by simp [e]
  have he' : ⇑e = fun x i ↦ x (g⁻¹ • i) := funext fun x ↦ funext (he x)
  refine map_gibbsKernel_eq (e := e) hΦ hΦ
    (fun ω _ ↦ funext fun i ↦ by rw [he, Subshift.smul_apply]) (e.bijOn fun x ↦ ?_)
    fun x _ ↦ by rw [he', hamiltonian_smul_finset g (hinv g) Λ x]
  simp only [Set.mem_ofPred_eq, he, Subshift.smul_apply]
  refine ⟨fun hx i hi ↦ ?_, fun hx i hi ↦ hx _ fun h ↦ hi (Finset.inv_smul_mem_iff.1 h)⟩
  simpa using hx (g • i) (by rwa [Finset.smul_mem_smul_finset_iff])

end Symmetry

end TauCeti.Potential
