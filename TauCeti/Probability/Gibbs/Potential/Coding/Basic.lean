/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Gibbs.Potential.SingleSite
import TauCeti.Data.Finset.Update
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The coding lemma for Gibbs distributions

Let `Φ` be a nearest-neighbour potential (`TauCeti.Potential.IsNearestNeighbour`) for a graph `G`
on the sites, with an a priori measure `ρ` on the spin space, and let `Λ` be a finite independent
set of `G` (a *coding set*). Given the configuration `ω` outside `Λ`, the spins in `Λ` are
independent under the Gibbs distribution `γ_Λ(· | ω)`, each with its single-site law
`TauCeti.Potential.singleSiteLaw`: the Gibbs distribution in `Λ` is the image of the product of
the single-site laws under `ζ ↦ ζ ω_{Λᶜ}`.

The reason is that a set with nonzero energy is a clique of `G` and meets `Λ` in at most one site,
so `H_Λ(ζ ω_{Λᶜ}) = ∑_{i ∈ Λ} H_{{i}}(ζ_i ω_{-i})`
(`TauCeti.Potential.IsNearestNeighbour.hamiltonian_updateFinset_eq_sum`). The Boltzmann weight
factorises over the sites of `Λ`, hence so does the partition function, and the density of
`γ_Λ(· | ω)` with respect to `ρ^Λ` is the product of the single-site densities.

This is the factorisation that the coding estimator of Besag rests on: on a coding set the
conditional likelihood of the spins given the rest of the configuration is the product of the
single-site conditional likelihoods.

## Main statements

* `TauCeti.Potential.partitionFunctionWith_eq_prod_of_isIndepSet`: `Z_Λ(ω) = ∏_{i ∈ Λ} Z_{{i}}(ω)`.
* `TauCeti.Potential.gibbsDistributionWith_eq_map_pi_of_isIndepSet`: the coding lemma,
  `γ_Λ(· | ω)` is the image of `∏_{i ∈ Λ} π_i(· | ω)` under `ζ ↦ ζ ω_{Λᶜ}`.
* `TauCeti.Potential.map_restrict_gibbsDistributionWith_of_isIndepSet`: the joint law of the spins
  in `Λ` under `γ_Λ(· | ω)` is the product of the single-site laws.
* `TauCeti.Potential.iIndepFun_gibbsDistributionWith_of_isIndepSet` and
  `TauCeti.Potential.map_eval_gibbsDistributionWith_of_isIndepSet`: the spins in `Λ` are
  independent under `γ_Λ(· | ω)`, and the spin at `i ∈ Λ` has the single-site law at `i`.
* `DependsOn.apply_updateFinset_of_isIndepSet` and
  `TauCeti.Potential.singleSiteLaw_updateFinset_of_isIndepSet`: a function of the spin at `i ∈ Λ`
  and its neighbours, and the single-site law at `i`, do not see the other spins of `Λ`.
* `TauCeti.Potential.gibbsKernelWith_eq_map_pi_of_isIndepSet`: the coding lemma for the kernels
  of the Gibbsian specification on the full shift.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1, p. 211.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), §5.4.3, p. 194.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Potential

variable {I E : Type*} [MeasurableSpace E] [DecidableEq I] {Φ : Potential I E}
  {ρ : Measure E} {G : SimpleGraph I} {Λ : Finset I}

/-- On an independent set, the Boltzmann weight `exp (-H_Λ(ζ ω_{Λᶜ}))` of an admissible
nearest-neighbour potential is the product over `i ∈ Λ` of the single-site weights
`exp (-H_{{i}}(ζ_i ω_{-i}))`. -/
private theorem ofReal_exp_neg_hamiltonian_updateFinset_eq_prod (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) (ζ : Λ → E) :
    ENNReal.ofReal (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ))) =
      ∏ i : Λ, ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i.val} (update ω i (ζ i)))) := by
  rw [hnn.hamiltonian_updateFinset_eq_sum hΛ fun i _ ↦ hΦ.summable {i} _, ← Finset.sum_neg_distrib,
    Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]

omit [MeasurableSpace E] in
/-- A function of the spin at a site `i` of an independent set `Λ` and of the spins at the
neighbours of `i` does not see the other spins of `Λ`: at the configuration `ζ ω_{Λᶜ}` it has the
same value as at `ζ_i ω_{-i}`. -/
theorem _root_.DependsOn.apply_updateFinset_of_isIndepSet {β : Type*} {h : (I → E) → β}
    (hΛ : G.IsIndepSet (Λ : Set I)) {i : I} (hi : i ∈ Λ)
    (hh : DependsOn h (insert i (G.neighborSet i))) (ω : I → E) (ζ : Λ → E) :
    h (updateFinset ω Λ ζ) = h (update ω i (ζ ⟨i, hi⟩)) := by
  refine hh fun j hj ↦ ?_
  rcases mem_insert_iff.1 hj with rfl | hj
  · rw [updateFinset_apply_of_mem hi, update_self]
  · rw [SimpleGraph.mem_neighborSet] at hj
    rw [updateFinset_apply_of_notMem fun hjΛ ↦ hΛ hi hjΛ hj.ne hj, update_of_ne hj.ne']

variable (ρ) in
/-- For a nearest-neighbour potential, the single-site law at a site of an independent set `Λ`
does not depend on the spins in `Λ`. -/
theorem singleSiteLaw_updateFinset_of_isIndepSet (hnn : Φ.IsNearestNeighbour G)
    (hΛ : G.IsIndepSet (Λ : Set I)) {i : I} (hi : i ∈ Λ) (ω : I → E) (ζ : Λ → E) :
    Φ.singleSiteLaw ρ i (updateFinset ω Λ ζ) = Φ.singleSiteLaw ρ i ω :=
  singleSiteLaw_eq_of_eqOn_neighborSet ρ hnn i fun _ hj ↦
    updateFinset_apply_of_notMem fun hjΛ ↦ hΛ hi hjΛ hj.ne hj

variable [Countable I] (ρ) [SigmaFinite ρ]

/-- **The partition function of an independent set factorises.** For an admissible
nearest-neighbour potential and an independent set `Λ` of the graph,
`Z_Λ(ω) = ∏_{i ∈ Λ} Z_{{i}}(ω)`. -/
theorem partitionFunctionWith_eq_prod_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    Φ.partitionFunctionWith ρ Λ ω = ∏ i ∈ Λ, Φ.partitionFunctionWith ρ {i} ω := by
  rw [partitionFunctionWith_def, ← Finset.prod_coe_sort Λ]
  simp_rw [ofReal_exp_neg_hamiltonian_updateFinset_eq_prod hΦ hnn hΛ ω,
    partitionFunctionWith_singleton]
  exact lintegral_fintype_prod_eq_prod _ fun i : Λ ↦
    (hΦ.measurable_ofReal_exp_neg_hamiltonian {i.val}).comp (measurable_update ω)

variable [NeZero ρ]

/-- **The coding lemma.** For an admissible nearest-neighbour potential and a finite independent
set `Λ` of the graph, the Gibbs distribution `γ_Λ(· | ω)` is the image of the product of the
single-site laws `π_i(· | ω)`, `i ∈ Λ`, under `ζ ↦ ζ ω_{Λᶜ}`: given the configuration off `Λ`, the
spins in `Λ` are independent with their single-site laws. -/
theorem gibbsDistributionWith_eq_map_pi_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    Φ.gibbsDistributionWith ρ Λ ω =
      (Measure.pi fun i : Λ ↦ Φ.singleSiteLaw ρ i ω).map (updateFinset ω Λ) := by
  set Z : I → ℝ≥0∞ := fun i ↦ Φ.partitionFunctionWith ρ {i} ω
  set w : I → E → ℝ≥0∞ := fun i y ↦ ENNReal.ofReal (Real.exp (-Φ.hamiltonian {i} (update ω i y)))
  have hZ₀ (i : I) : Z i ≠ 0 := hΦ.partitionFunctionWith_ne_zero {i} ω
  have hZ (i : I) : Z i ≠ ∞ := hΦ.partitionFunctionWith_ne_top {i} ω
  -- each single-site law is `ρ` with the density `Z_{{i}}(ω)⁻¹ w_i`
  have hlaw (i : I) : Φ.singleSiteLaw ρ i ω = ρ.withDensity ((Z i)⁻¹ • w i) := by
    rw [singleSiteLaw_eq_smul, withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (hZ₀ i))]
  have : ∀ i : Λ, SigmaFinite (ρ.withDensity ((Z i)⁻¹ • w i)) := fun i ↦ by
    rw [← hlaw]
    have := Φ.isProbabilityMeasure_singleSiteLaw ρ (hZ₀ i) (hZ i)
    infer_instance
  have hw (i : I) : Measurable (w i) :=
    (hΦ.measurable_ofReal_exp_neg_hamiltonian {i}).comp (measurable_update ω)
  rw [funext fun i : Λ ↦ hlaw i,
    pi_withDensity (f := fun i : Λ ↦ (Z i)⁻¹ • w i) _ fun i ↦ (hw i).const_smul _,
    gibbsDistributionWith_def,
    ← Measure.map_smul _ (measurable_updateFinset (X := fun _ : I ↦ E)).aemeasurable,
    ← withDensity_smul' _ _
      (ENNReal.inv_ne_top.2 (hΦ.partitionFunctionWith_ne_zero Λ ω))]
  -- the two densities agree: both are the Boltzmann weight over `∏_{i ∈ Λ} Z_{{i}}(ω)`
  congr 2
  funext ζ
  rw [Pi.smul_apply, smul_eq_mul, partitionFunctionWith_eq_prod_of_isIndepSet ρ hΦ hnn hΛ,
    ← Finset.prod_coe_sort Λ,
    ENNReal.prod_inv_distrib (f := fun i : Λ ↦ Z i) fun i _ j _ _ ↦ Or.inl (hZ₀ i),
    ofReal_exp_neg_hamiltonian_updateFinset_eq_prod hΦ hnn hΛ, ← Finset.prod_mul_distrib]
  simp only [Pi.smul_apply, smul_eq_mul, w]

/-- **The joint law of the spins in a coding set.** For an admissible nearest-neighbour potential
and a finite independent set `Λ` of the graph, the spins in `Λ` have the product of the
single-site laws as their joint law under `γ_Λ(· | ω)`. -/
theorem map_restrict_gibbsDistributionWith_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    (Φ.gibbsDistributionWith ρ Λ ω).map (Finset.restrict Λ) =
      Measure.pi fun i : Λ ↦ Φ.singleSiteLaw ρ i ω := by
  rw [gibbsDistributionWith_eq_map_pi_of_isIndepSet ρ hΦ hnn hΛ,
    Measure.map_map (Finset.measurable_restrict (X := fun _ : I ↦ E) Λ)
      (measurable_updateFinset (X := fun _ : I ↦ E)),
    show Λ.restrict ∘ updateFinset ω Λ = id from funext fun ζ ↦ restrict_updateFinset ω ζ,
    Measure.map_id]

/-- **The single-site marginal on a coding set.** For an admissible nearest-neighbour potential, a
finite independent set `Λ` of the graph and `i ∈ Λ`, the spin at `i` has the single-site law at
`i` under `γ_Λ(· | ω)`. -/
theorem map_eval_gibbsDistributionWith_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) {i : I}
    (hi : i ∈ Λ) :
    (Φ.gibbsDistributionWith ρ Λ ω).map (fun x ↦ x i) = Φ.singleSiteLaw ρ i ω := by
  have (j : Λ) : IsProbabilityMeasure (Φ.singleSiteLaw ρ j ω) :=
    Φ.isProbabilityMeasure_singleSiteLaw ρ (hΦ.partitionFunctionWith_ne_zero _ _)
      (hΦ.partitionFunctionWith_ne_top _ _)
  rw [gibbsDistributionWith_eq_map_pi_of_isIndepSet ρ hΦ hnn hΛ,
    Measure.map_map (measurable_pi_apply i) (measurable_updateFinset (X := fun _ : I ↦ E)),
    show (fun x : I → E ↦ x i) ∘ updateFinset ω Λ = fun ζ : Λ → E ↦ ζ ⟨i, hi⟩ from
      funext fun ζ ↦ updateFinset_apply_of_mem hi,
    (measurePreserving_eval (fun j : Λ ↦ Φ.singleSiteLaw ρ j ω) ⟨i, hi⟩).map_eq]

/-- **Conditional independence on a coding set.** For an admissible nearest-neighbour potential
and a finite independent set `Λ` of the graph, the spins at the sites of `Λ` are independent under
`γ_Λ(· | ω)`. -/
theorem iIndepFun_gibbsDistributionWith_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : I → E) :
    iIndepFun (fun (i : Λ) (x : I → E) ↦ x i) (Φ.gibbsDistributionWith ρ Λ ω) := by
  have := isProbabilityMeasure_gibbsDistributionWith ρ hΦ Λ ω
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_pi_apply _).aemeasurable]
  simp_rw [map_eval_gibbsDistributionWith_of_isIndepSet ρ hΦ hnn hΛ ω (Subtype.prop _)]
  exact map_restrict_gibbsDistributionWith_of_isIndepSet ρ hΦ hnn hΛ ω

variable (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace E]

/-- **The coding lemma on the full shift.** For an admissible nearest-neighbour potential and a
finite independent set `Λ` of the graph, the kernel `γ_Λ(· | ω)` of the Gibbsian specification is
the image of the product of the single-site laws `π_i(· | ω)`, `i ∈ Λ`, under `ζ ↦ ζ ω_{Λᶜ}`. -/
theorem gibbsKernelWith_eq_map_pi_of_isIndepSet (hΦ : Φ.IsAdmissible ρ)
    (hnn : Φ.IsNearestNeighbour G) (hΛ : G.IsIndepSet (Λ : Set I)) (ω : (⊤ : Subshift Γ I E)) :
    gibbsKernelWith Γ hΦ Λ ω =
      (Measure.pi fun i : Λ ↦ Φ.singleSiteLaw ρ i ω.val).map
        fun ζ ↦ (⟨updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ : (⊤ : Subshift Γ I E)) := by
  have hmk : Measurable fun ζ : Λ → E ↦
      (⟨updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ : (⊤ : Subshift Γ I E)) :=
    measurable_updateFinset.subtype_mk
  ext C hC
  have hC' : MeasurableSet (Subtype.val '' C) :=
    (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).measurableSet_image.2 hC
  rw [gibbsKernelWith_apply, gibbsDistributionWith_eq_map_pi_of_isIndepSet ρ hΦ hnn hΛ,
    Measure.map_apply measurable_updateFinset hC', Measure.map_apply hmk hC]
  congr 1
  ext ζ
  simp

end TauCeti.Potential
