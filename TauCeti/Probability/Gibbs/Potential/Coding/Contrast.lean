/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Gibbs.Potential.Coding.Basic
public import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Data.Finset.Update
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Pseudolikelihood and coding contrasts

Let `Φ : Θ → Potential I E` be a family of potentials indexed by a parameter `θ`, with a priori
measure `ρ` on the spin space `E`, and let `π_i(y | ω; θ)` be the single-site density
`(Φ θ).singleSiteDensity ρ i ω y`. For a finite window `D` of sites, a coding set `C` and a
configuration `ω`, this file defines

* the log-pseudolikelihood `pseudoLogLik Φ ρ D θ ω = ∑_{i ∈ D} log π_i(ω_i | ω; θ)`;
* the coding log-likelihood `codingLogLik Φ ρ C D θ ω`, the same sum over the sites of `C ∩ D`;
* for `Θ = ℝ^ι` with `ι` finite, the conditional information `codingInformation Φ ρ C D θ ω`,
  the sum over `C ∩ D` of the covariance matrices of the scores `∇_θ log π_i(y | ω; θ)` under
  the single-site laws.

For a nearest-neighbour potential `Φ θ`, the pseudolikelihood depends on `ω` only through the
spins in `D` and at their neighbours. The pseudolikelihood is the sum of the coding
log-likelihoods of the fibres of any map `c` on the sites, such as the colour classes of a
colouring of the graph. Suppose further that the sites are countable, `ρ` is nonzero and
σ-finite, and `Φ θ` is admissible. If `C ∩ D` is independent, the coding log-likelihood is
the conditional log-likelihood of the spins in `C ∩ D` given the others: the law of these spins
under the Gibbs distribution in `C ∩ D` has the density `exp (codingLogLik Φ ρ C D θ ·)` with
respect to the product of copies of `ρ` (Besag's coding likelihood). The conditional information
is positive semidefinite when the scores are square integrable.

## Main definitions

* `TauCeti.Potential.pseudoLogLik`, `TauCeti.Potential.codingLogLik`,
  `TauCeti.Potential.codingInformation`.

## Main results

* `TauCeti.Potential.codingLogLik_eq_pseudoLogLik`, `TauCeti.Potential.codingLogLik_univ`: the
  coding log-likelihood is the pseudolikelihood over `C ∩ D`.
* `TauCeti.Potential.pseudoLogLik_congr`: locality of the pseudolikelihood of a
  nearest-neighbour potential.
* `TauCeti.Potential.pseudoLogLik_eq_sum_codingLogLik`: the decomposition of the
  pseudolikelihood into the coding log-likelihoods of the fibres of a map on the sites.
* `TauCeti.Potential.map_restrict_gibbsDistributionWith_eq_withDensity_codingLogLik`: for an
  admissible nearest-neighbour potential on countably many sites and a nonzero σ-finite `ρ`,
  the coding log-likelihood is the conditional log-density of the spins in `C ∩ D` when this
  set is independent.
* `TauCeti.Potential.posSemidef_codingInformation`: the conditional information is positive
  semidefinite for square-integrable scores.

## References

* J. Besag, *Spatial interaction and the statistical analysis of lattice systems*, J. Roy.
  Statist. Soc. Ser. B 36 (1974), §6.1, p. 211.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), §5.4.2, p. 191,
  and §5.4.3, pp. 198–199.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, CRC Press
  (2019), p. 64.
-/

public section

noncomputable section

open MeasureTheory Function
open scoped ENNReal

namespace TauCeti.Potential

variable {I E Θ : Type*} [MeasurableSpace E] [DecidableEq I]

/-! ### The contrasts -/

/-- The log-pseudolikelihood `∑_{i ∈ D} log π_i(ω_i | ω; θ)` of the configuration `ω` over the
window `D`, where `π_i(· | ω; θ)` is the single-site density of `Φ θ` at `i`. -/
def pseudoLogLik (Φ : Θ → Potential I E) (ρ : Measure E) (D : Finset I) (θ : Θ) (ω : I → E) :
    ℝ :=
  ∑ i ∈ D, Real.log ((Φ θ).singleSiteDensity ρ i ω (ω i))

theorem pseudoLogLik_def (Φ : Θ → Potential I E) (ρ : Measure E) (D : Finset I) (θ : Θ)
    (ω : I → E) :
    pseudoLogLik Φ ρ D θ ω = ∑ i ∈ D, Real.log ((Φ θ).singleSiteDensity ρ i ω (ω i)) := by
  rfl

/-- The coding log-likelihood `∑_{i ∈ C ∩ D} log π_i(ω_i | ω; θ)` of the configuration `ω` over
the sites of the coding set `C` in the window `D`. -/
def codingLogLik (Φ : Θ → Potential I E) (ρ : Measure E) (C : Set I) [DecidablePred (· ∈ C)]
    (D : Finset I) (θ : Θ) (ω : I → E) : ℝ :=
  ∑ i ∈ D with i ∈ C, Real.log ((Φ θ).singleSiteDensity ρ i ω (ω i))

theorem codingLogLik_def (Φ : Θ → Potential I E) (ρ : Measure E) (C : Set I)
    [DecidablePred (· ∈ C)] (D : Finset I) (θ : Θ) (ω : I → E) :
    codingLogLik Φ ρ C D θ ω =
      ∑ i ∈ D with i ∈ C, Real.log ((Φ θ).singleSiteDensity ρ i ω (ω i)) := by
  rfl

/-- The conditional information of the coding sites in `D`: the sum over `i ∈ C ∩ D` of the
covariance matrices of the scores `y ↦ ∇_θ log π_i(y | ω; θ)` under the single-site laws
`π_i(· | ω; θ) ρ`. -/
def codingInformation {ι : Type*} [Fintype ι] (Φ : EuclideanSpace ℝ ι → Potential I E)
    (ρ : Measure E) (C : Set I) [DecidablePred (· ∈ C)] (D : Finset I) (θ : EuclideanSpace ℝ ι)
    (ω : I → E) : Matrix ι ι ℝ :=
  ∑ i ∈ D with i ∈ C, TauCeti.covMatrix (((Φ θ).singleSiteLaw ρ i ω).map fun y ↦
    gradient (fun θ' ↦ Real.log ((Φ θ').singleSiteDensity ρ i (update ω i y) y)) θ)

theorem codingInformation_def {ι : Type*} [Fintype ι] (Φ : EuclideanSpace ℝ ι → Potential I E)
    (ρ : Measure E) (C : Set I) [DecidablePred (· ∈ C)] (D : Finset I)
    (θ : EuclideanSpace ℝ ι) (ω : I → E) :
    codingInformation Φ ρ C D θ ω =
      ∑ i ∈ D with i ∈ C, TauCeti.covMatrix (((Φ θ).singleSiteLaw ρ i ω).map fun y ↦
        gradient (fun θ' ↦ Real.log ((Φ θ').singleSiteDensity ρ i (update ω i y) y)) θ) := by
  rfl

variable {Φ : Θ → Potential I E} {ρ : Measure E} {C : Set I} [DecidablePred (· ∈ C)]
  {D : Finset I} {θ : Θ}

/-- The coding log-likelihood over `C` in the window `D` is the pseudolikelihood over the sites of
`C ∩ D`. -/
theorem codingLogLik_eq_pseudoLogLik (ω : I → E) :
    codingLogLik Φ ρ C D θ ω = pseudoLogLik Φ ρ {i ∈ D | i ∈ C} θ ω := by
  rw [codingLogLik_def, pseudoLogLik_def]

open scoped Finset in
/-- If the two single-site densities at the observed spins in `C ∩ D` are at least `c`
and differ by at most `c * δ`, the normalised sums of log densities differ by at most `δ`. -/
theorem abs_inv_mul_codingLogLik_sub_le {α α' : Θ} {ω : I → E} {c δ : ℝ}
    (hδ : 0 ≤ δ) (hα : ∀ i ∈ D, i ∈ C → c ≤ (Φ α).singleSiteDensity ρ i ω (ω i))
    (hα' : ∀ i ∈ D, i ∈ C → c ≤ (Φ α').singleSiteDensity ρ i ω (ω i))
    (h : ∀ i ∈ D, i ∈ C →
      |(Φ α).singleSiteDensity ρ i ω (ω i) - (Φ α').singleSiteDensity ρ i ω (ω i)| ≤ c * δ) :
    |(#{i ∈ D | i ∈ C} : ℝ)⁻¹ * codingLogLik Φ ρ C D α ω -
      (#{i ∈ D | i ∈ C} : ℝ)⁻¹ * codingLogLik Φ ρ C D α' ω| ≤ δ := by
  have hsum : |codingLogLik Φ ρ C D α ω - codingLogLik Φ ρ C D α' ω| ≤ #{i ∈ D | i ∈ C} * δ := by
    rw [codingLogLik_def, codingLogLik_def, ← Finset.sum_sub_distrib, ← nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_)
    obtain ⟨hiD, hiC⟩ := Finset.mem_filter.1 hi
    rcases le_or_gt c 0 with hc | hc
    · have heq := sub_eq_zero.mp (abs_nonpos_iff.mp
        ((h i hiD hiC).trans (mul_nonpos_of_nonpos_of_nonneg hc hδ)))
      rwa [heq, sub_self, abs_zero]
    exact le_of_mul_le_mul_left ((Real.mul_abs_log_sub_log_le (hα i hiD hiC) (hα' i hiD hiC)).trans
      (h i hiD hiC)) hc
  rw [← mul_sub, abs_mul, abs_inv, Nat.abs_cast]
  exact inv_mul_le_of_le_mul₀ (Nat.cast_nonneg _) hδ hsum

/-- With every site a coding site, the coding log-likelihood is the pseudolikelihood. -/
@[simp]
theorem codingLogLik_univ (ω : I → E) :
    codingLogLik Φ ρ Set.univ D θ ω = pseudoLogLik Φ ρ D θ ω := by
  rw [codingLogLik_eq_pseudoLogLik, Finset.filter_true_of_mem fun _ _ ↦ Set.mem_univ _]

/-- **Locality of the pseudolikelihood.** If `Φ θ` is a nearest-neighbour potential for the graph
`G`, the pseudolikelihood over `D` depends on the configuration only through the spins at the
sites of `D` and at their neighbours. -/
theorem pseudoLogLik_congr {G : SimpleGraph I} (hnn : (Φ θ).IsNearestNeighbour G) {ω η : I → E}
    (h₁ : ∀ i ∈ D, ω i = η i) (h₂ : ∀ i ∈ D, ∀ j, G.Adj i j → ω j = η j) :
    pseudoLogLik Φ ρ D θ ω = pseudoLogLik Φ ρ D θ η := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h₁ i hi, singleSiteDensity_eq_of_eqOn_neighborSet ρ hnn i (h₂ i hi)]

/-- **Decomposition into coding contrasts.** For every map `c` from the sites to a type of
colours, the pseudolikelihood over `D` is the sum, over the colours taken in `D`, of the coding
log-likelihoods of the colour classes `{i | c i = k}`. For a colouring of the graph, these
classes are coding sets. -/
theorem pseudoLogLik_eq_sum_codingLogLik {α : Type*} [DecidableEq α] (c : I → α) (ω : I → E) :
    pseudoLogLik Φ ρ D θ ω = ∑ k ∈ D.image c, codingLogLik Φ ρ {i | c i = k} D θ ω := by
  simp only [codingLogLik_def, Set.mem_ofPred_eq]
  exact (Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem c hi) _).symm

/-! ### Conditional likelihood and information -/

/-- **The coding likelihood.** Let `Φ θ` be an admissible nearest-neighbour potential for the
graph `G` on countably many sites, with a σ-finite nonzero a priori measure `ρ`, and suppose
`C ∩ D` is independent. Under the Gibbs distribution `γ_{C ∩ D}(· | ω)`, the spins in `C ∩ D`
have the density `ζ ↦ exp (codingLogLik Φ ρ C D θ (ζ ω_{(C ∩ D)ᶜ}))` with respect to the product
of copies of `ρ`. -/
theorem map_restrict_gibbsDistributionWith_eq_withDensity_codingLogLik [Countable I]
    [SigmaFinite ρ] [NeZero ρ] {G : SimpleGraph I} (hΦ : (Φ θ).IsAdmissible ρ)
    (hnn : (Φ θ).IsNearestNeighbour G)
    (hΛ : G.IsIndepSet (↑({i ∈ D | i ∈ C} : Finset I) : Set I)) (ω : I → E) :
    ((Φ θ).gibbsDistributionWith ρ {i ∈ D | i ∈ C} ω).map (Finset.restrict {i ∈ D | i ∈ C}) =
      (Measure.pi fun _ : ({i ∈ D | i ∈ C} : Finset I) ↦ ρ).withDensity fun ζ ↦
        ENNReal.ofReal (Real.exp (codingLogLik Φ ρ C D θ (updateFinset ω {i ∈ D | i ∈ C} ζ))) := by
  set Λ : Finset I := {i ∈ D | i ∈ C}
  rw [map_restrict_gibbsDistributionWith_of_isIndepSet ρ hΦ hnn hΛ ω,
    funext fun i : Λ ↦ singleSiteLaw_def (Φ θ) ρ i ω,
    pi_withDensity (fun _ : Λ ↦ ρ) fun i : Λ ↦
      ((Φ θ).measurable_singleSiteDensity ρ (hΦ.measurable_hamiltonian {i.val}) ω).ennreal_ofReal]
  congr 1
  funext ζ
  rw [codingLogLik_eq_pseudoLogLik, pseudoLogLik_def, ← Finset.sum_coe_sort Λ, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  -- the neighbours of a site of the independent set `Λ` lie outside `Λ`
  rw [updateFinset_apply_of_mem i.property, singleSiteDensity_eq_of_eqOn_neighborSet ρ hnn i
      (ω := updateFinset ω Λ ζ) (η := ω) fun j hj ↦
        updateFinset_apply_of_notMem fun hjΛ ↦ hΛ i.property hjΛ (G.ne_of_adj hj) hj,
    Real.exp_log (singleSiteDensity_pos _ _ _ (hΦ.partitionFunctionWith_ne_zero _ _)
      (hΦ.partitionFunctionWith_ne_top _ _))]

/-- **The conditional information is positive semidefinite** when the scores
`y ↦ ∇_θ log π_i(y | ω; θ)` of the coding sites in `D` are square integrable under the
single-site laws. -/
theorem posSemidef_codingInformation {ι : Type*} [Fintype ι]
    {Φ : EuclideanSpace ℝ ι → Potential I E}
    {θ : EuclideanSpace ℝ ι} {ω : I → E}
    (h : ∀ i ∈ D, i ∈ C → MemLp id 2 (((Φ θ).singleSiteLaw ρ i ω).map fun y ↦
      gradient (fun θ' ↦ Real.log ((Φ θ').singleSiteDensity ρ i (update ω i y) y)) θ)) :
    (codingInformation Φ ρ C D θ ω).PosSemidef :=
  Matrix.posSemidef_sum _ fun i hi ↦
    posSemidef_covMatrix _ (h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)

end TauCeti.Potential
