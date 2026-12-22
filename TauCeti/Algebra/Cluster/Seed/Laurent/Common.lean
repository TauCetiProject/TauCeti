/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
public import TauCeti.Algebra.Cluster.Seed.UpperBound.Invariance

import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.Algebra.Cluster.Seed.CentralPrincipalExtension
import TauCeti.Algebra.Cluster.Seed.Specialization.Basic

/-!
# The rank-free common Laurent phenomenon

The central principal extension of a seed in a division ring is admissible and has full
column rank. Applying upper-bound invariance there and setting the added central frozen
coordinates to one gives finite Laurent expansions in the initial chart for the coordinates
of every reachable seed. The chart algebras here invert all frozen coordinates.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, Journal of the
  American Mathematical Society 15 (2002), Theorem 3.1, for the classical statement.
* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Theorem 1.5 and Corollaries 1.9 and 1.12, for the classical upper-bound
  proof and the use of coefficient extension.
* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Theorem 5.1 and Corollary 5.2,
  for the passage from upper-bound invariance to Laurent membership in the quantum case.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Remark 3.2, for the
  identity block that the central principal extension replaces by the degree diagonal.
* L. Bai, X. Chen, M. Ding and F. Xu, *Generalized quantum cluster algebras: The Laurent
  phenomenon and upper bounds*, Theorems 3.1 and 4.9, for the polynomial exchange case.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

private theorem coordinate_mem_chartAlgebra_of_linearIndependent (s : Seed c row u D)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col)
    {t : Seed c row u D} (ht : s.Reachable t) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : D) ∈ s.chartAlgebra Set.univ := by
  have hmem := t.coordinate_mem_upperBound Set.univ i
  rw [s.upperBound_eq_of_reachable hrank ht] at hmem
  exact s.upperBound_le_chartAlgebra Set.univ hmem

private theorem exists_simultaneousPath_centralPrincipalExtension [IsDomain R] [Fintype K]
    (s : Seed c row u D)
    (hrank : LinearIndependent ℚ
      (s.centralPrincipalExtension.state.exchange.matrix.map (Int.castRingHom ℚ)).col)
    {t : Seed c row u D} (ht : s.Reachable t) :
    ∃ t₀, s.centralPrincipalExtension.Reachable t₀ ∧
      Relation.ReflTransGen
        (SimultaneousMutationStepWithin (s.centralPrincipalExtension.chart.eval.range : Set _))
        (s.centralPrincipalExtension, s) (t₀, t) := by
  refine ht.induction_on ⟨s.centralPrincipalExtension, .refl _, .refl⟩
    fun {a b k} _ hab ⟨a₀, ha₀, hpath⟩ ↦ ?_
  have hadm : a₀.Admissible := ha₀.admissible_iff.mpr (admissible_centralPrincipalExtension s)
  have hu : IsUnit (a₀.exchangeElement k) :=
    (admissible_iff_isUnit_exchangeElement a₀).mp hadm k
  obtain ⟨b₀, hb₀⟩ := (a₀.exists_isMutation_iff k).mpr hu
  have hmem : a₀.exchangeElement k ∈ s.centralPrincipalExtension.chart.eval.range := by
    rw [← hb₀.coordinate_eq, ← chartAlgebra_univ_eq_range]
    exact coordinate_mem_chartAlgebra_of_linearIndependent s.centralPrincipalExtension hrank
      (ha₀.trans hb₀.step.reachable) _
  exact ⟨b₀, ha₀.trans hb₀.step.reachable,
    .tail hpath (simultaneousMutationStepWithin_iff.mpr ⟨k, hb₀, hab, hmem⟩)⟩

/-- **Common Laurent phenomenon** (rank-free): for any seed of any coefficient system in a
division ring, every coordinate of every reachable seed lies in the initial chart algebra
with all frozen coordinates inverted. -/
theorem Reachable.coordinate_mem_chartAlgebra {s t : Seed c row u D}
    (ht : s.Reachable t) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : D) ∈ s.chartAlgebra Set.univ := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R D) s.chart.algebraMap_injective
  let : Fintype K := Fintype.ofInjective row row.injective
  have hrank : LinearIndependent ℚ
      (s.centralPrincipalExtension.state.exchange.matrix.map (Int.castRingHom ℚ)).col := by
    simpa only [centralPrincipalExtension_state, Int.coe_castRingHom] using
      s.state.linearIndependent_degreePrincipalExtension
  obtain ⟨t₀, ht₀, hpath⟩ := exists_simultaneousPath_centralPrincipalExtension s hrank ht
  have hmem := coordinate_mem_chartAlgebra_of_linearIndependent s.centralPrincipalExtension
    hrank ht₀ (Sum.inl i)
  rw [chartAlgebra_univ_eq_range] at hmem
  obtain ⟨a, ha⟩ := (AlgHom.mem_range _).mp hmem
  have hspec :=
    s.isCentralFrozenExtension_centralPrincipalExtension.specializeFrozen_coordinates_of_path
      hpath (Sum.inl i) ha
  simp only [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_single] at hspec
  rw [← hspec, chartAlgebra_univ_eq_range]
  rw [← s.chart.specializeFrozen_range s.isCentralFrozenExtension_centralPrincipalExtension.form_eq]
  exact AlgHom.mem_range_self _ a

/-- Over a division ring, every cluster variable belongs to the upper cluster algebra with all
frozen coordinates inverted. -/
theorem clusterVariables_subset_upperClusterAlgebra_univ (s : Seed c row u D) :
    s.clusterVariables ⊆ s.upperClusterAlgebra Set.univ := by
  intro x hx
  obtain ⟨t, ht, k, rfl⟩ := mem_clusterVariables_iff.mp hx
  exact mem_upperClusterAlgebra.mpr fun _ hv ↦
    (hv.symm.trans ht).coordinate_mem_chartAlgebra (row k)

/-- Every monomial of a reachable seed with nonnegative mutable exponents lies in the initial
chart algebra with all frozen coordinates inverted. -/
theorem Reachable.monomial_mem_chartAlgebra {s t : Seed c row u D}
    (ht : s.Reachable t) {a : I →₀ ℤ} (ha : ∀ k, 0 ≤ a (row k)) :
    (t.chart.monomial a : D) ∈ s.chartAlgebra Set.univ :=
  s.upperClusterAlgebra_le_chartAlgebra_self Set.univ
    (clusterAlgebra_le_upperClusterAlgebra_of_subset
      s.clusterVariables_subset_upperClusterAlgebra_univ (ht.monomial_mem_clusterAlgebra ha))

/-- Every monomial of a reachable seed with nonnegative mutable exponents has a unique
finite Laurent expansion in the initial based quantum torus. -/
theorem existsUnique_monomial_laurentExpansion (s : Seed c row u D)
    {t : Seed c row u D} (ht : s.Reachable t) {a : I →₀ ℤ} (ha : ∀ k, 0 ≤ a (row k)) :
    ∃! p : QuantumTorus R (I →₀ ℤ) u s.form, s.chart.eval p = (t.chart.monomial a : D) := by
  have hmem := ht.monomial_mem_chartAlgebra ha
  rw [chartAlgebra_univ_eq_range] at hmem
  exact s.chart.eval_injective.existsUnique_of_mem_range hmem

/-- **Common Laurent theorem**: every coordinate of a reachable seed has a finite Laurent
expansion in the initial based quantum torus. -/
theorem exists_laurentExpansion (s : Seed c row u D)
    {t : Seed c row u D} (ht : s.Reachable t) (i : I) :
    ∃ p : QuantumTorus R (I →₀ ℤ) u s.form,
      s.chart.eval p = (t.chart.monomial (Finsupp.single i 1) : D) :=
  (s.existsUnique_monomial_laurentExpansion ht fun k ↦ by
    rw [Finsupp.single_apply]
    split <;> decide).exists

/-- Every cluster algebra of a seed in a division ring is contained in its upper cluster
algebra with all frozen coordinates inverted. -/
theorem clusterAlgebra_le_upperClusterAlgebra (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra Set.univ := by
  refine (s.clusterAlgebra_mono (Set.subset_univ S)).trans ?_
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff Set.univ]
  intro t ht x hx
  obtain ⟨v, hv, k, rfl⟩ := mem_clusterVariables_iff.mp hx
  exact (ht.symm.trans hv).coordinate_mem_chartAlgebra (row k)

/-- Every cluster algebra of a seed in a division ring is contained in every reachable chart
algebra with all frozen coordinates inverted. -/
theorem clusterAlgebra_le_chartAlgebra (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) {t : Seed c row u D} (ht : s.Reachable t) :
    s.clusterAlgebra S ≤ t.chartAlgebra Set.univ :=
  (s.clusterAlgebra_le_upperClusterAlgebra S).trans
    (s.upperClusterAlgebra_le_chartAlgebra ht Set.univ)

/-- Under full column rank, the upper cluster algebra with all frozen coordinates inverted
agrees with the one-step upper bound. -/
theorem upperClusterAlgebra_eq_upperBound (s : Seed c row u D)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col) :
    s.upperClusterAlgebra Set.univ = s.upperBound Set.univ := by
  rw [upperClusterAlgebra_def, s.upperBound_eq_iInf_chartAlgebra_reachable hrank]

/-- Every cluster algebra of a seed in a division ring is contained in the range of its
initial based chart. -/
theorem clusterAlgebra_le_range (s : Seed c row u D)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chart.eval.range := by
  rw [← chartAlgebra_univ_eq_range]
  exact s.clusterAlgebra_le_chartAlgebra S (.refl s)

end TauCeti.Seed
