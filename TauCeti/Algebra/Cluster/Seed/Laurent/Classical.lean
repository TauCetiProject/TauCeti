/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.FrozenOrder
public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.WordSpecialization

/-!
# Classical polynomial Laurent phenomenon over commutative rings

For a classical polynomial seed over a commutative ring, every reachable coordinate has a
unique Laurent expansion in the initial chart with nonnegative exponents in the frozen variables.
For any choice of frozen variables to invert, the cluster algebra lies in every reachable chart
algebra and hence in the upper cluster algebra.

## References

* L. Chekhov and M. Shapiro, [*Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*](https://arxiv.org/abs/1111.3963), Theorem 2.5,
  for the generalized Laurent phenomenon.
* T. Nakanishi, [*Structure of seeds in generalized cluster
  algebras*](https://arxiv.org/abs/1409.5967), §2, and T. Nakanishi and D. Rupel,
  [*Companion cluster algebras to a generalized cluster algebra*](https://arxiv.org/abs/1504.06758),
  §3, for the polynomial mutation framework, including reversal of the exchange polynomials.
* S. Fomin and A. Zelevinsky, [*The Laurent phenomenon*](https://arxiv.org/abs/math/0104241),
  for the Laurent argument with formal exchange coefficients.
-/

public section

namespace TauCeti.Seed

open LaurentRing UniversalCoefficientRing

section CommRingLaurent

variable {𝕂 C I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing C] [Fintype I] [DecidableEq I]
  [DecidableEq K] [Semiring B] [Algebra C B] {cC : CoefficientSystem 𝕂 C} {row : K ↪ I}

/-- Every coordinate reachable from a classical polynomial seed over a commutative ring lies in
the initial chart algebra with no frozen coordinates inverted. -/
theorem Reachable.coordinate_mem_chartAlgebra_empty {s t : Seed cC row 1 B}
    (ht : s.Reachable t) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈ s.chartAlgebra ∅ := by
  obtain ⟨t', ht', htt'⟩ := (gaugeEquivalent_toScalarSeed s).exists_reachable ht
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht'
  rw [← s.chartAlgebra_toScalarSeed ∅]
  refine htt'.symm.monomial_mem_of_mem ?_
  rw [← hw.laurentChart_mapRingHom_laurentCoord
    (fun k ↦ (s.toScalarSeed.state.polynomial k).degree) (fun _ ↦ rfl) i]
  apply (s.toScalarSeed.laurentChart_mem_chartAlgebra_iff ∅ _).2
  simpa using mapRingHom_mem_partiallyLaurent _
    (laurentCoord_mem_partiallyLaurent _ _ _ _ w i)

/-- Every coordinate reachable from a classical polynomial seed over a commutative ring lies in
any chart algebra of the initial seed. -/
theorem Reachable.coordinate_mem_chartAlgebra_of_commRing {s t : Seed cC row 1 B}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈ s.chartAlgebra S :=
  s.chartAlgebra_mono (Set.empty_subset S) (ht.coordinate_mem_chartAlgebra_empty i)

/-- Every monomial of a reachable seed over a commutative ring whose mutable exponents are
nonnegative and whose negative frozen exponents lie in `S` belongs to `s.chartAlgebra S`. -/
theorem Reachable.monomial_mem_chartAlgebra_of_commRing {s t : Seed cC row 1 B}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) {a : I →₀ ℤ}
    (hmut : ∀ k, 0 ≤ a (row k))
    (hfrozen : ∀ j (hj : j ∉ Set.range row), a j < 0 → ⟨j, hj⟩ ∈ S) :
    (t.chart.monomial a : B) ∈ s.chartAlgebra S := by
  refine t.chart.monomial_mem_of_coordinate_mem t.isAlt (s.chartAlgebra S)
    (fun i _ ↦ ht.coordinate_mem_chartAlgebra_of_commRing S i) fun i hi ↦ ?_
  have hnot : i ∉ Set.range row := by
    rintro ⟨k, rfl⟩
    exact not_lt_of_ge (hmut k) hi
  rw [ht.frozen_coordinate_eq hnot]
  exact s.inv_coordinate_mem_chartAlgebra S fun _ ↦ hfrozen i hnot hi

/-- A classical polynomial cluster algebra over a commutative ring lies in its upper cluster
algebra. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_commRing (s : Seed cC row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  rintro t ht _ hmem
  obtain ⟨s', hs', k, rfl⟩ := mem_clusterVariables_iff.mp hmem
  exact (ht.symm.trans hs').coordinate_mem_chartAlgebra_of_commRing S (row k)

/-- A classical polynomial cluster algebra over a commutative ring is contained in its initial
chart algebra. -/
theorem clusterAlgebra_le_chartAlgebra_of_commRing (s : Seed cC row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chartAlgebra S :=
  (s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S).trans
    (s.upperClusterAlgebra_le_chartAlgebra_self S)

/-- Every coordinate reachable from a classical polynomial seed over a commutative ring has a
unique finite Laurent expansion with nonnegative exponents in the frozen variables. -/
theorem existsUnique_laurentChart_eq_of_commRing (s : Seed cC row 1 B)
    {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing C I, p ∈ partiallyLaurent C (Set.range row) ∧
      s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  refine ⟨s.laurentChartExpansion ∅ ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩,
    ⟨by simpa using (s.laurentChartExpansion_mem_partiallyLaurent ∅
        ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩), s.laurentChart_laurentChartExpansion ∅ _⟩,
    fun q ⟨_, hq⟩ ↦ ((s.laurentChartExpansion_eq_iff ∅).2 hq).symm⟩

/-- Every coordinate of a reachable classical seed over a commutative ring has a unique finite
expansion in the initial Laurent ring, with uniqueness among all Laurent polynomials. -/
theorem existsUnique_laurentChart_eq (s : Seed cC row 1 B)
    {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing C I, s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  obtain ⟨p, _, hp⟩ := (s.existsUnique_laurentChart_eq_of_commRing ht i).exists
  exact ⟨p, hp, fun q hq ↦ s.laurentChart_injective (hq.trans hp.symm)⟩

end CommRingLaurent

end TauCeti.Seed
