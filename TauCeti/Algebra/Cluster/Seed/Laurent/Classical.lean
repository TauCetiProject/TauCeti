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
algebra and hence in the upper cluster algebra. The two algebras agree if the upper cluster algebra
lies in the image of an algebra whose generators map into the cluster algebra.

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
  rw [← hw.laurentChart_mapRingHom_laurentCoordOf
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

/-- If the upper cluster algebra of a classical polynomial seed over a commutative ring lies in the
image of `A` and an algebra generating family of `A` lies in the cluster algebra, then the cluster
algebra equals the upper cluster algebra. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_adjoin_eq_top {A : Type*} [CommSemiring A]
    [Algebra C A] [Algebra A B] [IsScalarTower C A B] (s : Seed cC row 1 B)
    (S : Set {i : I // i ∉ Set.range row})
    (hle : s.upperClusterAlgebra S ≤ (IsScalarTower.toAlgHom C A B).range)
    {T : Set A} (hT : Algebra.adjoin C T = ⊤)
    (hmem : ∀ r ∈ T, algebraMap A B r ∈ s.clusterAlgebra S) :
    s.clusterAlgebra S = s.upperClusterAlgebra S := by
  have hAU := s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S
  rw [s.clusterAlgebra_eq_range_of_adjoin_eq_top S (hAU.trans hle) hT hmem,
    s.upperClusterAlgebra_eq_range_of_adjoin_eq_top S hle hT fun r hr ↦ hAU (hmem r hr)]

/-- A classical polynomial cluster algebra over a commutative ring is contained in its initial
chart algebra. -/
theorem clusterAlgebra_le_chartAlgebra_of_commRing (s : Seed cC row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chartAlgebra S :=
  (s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S).trans
    (s.upperClusterAlgebra_le_chartAlgebra_self S)

/-- The unique finite Laurent representative of a reachable coordinate in the initial classical
chart. -/
noncomputable def classicalLaurentExpansion (s : Seed cC row 1 B) {t : Seed cC row 1 B}
    (ht : s.Reachable t) (i : I) : LaurentRing C I :=
  s.laurentChartExpansion ∅ ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩

/-- Only mutable variables can have negative exponents in a classical coordinate expansion. -/
theorem classicalLaurentExpansion_mem_partiallyLaurent (s : Seed cC row 1 B)
    {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I) :
    s.classicalLaurentExpansion ht i ∈ partiallyLaurent C (Set.range row) := by
  simpa only [classicalLaurentExpansion, Set.image_empty, Set.union_empty] using
    s.laurentChartExpansion_mem_partiallyLaurent ∅ ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩

/-- Evaluating the classical Laurent expansion recovers the reachable coordinate. -/
@[simp]
theorem laurentChart_classicalLaurentExpansion (s : Seed cC row 1 B) {t : Seed cC row 1 B}
    (ht : s.Reachable t) (i : I) :
    s.laurentChart (s.classicalLaurentExpansion ht i) =
      (t.chart.monomial (Finsupp.single i 1) : B) :=
  s.laurentChart_laurentChartExpansion ∅ _

/-- The classical Laurent expansion is uniquely determined by evaluating to the coordinate. -/
theorem classicalLaurentExpansion_unique (s : Seed cC row 1 B) {t : Seed cC row 1 B}
    (ht : s.Reachable t) (i : I) {p : LaurentRing C I}
    (hp : s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B)) :
    p = s.classicalLaurentExpansion ht i :=
  s.laurentChart_injective (hp.trans (s.laurentChart_classicalLaurentExpansion ht i).symm)

/-- In its own chart, an initial coordinate expands to the corresponding Laurent variable. -/
@[simp]
theorem classicalLaurentExpansion_refl (s : Seed cC row 1 B) (i : I) :
    s.classicalLaurentExpansion (.refl s) i = LaurentRing.X i := by
  symm
  exact s.classicalLaurentExpansion_unique (.refl s) i (s.laurentChart_X i)

/-- Transporting a classical seed along an injective ambient algebra map preserves all Laurent
representatives of reachable coordinates. -/
@[simp]
theorem classicalLaurentExpansion_map {D' : Type*} [Semiring D'] [Algebra C D']
    (s : Seed cC row 1 B) {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I)
    (f : B →ₐ[C] D') (hf : Function.Injective f) :
    (s.map f hf).classicalLaurentExpansion (ht.map f hf) i =
      s.classicalLaurentExpansion ht i := by
  unfold classicalLaurentExpansion
  rw [← s.laurentChartExpansion_map f hf ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩]
  congr 1
  exact Subtype.ext (by simp only [map_monomial, Units.coe_map, AlgHom.coe_toMonoidHom])

/-- Equal initial and target Laurent charts give equal Laurent expansions. -/
theorem classicalLaurentExpansion_eq_of_laurentChart_eq
    {s₁ s₂ t₁ t₂ : Seed cC row 1 B} (ht₁ : s₁.Reachable t₁) (ht₂ : s₂.Reachable t₂)
    (hchart_s : s₁.laurentChart = s₂.laurentChart)
    (hchart_t : t₁.laurentChart = t₂.laurentChart) (i : I) :
    s₁.classicalLaurentExpansion ht₁ i = s₂.classicalLaurentExpansion ht₂ i := by
  apply s₁.laurentChart_injective
  rw [s₁.laurentChart_classicalLaurentExpansion, hchart_s,
    s₂.laurentChart_classicalLaurentExpansion]
  simpa only [laurentChart_X] using DFunLike.congr_fun hchart_t (LaurentRing.X i)

/-- Every coordinate reachable from a classical polynomial seed over a commutative ring has a
unique finite Laurent expansion with nonnegative exponents in the frozen variables. -/
theorem existsUnique_mem_partiallyLaurent_and_laurentChart_eq (s : Seed cC row 1 B)
    {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing C I, p ∈ partiallyLaurent C (Set.range row) ∧
      s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  exact ⟨s.classicalLaurentExpansion ht i,
    ⟨s.classicalLaurentExpansion_mem_partiallyLaurent ht i,
      s.laurentChart_classicalLaurentExpansion ht i⟩,
    fun _ hq ↦ s.classicalLaurentExpansion_unique ht i hq.2⟩

/-- Every coordinate of a reachable classical seed over a commutative ring has a unique finite
expansion in the initial Laurent ring, with uniqueness among all Laurent polynomials. -/
theorem existsUnique_laurentChart_eq (s : Seed cC row 1 B)
    {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing C I, s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  obtain ⟨p, _, hp⟩ := (s.existsUnique_mem_partiallyLaurent_and_laurentChart_eq ht i).exists
  exact ⟨p, hp, fun q hq ↦ s.laurentChart_injective (hq.trans hp.symm)⟩

end CommRingLaurent

end TauCeti.Seed
