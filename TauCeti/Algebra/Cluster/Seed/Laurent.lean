/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Laurent
public import TauCeti.Algebra.Cluster.Seed.Expansion
public import TauCeti.Algebra.Cluster.Seed.Exchange

import TauCeti.Algebra.Ring.Subsemiring.Basic

/-!
# Laurent membership for local seed exchanges

The exchange in direction `k` uses the inverse of `row k` and only nonnegative exponents in all
other coordinates. Thus the new coordinates lie in the initial chart algebra with any choice of
frozen inverses. After a second exchange in a different direction, the inverse needed at that
step is still one of the initial chart's mutable inverses. A repeated direction recovers the
initial coordinates by involutivity. For an arbitrary element of the mutated chart, a power of
the new coordinate clears every occurrence of its inverse into the initial chart.
A Laurent expansion whose supported exponents are zero at `row k` keeps the same coefficients
in the adjacent chart with the same frozen-inverse selection.
For two charts obtained by one mutation each from the initial seed, their intersection lies
in the initial chart if the first exchange element is prime there and does not divide the
second. Each chart algebra is also a skew Laurent extension of its other-coordinate algebra
in any selected mutable coordinate.

## Main results

* `IsMutation.exists_mul_exchangeElement_pow_mem_chartAlgebra` clears denominators after one
  mutation.
* `IsMutation.exists_repr_laurentExpansion_eq_of_support` transfers an expansion supported
  away from the mutated coordinate to the adjacent chart.
* `chartAlgebra_inf_le_of_prime_exchangeElement` gives the prime-factor case of the local
  intersection criterion.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  §2, for the exchange relation.
* S. Fomin, L. Williams and A. Zelevinsky, *Introduction to Cluster Algebras*, Chapter 3,
  for the local denominator-clearing and intersection arguments.
* AxiomMath, *ClusterAlgebras*, commit `c597eceb9b394614005208ea9c62fd4cfff7b589`,
  `ClusterAlgebras/LaurentPhenomenon/ThreeMutations.lean` and `StepOne.lean`, for the local
  Laurent-membership and denominator-clearing arguments in the classical case.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

omit [DecidableEq I] [Fintype I] in
private theorem otherChartExponents_sup_zmultiples (S : Set {i : I // i ∉ Set.range row})
    (k : K) :
    otherChartExponents S k ⊔
      (AddSubgroup.zmultiples (Finsupp.single (row k) (1 : ℤ))).toAddSubmonoid =
      chartExponents row S := by
  classical
  ext a
  rw [AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨b, hb, d, hd, rfl⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hd
    refine add_mem ((mem_otherChartExponents S k).mp hb).1 ((mem_chartExponents S).mpr ?_)
    intro i hi _
    have hne : i ≠ row k := fun h ↦ hi ⟨k, h.symm⟩
    simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hne]
  · intro ha
    refine ⟨a.erase (row k), (mem_otherChartExponents S k).mpr ⟨?_, Finsupp.erase_same⟩,
      Finsupp.single (row k) (a (row k)), ?_, ?_⟩
    · refine (mem_chartExponents S).mpr fun i hi hS ↦ ?_
      have hne : i ≠ row k := fun h ↦ hi ⟨k, h.symm⟩
      simpa only [Finsupp.erase_ne hne] using (mem_chartExponents S).mp ha i hi hS
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨a (row k), Finsupp.smul_single_one _ _⟩
    · rw [add_comm, Finsupp.single_add_erase]

/-- A seed chart is the Laurent extension of its other-coordinate algebra in the
selected mutable coordinate. -/
theorem chartAlgebra_toSubsemiring_eq_laurentAdjoin (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (k : K) :
    (s.chartAlgebra S).toSubsemiring =
      (s.otherChartAlgebra S k).toSubsemiring.laurentAdjoin
        (s.chart.monomial (Finsupp.single (row k) 1)) := by
  rw [otherChartAlgebra_def, s.chart.laurentAdjoin_toSubsemiring_subalgebra,
    otherChartExponents_sup_zmultiples, chartAlgebra_eq_subalgebra]

variable [DecidableEq K] {s t v : Seed c row u B} {k j : K}

/-- Every target coordinate of a mutation lies in the source chart with the chosen frozen
inverses. -/
theorem IsMutation.coordinate_mem_chartAlgebra (h : s.IsMutation k t)
    (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈ s.chartAlgebra S := by
  obtain rfl | hi := eq_or_ne i (row k)
  · rw [h.coordinate_eq]
    exact s.exchangeElement_mem_chartAlgebra S k
  · rw [h.coordinate_eq_of_ne i hi]
    exact s.coordinate_mem_chartAlgebra S i

/-- After one mutation, every exchange element lies in the original chart algebra with any
choice of frozen inverses. -/
theorem IsMutation.exchangeElement_mem_chartAlgebra (h : s.IsMutation k t)
    (S : Set {i : I // i ∉ Set.range row}) (j : K) :
    t.exchangeElement j ∈ s.chartAlgebra S := by
  obtain rfl | hj := eq_or_ne j k
  · rw [h.exchangeElement_eq_coordinate]
    exact s.coordinate_mem_chartAlgebra S (row j)
  · apply t.exchangeElement_mem_of_coordinate_mem j _ (h.coordinate_mem_chartAlgebra S)
    rw [h.coordinate_eq_of_ne _ (fun hij ↦ hj (row.injective hij))]
    exact s.inv_mutable_mem_chartAlgebra S j

/-- Every coordinate after two mutations lies in the original Laurent chart with any chosen
frozen inverses. -/
theorem IsMutation.second_coordinate_mem_chartAlgebra (h : s.IsMutation k t)
    (h' : t.IsMutation j v) (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (v.chart.monomial (Finsupp.single i 1) : B) ∈ s.chartAlgebra S := by
  obtain rfl | hi := eq_or_ne i (row j)
  · rw [h'.coordinate_eq]
    exact h.exchangeElement_mem_chartAlgebra S j
  · rw [h'.coordinate_eq_of_ne i hi]
    exact h.coordinate_mem_chartAlgebra S i

/-- Right multiplication by a sufficiently large power of the exchanged coordinate carries an
element of the mutated chart into the original chart with the same frozen inverses. -/
theorem IsMutation.exists_mul_exchangeElement_pow_mem_chartAlgebra (h : s.IsMutation k t)
    (S : Set {i : I // i ∉ Set.range row}) {x : B} (hx : x ∈ t.chartAlgebra S) :
    ∃ n : ℕ, x * s.exchangeElement k ^ n ∈ s.chartAlgebra S := by
  classical
  obtain ⟨p, ⟨hp, rfl⟩, _⟩ := (t.mem_chartAlgebra_iff_existsUnique_expansion S).mp hx
  let n := p.support.sup fun a ↦ (-(a (row k))).toNat
  refine ⟨n, ?_⟩
  rw [← h.coordinate_eq, t.chart.val_monomial_pow t.isAlt, ← Nat.cast_smul_eq_nsmul ℤ,
    Finsupp.smul_single_one, Finsupp.sum, Finset.sum_mul]
  refine (s.chartAlgebra S).sum_mem fun a ha ↦ ?_
  rw [smul_mul_assoc, t.chart.val_monomial_mul]
  refine (s.chartAlgebra S).smul_mem ((s.chartAlgebra S).smul_mem ?_ _) _
  refine t.chart.monomial_mem_of_coordinate_mem t.isAlt _
    (fun i _ ↦ h.coordinate_mem_chartAlgebra S i) fun i hi ↦ ?_
  have hik : i ≠ row k := by
    rintro rfl
    have hn : (-(a (row k))).toNat ≤ n := Finset.le_sup (f := fun b ↦ (-(b (row k))).toNat) ha
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    omega
  rw [h.coordinate_eq_of_ne i hik]
  refine s.inv_coordinate_mem_chartAlgebra S fun hm ↦ ?_
  by_contra hS
  have hnonneg := (mem_chartExponents S).1 (hp ha) i hm hS
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hik, add_zero] at hi
  exact (not_lt_of_ge hnonneg) hi

omit [Semiring B] [Algebra R B] in
/-- The intersection of two charts obtained by one mutation each from the initial seed lies
in the initial chart if the first exchange element is prime there and does not divide the
second. -/
theorem chartAlgebra_inf_le_of_prime_exchangeElement {D : Type*} [CommSemiring D] [Algebra R D]
    {s t v : Seed c row u D} {k j : K} (hk : s.IsMutation k t) (hj : s.IsMutation j v)
    (S : Set {i : I // i ∉ Set.range row})
    (hp : Prime (⟨s.exchangeElement k, s.exchangeElement_mem_chartAlgebra S k⟩ : s.chartAlgebra S))
    (hn : ¬ (⟨s.exchangeElement k, s.exchangeElement_mem_chartAlgebra S k⟩ : s.chartAlgebra S) ∣
      ⟨s.exchangeElement j, s.exchangeElement_mem_chartAlgebra S j⟩) :
    t.chartAlgebra S ⊓ v.chartAlgebra S ≤ s.chartAlgebra S := by
  intro x hx
  obtain ⟨ht, hv⟩ := Algebra.mem_inf.mp hx
  obtain ⟨n, hnmem⟩ := hk.exists_mul_exchangeElement_pow_mem_chartAlgebra S ht
  obtain ⟨m, hmmem⟩ := hj.exists_mul_exchangeElement_pow_mem_chartAlgebra S hv
  exact (s.chartAlgebra S).toSubsemiring.mem_of_mul_prime_pow_mem_of_mul_mem hp
    (hk.isUnit_exchangeElement.isRegular.right) (fun hd ↦ hn (hp.dvd_of_dvd_pow hd)) hnmem hmmem

/-- A Laurent expansion supported off the mutated coordinate is valid in the adjacent chart
with the same coefficients and the same selection of frozen inverses. -/
theorem IsMutation.exists_repr_laurentExpansion_eq_of_support (h : s.IsMutation k t)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S)
    (hoff : ∀ a ∈ ((QuantumTorus.basis u s.form).repr (s.laurentExpansion S x)).support,
      a (row k) = 0) :
    ∃ hx : (x : B) ∈ t.chartAlgebra S,
      (QuantumTorus.basis u t.form).repr (t.laurentExpansion S ⟨x, hx⟩) =
        (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x) := by
  let p := (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x)
  let q := (QuantumTorus.basis u t.form).repr.symm p
  have he : t.chart.eval q = (x : B) := by
    have hc := s.chart.eval_repr_symm_eq_of_eqOn t.chart p
      (fun a ha ↦ (h.monomial_eq_of_apply_eq_zero (hoff a ha)).symm)
    simpa only [p, q, LinearEquiv.symm_apply_apply, s.eval_laurentExpansion] using hc.symm
  have hx : (x : B) ∈ t.chartAlgebra S := by
    rw [← he, t.eval_mem_chartAlgebra_iff]
    simpa only [q, LinearEquiv.apply_symm_apply, p, ← s.eval_mem_chartAlgebra_iff,
      s.eval_laurentExpansion] using x.property
  refine ⟨hx, ?_⟩
  have hq : t.laurentExpansion S ⟨x, hx⟩ = q := t.laurentExpansion_eq_iff.mpr he
  rw [hq]
  exact (QuantumTorus.basis u t.form).repr.apply_symm_apply p

end TauCeti.Seed
