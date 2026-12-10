/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.FrozenOrder

import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Cluster.Seed.Gauge

/-!
# Polynomial Laurent phenomenon over commutative rings and universal specialization

Over an arbitrary commutative ring `C`, any scalar-coefficient polynomial seed data whose degree
function is `r` is the specialization of the universal polynomial exchange data along
`TauCeti.UniversalCoefficientRing.specialize`. Mapping the universal Laurent coordinates
`TauCeti.UniversalCoefficientRing.laurentCoord` coefficientwise along this specialization produces
the coordinates reached along any admitted mutation word in any ambient `C`-semiring.

Because universal Laurent coordinates have only nonnegative exponents in the frozen variables and
coefficientwise specialization preserves the partial Laurent subalgebra, every reachable coordinate
of any polynomial seed over `C` (and, by gauge invariance, of any coefficient system over `C`)
belongs to the initial chart algebra with no frozen coordinates inverted. Consequently
`s.clusterAlgebra S ≤ s.upperClusterAlgebra S` holds over any commutative ring, possibly with zero
divisors. Moreover, for generating admissible seeds over `C`, all mutation words exist and the
base-changed map `C ⊗_{R_univ} A_{R_univ,S} →ₐ[C] A_{C,S}` is a surjective `C`-algebra
homomorphism.

## Main results

* `TauCeti.Seed.IsMutationWord.laurentChart_mapRingHom_laurentCoord`: specializing the universal
  Laurent coordinates recovers the coordinates reached along any admitted mutation word.
* `TauCeti.Seed.Reachable.coordinate_mem_chartAlgebra_empty`: every coordinate reachable from a
  seed over a commutative ring lies in `s.chartAlgebra ∅`.
* `TauCeti.Seed.clusterAlgebra_le_upperClusterAlgebra_of_commRing`: every polynomial cluster
  algebra over a commutative ring lies in its upper cluster algebra.
* `TauCeti.Seed.existsUnique_laurentExpansion_of_commRing`: unique finite Laurent expansions with
  nonnegative frozen exponents over any commutative ring.
* `TauCeti.Seed.isTotal_isGenerating_admissible`: generating admissible seeds form a total class
  under mutation.
* `TauCeti.UniversalCoefficientRing.baseChangeSpecializeClusterAlgebra` and
  `TauCeti.UniversalCoefficientRing.baseChangeSpecializeClusterAlgebra_surjective`: the
  base-change specialization surjection from the universal polynomial cluster algebra.
-/

public section

noncomputable section

namespace TauCeti.UniversalCoefficientRing

open LaurentRing

/-- Specializing the universal exchange datum at the degrees of `d` recovers `d`. -/
@[simp]
theorem map_exchangeData_specialize_of_degree_eq {K I C : Type*} [CommRing C] {row : K ↪ I}
    (d : ExchangeData C row) (r : K → ℕ) (hdeg : ∀ k, (d.polynomial k).degree = r k) :
    (exchangeData d.exchange r (fun k ↦ hdeg k ▸ (d.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ d.degree_dvd i k)).map
        (specialize d.polynomial hdeg).toMonoidWithZeroHom = d := by
  apply ExchangeData.ext
  · simp
  · funext k
    exact ExchangePolynomial.ext (by simp [hdeg k]) fun l _ ↦ by simp

end TauCeti.UniversalCoefficientRing

namespace TauCeti.Seed

open LaurentRing UniversalCoefficientRing

section WordSpecialization

private theorem mapRingHom_algebraMap {R C K : Type*} [CommSemiring R] [CommSemiring C]
    (φ : R →+* C) (u : R) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) φ (algebraMap R (LaurentRing R K) u) =
      algebraMap C (LaurentRing C K) (φ u) := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AddMonoidAlgebra.mapRingHom_single]
  rfl

private theorem laurentChart_aeval_mapRingHom_laurentCoord_eq
    {I K B C : Type*} [CommRing C] [Semiring B] [Algebra C B] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {s t' : Seed (CoefficientSystem.trivial C) row 1 B}
    (r : K → ℕ) (hdeg : ∀ k, (s.state.polynomial k).degree = r k) (w : List K)
    (ih : ∀ i : I,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w i)) =
        (t'.chart.monomial (Finsupp.single i 1) : B))
    (n : I →₀ ℕ) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      (∏ a : I, laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w a ^ n a)) =
      (t'.chart.monomial (n.mapRange Nat.cast rfl) : B) := by
  let φ := specialize s.state.polynomial hdeg
  let f₁ : MvPolynomial I C →ₐ[C] B :=
    s.laurentChart.comp (MvPolynomial.aeval (fun a ↦
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ
        (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w a)))
  let f₂ : MvPolynomial I C →ₐ[C] B :=
    t'.laurentChart.comp (MvPolynomial.aeval (fun a ↦ (LaurentRing.X a : LaurentRing C I)))
  have hfeq : f₁ = f₂ := MvPolynomial.algHom_ext fun a ↦ by simp [f₁, f₂, φ, ih]
  have hmon := congrArg (fun f : MvPolynomial I C →ₐ[C] B ↦ f (MvPolynomial.monomial n 1)) hfeq
  have h1 : f₁ (MvPolynomial.monomial n 1) = s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ
      (∏ a : I, laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w a ^ n a)) := by
    simp [f₁, MvPolynomial.monomial_eq, map_prod]
  have hae : MvPolynomial.aeval (fun a : I ↦ (LaurentRing.X a : LaurentRing C I)) =
      (MvPolynomial.toLaurent : MvPolynomial I C →ₐ[C] LaurentRing C I) :=
    MvPolynomial.algHom_ext fun a ↦ by simp
  have h2 : f₂ (MvPolynomial.monomial n 1) =
      (t'.chart.monomial (n.mapRange Nat.cast rfl) : B) := by
    simp [f₂, hae, MvPolynomial.toLaurent_monomial]
  exact h1.symm.trans (hmon.trans h2)

private theorem isMutationWord_laurentChart_term
    {I K B C : Type*} [CommRing C] [Semiring B] [Algebra C B] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {s t' : Seed (CoefficientSystem.trivial C) row 1 B}
    (r : K → ℕ) (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (w : List K) (k : K) (hw : s.IsMutationWord w t') (l : ℕ)
    (ih : ∀ i : I,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w i)) =
        (t'.chart.monomial (Finsupp.single i 1) : B)) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      ((((exchangeData s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).mutationWord
          (CoefficientSystem.trivial _) w).polynomial k).coeff l •
        ∏ a : I, laurentCoord s.state.exchange r
          (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w a ^
          (((exchangeData s.state.exchange r
            (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
            (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).mutationWord
              (CoefficientSystem.trivial _) w).exchangeExponent k l a +
            Finsupp.single (row k) 1 a).toNat)) =
      ((t'.state.polynomial k).coeff l •
        (t'.chart.monomial (t'.state.exchangeExponent k l) : B)) *
        (t'.chart.monomial (Finsupp.single (row k) 1) : B) := by
  let φ := specialize s.state.polynomial hdeg
  let hr : ∀ j, 0 < r j := fun j ↦ hdeg j ▸ (s.state.polynomial j).degree_pos
  let hd : ∀ i j, (r j : ℤ) ∣ s.state.exchange.matrix i j :=
    fun i j ↦ hdeg j ▸ s.state.degree_dvd i j
  have hstate : ((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).map φ.toMonoidWithZeroHom = t'.state := by
    rw [ExchangeData.map_mutationWord_trivial, map_exchangeData_specialize_of_degree_eq,
      hw.state_eq]
  have hdeg' : (((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).polynomial k).degree = (t'.state.polynomial k).degree := by
    have hs := congrArg (fun d : ExchangeData C row ↦ (d.polynomial k).degree) hstate
    simp only [ExchangeData.map_polynomial, ExchangePolynomial.degree_map] at hs
    exact hs
  have hcoeff : φ ((((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).polynomial k).coeff l) =
      (t'.state.polynomial k).coeff l := by
    have hs := congrArg (fun d : ExchangeData C row ↦ (d.polynomial k).coeff l) hstate
    simp only [ExchangeData.map_polynomial, ExchangePolynomial.coeff_map,
      RingHom.coe_toMonoidWithZeroHom] at hs
    exact hs
  have hmat : (((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).exchange.matrix) = t'.state.exchange.matrix := by
    have hs := congrArg (fun d : ExchangeData C row ↦ d.exchange.matrix) hstate
    simp only [ExchangeData.map_exchange] at hs
    exact hs
  let n : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a ↦
    (((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).exchangeExponent k l a + Finsupp.single (row k) 1 a).toNat
  have hexp : n.mapRange Nat.cast rfl =
      t'.state.exchangeExponent k l + Finsupp.single (row k) 1 := by
    ext a
    have hexp' := ((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).exchangeExponent_congr hmat hdeg' l
    have hnn := ((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).exchangeExponent_add_single_nonneg k l a
    rw [Finsupp.add_apply] at hnn
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm,
      Int.toNat_of_nonneg hnn, n]
    rw [← hexp']
  rw [Algebra.smul_def, map_mul, map_mul, mapRingHom_algebraMap, AlgHom.commutes, hcoeff,
    ← Algebra.smul_def, smul_mul_assoc, t'.chart.val_monomial_mul, one_zpow, Units.val_one,
    one_smul, ← hexp, ← laurentChart_aeval_mapRingHom_laurentCoord_eq r hdeg w ih n]
  simp [n]

private theorem isMutationWord_laurentChart_step
    {I K B C : Type*} [CommRing C] [Semiring B] [Algebra C B] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {s t' t : Seed (CoefficientSystem.trivial C) row 1 B}
    (r : K → ℕ) (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (w : List K) (k : K) (hw : s.IsMutationWord w t') (hmut : t'.IsMutation k t)
    (ih : ∀ i : I,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w i)) =
        (t'.chart.monomial (Finsupp.single i 1) : B)) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) (w ++ [k]) (row k))) =
      (t.chart.monomial (Finsupp.single (row k) 1) : B) := by
  let φ := specialize s.state.polynomial hdeg
  let hr : ∀ j, 0 < r j := fun j ↦ hdeg j ▸ (s.state.polynomial j).degree_pos
  let hd : ∀ i j, (r j : ℤ) ∣ s.state.exchange.matrix i j :=
    fun i j ↦ hdeg j ▸ s.state.degree_dvd i j
  have hmul := congrArg (fun p ↦ s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ p))
    (laurentCoord_append_singleton_mul s.state.exchange r hr hd w k)
  have hstate : ((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).map φ.toMonoidWithZeroHom = t'.state := by
    rw [ExchangeData.map_mutationWord_trivial, map_exchangeData_specialize_of_degree_eq,
      hw.state_eq]
  have htdeg : (t'.state.polynomial k).degree = r k := by
    have hs := congrArg (fun d : ExchangeData C row ↦ (d.polynomial k).degree) hstate
    simp only [ExchangeData.map_polynomial, ExchangePolynomial.degree_map,
      ExchangeData.degree_mutationWord, exchangeData_polynomial, degree_polynomial] at hs
    exact hs.symm
  have hleft : s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ
        (laurentCoord s.state.exchange r hr hd (w ++ [k]) (row k))) *
      (t'.chart.monomial (Finsupp.single (row k) 1) : B) =
      t'.exchangeElement k * (t'.chart.monomial (Finsupp.single (row k) 1) : B) := by
    conv_lhs => rw [← ih (row k)]
    rw [← map_mul, ← map_mul, hmul, map_sum, map_sum, t'.exchangeElement_def,
      Finset.sum_mul, htdeg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simpa [CoefficientSystem.trivial_toScalar] using
      isMutationWord_laurentChart_term r hdeg w k hw l ih
  rw [hmut.coordinate_eq]
  exact (t'.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel hleft

/-- Coefficientwise specialization of the universal Laurent coordinates evaluates to the reached
seed coordinates along every admitted mutation word over any commutative ring `C`. -/
theorem IsMutationWord.laurentChart_mapRingHom_laurentCoord
    {I K B C : Type*} [CommRing C] [Semiring B] [Algebra C B] [Fintype I] [DecidableEq I]
    [DecidableEq K] {row : K ↪ I} {s t : Seed (CoefficientSystem.trivial C) row 1 B}
    (r : K → ℕ) (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    {w : List K} (h : s.IsMutationWord w t) (i : I) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w i)) =
      (t.chart.monomial (Finsupp.single i 1) : B) := by
  induction w using List.reverseRecOn generalizing t i with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp h
    simp
  | append_singleton w k ih =>
    obtain ⟨t', hw, hkw⟩ := isMutationWord_append_iff.mp h
    have hmut : t'.IsMutation k t := isMutationWord_singleton_iff.mp hkw
    by_cases hi : i = row k
    · subst hi
      exact isMutationWord_laurentChart_step r hdeg w k hw hmut (ih hw)
    · rw [laurentCoord_append_singleton_of_ne _ _ _ _ w hi, ih hw i,
        congrArg Units.val (hmut.coordinate_eq_of_ne i hi)]

end WordSpecialization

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
  exact laurentChart_mem_chartAlgebra_of_mem_partiallyLaurent s.toScalarSeed
    (mapRingHom_mem_partiallyLaurent _ (laurentCoord_mem_partiallyLaurent _ _ _ _ w i))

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

/-- Over an arbitrary commutative ring, the cluster algebra is contained in the initial chart
algebra. -/
theorem clusterAlgebra_le_chartAlgebra_of_commRing (s : Seed cC row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chartAlgebra S := by
  refine (s.clusterAlgebra_le_iff S (s.chartAlgebra S)).mpr ⟨?_, ?_, ?_⟩
  · exact fun t ht k ↦ ht.coordinate_mem_chartAlgebra_of_commRing S (row k)
  · exact fun j ↦ s.coordinate_mem_chartAlgebra S j.val
  · exact fun j hj ↦ s.inv_frozen_mem_chartAlgebra S j hj

/-- Over an arbitrary commutative ring, every polynomial cluster algebra is contained in its upper
cluster algebra. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_commRing (s : Seed cC row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  rintro t ht _ hmem
  obtain ⟨s', hs', k, rfl⟩ := mem_clusterVariables_iff.mp hmem
  exact (ht.symm.trans hs').coordinate_mem_chartAlgebra_of_commRing S (row k)

/-- Every coordinate reachable from a classical polynomial seed over a commutative ring has a
unique finite Laurent expansion with nonnegative exponents in the frozen variables. -/
theorem existsUnique_laurentExpansion_of_commRing (s : Seed cC row 1 B)
    {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing C I, p ∈ partiallyLaurent C (Set.range row) ∧
      s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  refine ⟨s.laurentChartExpansion ∅ ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩,
    ⟨s.laurentChartExpansion_mem_partiallyLaurent _, s.laurentChart_laurentChartExpansion ∅ _⟩,
    fun q ⟨_, hq⟩ ↦ s.laurentChart_injective ?_⟩
  rw [hq, s.laurentChart_laurentChartExpansion]

/-- Over a commutative ring, generating admissible classical seeds are closed under mutation in
every direction, so all mutation words succeed. -/
theorem isTotal_isGenerating_admissible :
    IsTotal {s : Seed cC row 1 B | s.IsGenerating ∧ s.Admissible} where
  isUnit_exchangeElement := fun {_} ⟨hs, ha⟩ k ↦ hs.isUnit_exchangeElement ha k
  mem_of_isMutation := fun {_ _ _} ⟨hs, ha⟩ hmut ↦
    ⟨hmut.isGenerating hs, hmut.admissible_iff.mpr ha⟩

/-- Every finite mutation word starting at a generating admissible seed over a commutative ring
defines a reachable seed. -/
theorem IsGenerating.exists_isMutationWord {s : Seed cC row 1 B} (hs : s.IsGenerating)
    (ha : s.Admissible) (w : List K) : ∃ t, s.IsMutationWord w t :=
  ⟨(isTotal_isGenerating_admissible.mutationWord ⟨s, hs, ha⟩ w).val,
    isTotal_isGenerating_admissible.isMutationWord_mutationWord ⟨s, hs, ha⟩ w⟩

end CommRingLaurent

end TauCeti.Seed

namespace TauCeti.UniversalCoefficientRing

open LaurentRing

section BaseChange

open scoped TensorProduct

variable {C I K B : Type*} [CommRing C] [Fintype I] [DecidableEq I] [DecidableEq K]
  [Semiring B] [Algebra C B] {row : K ↪ I}

private noncomputable def specializationPullback
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B) :
    Subalgebra (UniversalCoefficientRing r)
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I)) where
  carrier := { x | ∃ hx : x ∈ (seed s.state.exchange r
      (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S,
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
      ((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).laurentChartExpansion S ⟨x, hx⟩)) ∈ A }
  zero_mem' := ⟨zero_mem _, by
    have h0 : (⟨0, zero_mem _⟩ : (seed s.state.exchange r
        (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S) = 0 := rfl
    rw [h0, map_zero, map_zero, map_zero]
    exact zero_mem A⟩
  one_mem' := ⟨one_mem _, by
    have h1 : (⟨1, one_mem _⟩ : (seed s.state.exchange r
        (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S) = 1 := rfl
    rw [h1, map_one, map_one, map_one]
    exact one_mem A⟩
  add_mem' := fun {a b} ⟨hx, hxA⟩ ⟨hy, hyA⟩ ↦ ⟨add_mem hx hy, by
    have hadd : (⟨a + b, add_mem hx hy⟩ : (seed s.state.exchange r
        (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S) = ⟨a, hx⟩ + ⟨b, hy⟩ := rfl
    rw [hadd, map_add, map_add, map_add]
    exact add_mem hxA hyA⟩
  mul_mem' := fun {a b} ⟨hx, hxA⟩ ⟨hy, hyA⟩ ↦ ⟨mul_mem hx hy, by
    have hmul : (⟨a * b, mul_mem hx hy⟩ : (seed s.state.exchange r
        (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S) = ⟨a, hx⟩ * ⟨b, hy⟩ := rfl
    rw [hmul, map_mul, map_mul, map_mul]
    exact mul_mem hxA hyA⟩
  algebraMap_mem' u := ⟨Subalgebra.algebraMap_mem _ u, by
    have heq : ((seed s.state.exchange r
        (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).laurentChartExpansion S
        ⟨algebraMap _ _ u, Subalgebra.algebraMap_mem _ u⟩) = algebraMap _ _ u :=
      AlgHom.commutes _ u
    rw [heq, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AddMonoidAlgebra.mapRingHom_single]
    exact (by
      rw [show AddMonoidAlgebra.single (0 : I →₀ ℤ) (specialize s.state.polynomial hdeg u) =
        algebraMap C (LaurentRing C I) (specialize s.state.polynomial hdeg u) from rfl,
        s.laurentChart.commutes]
      exact algebraMap_mem A _)⟩

private theorem specializationPullback_mem_of_word
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B)
    (hm : ∀ w : List K, ∀ t' : Seed (CoefficientSystem.trivial _) row 1 _,
      (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).IsMutationWord w t' →
      ∀ k, s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w (row k))) ∈ A)
    (hf : ∀ j : {i : I // i ∉ Set.range row},
      (s.chart.monomial (Finsupp.single j.val 1) : B) ∈ A)
    (hi : ∀ j : {i : I // i ∉ Set.range row}, j ∈ S →
      (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ A) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S ≤
      specializationPullback s r hdeg S A := by
  let hr : ∀ k, 0 < r k := fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos
  let hd : ∀ i k, (r k : ℤ) ∣ s.state.exchange.matrix i k :=
    fun i k ↦ hdeg k ▸ s.state.degree_dvd i k
  let s₀ := seed s.state.exchange r hr hd
  refine (s₀.clusterAlgebra_le_iff S _).mpr ⟨fun t' ht' k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht'
    have hmem : (t'.chart.monomial (Finsupp.single (row k) 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈ s₀.chartAlgebra S :=
      ht'.coordinate_mem_chartAlgebra_of_commRing S (row k)
    refine ⟨hmem, ?_⟩
    have hcoord : s₀.laurentChartExpansion S ⟨_, hmem⟩ =
        laurentCoord s.state.exchange r hr hd w (row k) := by
      apply s₀.laurentChart_injective
      rw [s₀.laurentChart_laurentChartExpansion,
        laurentChart_laurentCoord_of_isMutationWord s.state.exchange r hr hd hw (row k)]
    rw [hcoord]
    exact hm w t' hw k
  · refine ⟨s₀.coordinate_mem_chartAlgebra S j.val, ?_⟩
    rw [s₀.laurentChartExpansion_coordinate S j.val, LaurentRing.X_def,
      AddMonoidAlgebra.mapRingHom_single, map_one, ← LaurentRing.X_def, s.laurentChart_X]
    exact hf j
  · refine ⟨s₀.inv_frozen_mem_chartAlgebra S j hj, ?_⟩
    have hneg : Finsupp.single j.val (-1 : ℤ) = -(Finsupp.single j.val 1) := by
      rw [Finsupp.single_neg]
    rw [s₀.laurentChartExpansion_inv_frozen S hj, AddMonoidAlgebra.mapRingHom_single, map_one,
      s.laurentChart_single, one_smul, hneg, ← s.chart.monomial_inv s.isAlt]
    exact hi j hj

private noncomputable def specializeToSubalgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B)
    (hle : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S ≤
      specializationPullback s r hdeg S A) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →+* A where
  toFun x := ⟨s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
      (specialize s.state.polynomial hdeg)
      ((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).laurentChartExpansion S
        ⟨x.val, (hle x.property).1⟩)), (hle x.property).2⟩
  map_one' := Subtype.ext (by
    dsimp only
    have h1 : (⟨((1 : (seed s.state.exchange r
        (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S)).val,
        (hle ((1 : (seed s.state.exchange r _ _).clusterAlgebra S)).property).1⟩ :
        (seed s.state.exchange r _ _).chartAlgebra S) = 1 := rfl
    rw [h1, map_one, map_one, map_one]
    rfl)
  map_mul' x y := Subtype.ext (by
    dsimp only
    have hmul : (⟨(x * y).val, (hle (x * y).property).1⟩ :
        (seed s.state.exchange r _ _).chartAlgebra S) =
        ⟨x.val, (hle x.property).1⟩ * ⟨y.val, (hle y.property).1⟩ := rfl
    rw [hmul, map_mul, map_mul, map_mul]
    rfl)
  map_zero' := Subtype.ext (by
    dsimp only
    have h0 : (⟨((0 : (seed s.state.exchange r
        (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S)).val,
        (hle ((0 : (seed s.state.exchange r _ _).clusterAlgebra S)).property).1⟩ :
        (seed s.state.exchange r _ _).chartAlgebra S) = 0 := rfl
    rw [h0, map_zero, map_zero, map_zero]
    rfl)
  map_add' x y := Subtype.ext (by
    dsimp only
    have hadd : (⟨(x + y).val, (hle (x + y).property).1⟩ :
        (seed s.state.exchange r _ _).chartAlgebra S) =
        ⟨x.val, (hle x.property).1⟩ + ⟨y.val, (hle y.property).1⟩ := rfl
    rw [hadd, map_add, map_add, map_add]
    rfl)

/-- Every universal polynomial cluster algebra specializes into the chart algebra of any
polynomial seed with the same matrix and degrees over any commutative ring. -/
noncomputable def specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →+* s.chartAlgebra S :=
  specializeToSubalgebra s r hdeg S (s.chartAlgebra S) <|
    specializationPullback_mem_of_word s r hdeg S (s.chartAlgebra S)
      (fun w _ _ k ↦ s.chartAlgebra_mono (Set.empty_subset S)
        (Seed.laurentChart_mem_chartAlgebra_of_mem_partiallyLaurent s
          (mapRingHom_mem_partiallyLaurent _
            (laurentCoord_mem_partiallyLaurent _ _ _ _ w (row k)))))
      (fun j ↦ s.coordinate_mem_chartAlgebra S j.val)
      (fun j hj ↦ s.inv_frozen_mem_chartAlgebra S j hj)

/-- Evaluating `specializeClusterAlgebraToChart` expands through the universal Laurent chart and
coefficientwise specialization. -/
@[simp]
theorem val_specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    ((specializeClusterAlgebraToChart s r hdeg S x : s.chartAlgebra S) : B) =
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).laurentChartExpansion S
          ⟨x.val, (seed s.state.exchange r _ _).clusterAlgebra_le_chartAlgebra_of_commRing S
            x.property⟩)) := by
  rfl

/-- Taking the Laurent chart expansion of a specialized element equals applying the coefficientwise
specialization homomorphism to its universal Laurent chart expansion. -/
@[simp]
theorem laurentChartExpansion_specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    s.laurentChartExpansion S (specializeClusterAlgebraToChart s r hdeg S x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).laurentChartExpansion S
          ⟨x.val, (seed s.state.exchange r _ _).clusterAlgebra_le_chartAlgebra_of_commRing S
            x.property⟩) := by
  apply s.laurentChart_injective
  rw [s.laurentChart_laurentChartExpansion, val_specializeClusterAlgebraToChart]

/-- `specializeClusterAlgebraToChart` specializes scalars along `specialize`. -/
@[simp]
theorem specializeClusterAlgebraToChart_algebraMap
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (u : UniversalCoefficientRing r) :
    specializeClusterAlgebraToChart s r hdeg S (algebraMap _ _ u) =
      algebraMap C (s.chartAlgebra S) (specialize s.state.polynomial hdeg u) := by
  apply s.laurentChartExpansion_injective S
  simp [AddMonoidAlgebra.coe_algebraMap]

/-- Given a seed over `C` admitting all finite mutation words, the universal polynomial cluster
algebra specializes onto `s.clusterAlgebra S`. -/
noncomputable def specializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →+* s.clusterAlgebra S :=
  specializeToSubalgebra s r hdeg S (s.clusterAlgebra S) <|
    specializationPullback_mem_of_word s r hdeg S (s.clusterAlgebra S)
      (fun w _ _ k ↦ by
        obtain ⟨t, ht⟩ := hwords w
        rw [ht.laurentChart_mapRingHom_laurentCoord r hdeg (row k)]
        exact Seed.mutable_coordinate_mem_clusterAlgebra ht.reachable S k)
      (fun j ↦ s.frozen_coordinate_mem_clusterAlgebra S j)
      (fun j hj ↦ s.inv_frozen_mem_clusterAlgebra S hj)

/-- Evaluating `specializeClusterAlgebra` in `B` agrees with `specializeClusterAlgebraToChart`. -/
@[simp]
theorem val_specializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    ((specializeClusterAlgebra s r hdeg hwords S x : s.clusterAlgebra S) : B) =
      ((specializeClusterAlgebraToChart s r hdeg S x : s.chartAlgebra S) : B) := by
  rfl

/-- `specializeClusterAlgebra` sends scalars through `specialize`. -/
@[simp]
theorem specializeClusterAlgebra_algebraMap
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) (u : UniversalCoefficientRing r) :
    specializeClusterAlgebra s r hdeg hwords S (algebraMap _ _ u) =
      algebraMap C (s.clusterAlgebra S) (specialize s.state.polynomial hdeg u) := by
  apply Subtype.ext
  rw [val_specializeClusterAlgebra]
  exact congrArg Subtype.val (specializeClusterAlgebraToChart_algebraMap s r hdeg S u)

/-- `specializeClusterAlgebra` maps each universal reached coordinate along `w` to the
corresponding reached coordinate along `w` in `s.clusterAlgebra S`. -/
theorem specializeClusterAlgebra_coordinate
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) {w : List K}
    {t₀ : Seed (CoefficientSystem.trivial _) row 1 _}
    {t : Seed (CoefficientSystem.trivial C) row 1 B}
    (ht₀ : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).IsMutationWord w t₀)
    (ht : s.IsMutationWord w t) (i : I) :
    specializeClusterAlgebra s r hdeg hwords S
      ⟨(t₀.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)),
        Seed.coordinate_mem_clusterAlgebra ht₀.reachable S i⟩ =
      ⟨(t.chart.monomial (Finsupp.single i 1) : B),
        Seed.coordinate_mem_clusterAlgebra ht.reachable S i⟩ := by
  let hr : ∀ k, 0 < r k := fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos
  let hd : ∀ i k, (r k : ℤ) ∣ s.state.exchange.matrix i k :=
    fun i k ↦ hdeg k ▸ s.state.degree_dvd i k
  let s₀ := seed s.state.exchange r hr hd
  apply Subtype.ext
  rw [val_specializeClusterAlgebra, val_specializeClusterAlgebraToChart]
  have hmem : (t₀.chart.monomial (Finsupp.single i 1) :
      FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈ s₀.chartAlgebra S :=
    ht₀.reachable.coordinate_mem_chartAlgebra_of_commRing S i
  have hcoord : s₀.laurentChartExpansion S ⟨_, hmem⟩ =
      laurentCoord s.state.exchange r hr hd w i := by
    apply s₀.laurentChart_injective
    rw [s₀.laurentChart_laurentChartExpansion,
      laurentChart_laurentCoord_of_isMutationWord s.state.exchange r hr hd ht₀ i]
  dsimp only
  rw [hcoord]
  exact ht.laurentChart_mapRingHom_laurentCoord r hdeg i

/-- `specializeClusterAlgebra` maps each inverted universal frozen coordinate to the
corresponding inverted frozen coordinate of `s`. -/
theorem specializeClusterAlgebra_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    specializeClusterAlgebra s r hdeg hwords S
      ⟨(((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chart.monomial
          (Finsupp.single j.val 1))⁻¹ : _),
        Seed.inv_frozen_mem_clusterAlgebra _ S hj⟩ =
      ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩ := by
  let hr : ∀ k, 0 < r k := fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos
  let hd : ∀ i k, (r k : ℤ) ∣ s.state.exchange.matrix i k :=
    fun i k ↦ hdeg k ▸ s.state.degree_dvd i k
  let s₀ := seed s.state.exchange r hr hd
  apply Subtype.ext
  rw [val_specializeClusterAlgebra, val_specializeClusterAlgebraToChart]
  have hneg : Finsupp.single j.val (-1 : ℤ) = -(Finsupp.single j.val 1) := by
    rw [Finsupp.single_neg]
  rw [show (s₀.laurentChartExpansion S ⟨_, _⟩ : LaurentRing (UniversalCoefficientRing r) I) =
      s₀.laurentChartExpansion S ⟨_, s₀.inv_frozen_mem_chartAlgebra S j hj⟩ from rfl,
    s₀.laurentChartExpansion_inv_frozen S hj, AddMonoidAlgebra.mapRingHom_single, map_one,
    s.laurentChart_single, one_smul, hneg, ← s.chart.monomial_inv s.isAlt]

/-- Base-changing the universal polynomial cluster algebra to `C` yields a `C`-algebra
homomorphism onto `s.clusterAlgebra S`. -/
noncomputable def baseChangeSpecializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    [Algebra (UniversalCoefficientRing r) C]
    (hφ : algebraMap (UniversalCoefficientRing r) C = specialize s.state.polynomial hdeg) :
    C ⊗[UniversalCoefficientRing r]
      (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →ₐ[C] s.clusterAlgebra S :=
  letI : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.compHom (s.clusterAlgebra S) (algebraMap (UniversalCoefficientRing r) C)
  haveI : IsScalarTower (UniversalCoefficientRing r) C (s.clusterAlgebra S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  AlgHom.liftEquiv (UniversalCoefficientRing r) C _ (s.clusterAlgebra S)
    { toRingHom := specializeClusterAlgebra s r hdeg hwords S
      commutes' := fun u ↦ by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_ofClass, specializeClusterAlgebra_algebraMap,
          Algebra.compHom_algebraMap_apply, hφ] }

/-- Evaluating `baseChangeSpecializeClusterAlgebra` on a pure tensor scales the specialized
element. -/
@[simp]
theorem baseChangeSpecializeClusterAlgebra_tmul
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    [Algebra (UniversalCoefficientRing r) C]
    (hφ : algebraMap (UniversalCoefficientRing r) C = specialize s.state.polynomial hdeg)
    (c : C)
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S hφ (c ⊗ₜ x) =
      c • specializeClusterAlgebra s r hdeg hwords S x := by
  rfl

/-- `baseChangeSpecializeClusterAlgebra` sends `1 ⊗ₜ x` for each universal reached coordinate along
`w` to the corresponding reached coordinate of `s`. -/
theorem baseChangeSpecializeClusterAlgebra_one_tmul_coordinate
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    [Algebra (UniversalCoefficientRing r) C]
    (hφ : algebraMap (UniversalCoefficientRing r) C = specialize s.state.polynomial hdeg)
    {w : List K}
    {t₀ : Seed (CoefficientSystem.trivial _) row 1 _}
    {t : Seed (CoefficientSystem.trivial C) row 1 B}
    (ht₀ : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).IsMutationWord w t₀)
    (ht : s.IsMutationWord w t) (i : I) :
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S hφ
      (1 ⊗ₜ ⟨(t₀.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)),
        Seed.coordinate_mem_clusterAlgebra ht₀.reachable S i⟩) =
      ⟨(t.chart.monomial (Finsupp.single i 1) : B),
        Seed.coordinate_mem_clusterAlgebra ht.reachable S i⟩ := by
  rw [baseChangeSpecializeClusterAlgebra_tmul, one_smul]
  exact specializeClusterAlgebra_coordinate s r hdeg hwords S ht₀ ht i

/-- `baseChangeSpecializeClusterAlgebra` sends `1 ⊗ₜ x` for each inverted universal frozen
coordinate to the corresponding inverted frozen coordinate of `s`. -/
theorem baseChangeSpecializeClusterAlgebra_one_tmul_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    [Algebra (UniversalCoefficientRing r) C]
    (hφ : algebraMap (UniversalCoefficientRing r) C = specialize s.state.polynomial hdeg)
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S hφ
      (1 ⊗ₜ ⟨(((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chart.monomial
          (Finsupp.single j.val 1))⁻¹ : _),
        Seed.inv_frozen_mem_clusterAlgebra _ S hj⟩) =
      ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩ := by
  rw [baseChangeSpecializeClusterAlgebra_tmul, one_smul]
  exact specializeClusterAlgebra_inv_frozen s r hdeg hwords S hj

/-- The base-change specialization homomorphism from the universal polynomial cluster algebra is
surjective onto `s.clusterAlgebra S`. -/
theorem baseChangeSpecializeClusterAlgebra_surjective
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    [Algebra (UniversalCoefficientRing r) C]
    (hφ : algebraMap (UniversalCoefficientRing r) C = specialize s.state.polynomial hdeg) :
    Function.Surjective (baseChangeSpecializeClusterAlgebra s r hdeg hwords S hφ) := by
  let hr : ∀ k, 0 < r k := fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos
  let hd : ∀ i k, (r k : ℤ) ∣ s.state.exchange.matrix i k :=
    fun i k ↦ hdeg k ▸ s.state.degree_dvd i k
  let s₀ := seed s.state.exchange r hr hd
  let Φ := baseChangeSpecializeClusterAlgebra s r hdeg hwords S hφ
  have hle : s.clusterAlgebra S ≤ Φ.range.map (Subalgebra.val (s.clusterAlgebra S)) := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
      let t₀ := (Seed.isTotal_admissible.mutationWord
        ⟨s₀, admissible_seed s.state.exchange hr hd⟩ w).val
      have ht₀ : s₀.IsMutationWord w t₀ :=
        Seed.isTotal_admissible.isMutationWord_mutationWord
          ⟨s₀, admissible_seed s.state.exchange hr hd⟩ w
      refine ⟨⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
        Seed.coordinate_mem_clusterAlgebra ht S (row k)⟩,
        ⟨1 ⊗ₜ _, baseChangeSpecializeClusterAlgebra_one_tmul_coordinate
          s r hdeg hwords S hφ ht₀ hw (row k)⟩, rfl⟩
    · have ht₀ : s₀.IsMutationWord [] s₀ := Seed.isMutationWord_nil_iff.mpr rfl
      have ht : s.IsMutationWord [] s := Seed.isMutationWord_nil_iff.mpr rfl
      refine ⟨⟨(s.chart.monomial (Finsupp.single j.val 1) : B),
        s.frozen_coordinate_mem_clusterAlgebra S j⟩,
        ⟨1 ⊗ₜ _, baseChangeSpecializeClusterAlgebra_one_tmul_coordinate
          s r hdeg hwords S hφ ht₀ ht j.val⟩, rfl⟩
    · refine ⟨⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩,
        ⟨1 ⊗ₜ _, baseChangeSpecializeClusterAlgebra_one_tmul_inv_frozen
          s r hdeg hwords S hφ hj⟩, rfl⟩
  intro ⟨y, hy⟩
  obtain ⟨z, ⟨a, rfl⟩, hza⟩ := hle hy
  exact ⟨a, Subtype.ext hza⟩

end BaseChange

section ZModCheck

private def zmod6ZeroExchangePolynomial : ExchangePolynomial (ZMod 6) where
  degree := 2
  degree_pos := by decide
  coeff l := match l with
    | 0 => 1
    | 1 => 3
    | 2 => 1
    | _ + 3 => 0
  coeff_eq_zero l hl := by
    obtain _ | _ | _ | l := l <;> [omega; omega; omega; rfl]
  isUnit_coeff_zero := isUnit_one
  isUnit_coeff_degree := isUnit_one

private def zmod6ZeroExchangeData : ExchangeData (ZMod 6) (Function.Embedding.refl Unit) where
  exchange := ⟨0, fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, fun _ _ ↦ by simp⟩⟩
  polynomial _ := zmod6ZeroExchangePolynomial
  degree_dvd _ _ := by simp [zmod6ZeroExchangePolynomial]

private theorem zmod6_valueAtOne_isRegular :
    IsRegular (zmod6ZeroExchangeData.valueAtOne (CoefficientSystem.trivial _) ()) := by
  have hval : zmod6ZeroExchangeData.valueAtOne (CoefficientSystem.trivial _) () = (5 : ZMod 6) := by
    rw [ExchangeData.valueAtOne_def]
    simp only [zmod6ZeroExchangeData, zmod6ZeroExchangePolynomial,
      CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    decide
  rw [hval]
  exact (isUnit_iff_exists_inv.mpr ⟨5, by decide⟩).isRegular

private theorem zmod6_seed_generating_admissible :
    let s := Seed.ofTotalQuotient zmod6ZeroExchangeData
      (ExchangeData.isNormalized_trivial zmod6ZeroExchangeData)
    s.IsGenerating ∧ s.Admissible := by
  intro s
  refine ⟨Seed.isGenerating_ofTotalQuotient _ _, ?_⟩
  rw [(Seed.isGenerating_ofTotalQuotient zmod6ZeroExchangeData _).admissible_iff]
  intro _ _
  simpa [s, Seed.ofTotalQuotient_state] using zmod6_valueAtOne_isRegular

private theorem zmod6_seed_exists_word_and_laurent (w : List Unit)
    (S : Set {i : Unit // i ∉ Set.range (Function.Embedding.refl Unit)}) :
    let s := Seed.ofTotalQuotient zmod6ZeroExchangeData
      (ExchangeData.isNormalized_trivial zmod6ZeroExchangeData)
    (∃ t, s.IsMutationWord w t) ∧ s.clusterAlgebra S ≤ s.upperClusterAlgebra S :=
  let s := Seed.ofTotalQuotient zmod6ZeroExchangeData
    (ExchangeData.isNormalized_trivial zmod6ZeroExchangeData)
  ⟨zmod6_seed_generating_admissible.1.exists_isMutationWord zmod6_seed_generating_admissible.2 w,
    s.clusterAlgebra_le_upperClusterAlgebra_of_commRing S⟩

end ZModCheck

end TauCeti.UniversalCoefficientRing
