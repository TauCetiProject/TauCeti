/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.FrozenOrder

import Mathlib.Data.ZMod.Basic

/-!
# Classical polynomial Laurent phenomenon over commutative rings

For classical scalar-coefficient seeds, coefficientwise specialization of universal Laurent
coordinates gives the coordinates along any admitted mutation word. The nonnegative frozen
exponents survive specialization, and gauge equivalence transfers this support result to general
coefficient systems at parameter one. The resulting cluster algebra is contained in its upper
cluster algebra over any commutative coefficient ring.
-/

public section

noncomputable section

namespace TauCeti.Seed

open LaurentRing UniversalCoefficientRing

section WordSpecialization

private theorem laurentChart_mapRingHom_prod_laurentCoord_pow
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
    (w : List K) (k : K) (l : ℕ)
    (hstate : ((exchangeData s.state.exchange r
      (fun j ↦ hdeg j ▸ (s.state.polynomial j).degree_pos)
      (fun i j ↦ hdeg j ▸ s.state.degree_dvd i j)).mutationWord
        (CoefficientSystem.trivial _) w).map
          (specialize s.state.polynomial hdeg).toMonoidWithZeroHom = t'.state)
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
  have hcoeff : φ ((((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).polynomial k).coeff l) =
      (t'.state.polynomial k).coeff l := by
    have hs := congrArg (fun d : ExchangeData C row ↦ (d.polynomial k).coeff l) hstate
    simp only [ExchangeData.map_polynomial, ExchangePolynomial.coeff_map,
      RingHom.coe_toMonoidWithZeroHom] at hs
    exact hs
  have hExp := congrArg (fun d : ExchangeData C row ↦ d.exchangeExponent k l) hstate
  simp only [ExchangeData.exchangeExponent_map] at hExp
  let n : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a ↦
    (((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).exchangeExponent k l a + Finsupp.single (row k) 1 a).toNat
  have hexp : n.mapRange Nat.cast rfl =
      t'.state.exchangeExponent k l + Finsupp.single (row k) 1 := by
    ext a
    have hnn := ((exchangeData s.state.exchange r hr hd).mutationWord
      (CoefficientSystem.trivial _) w).exchangeExponent_add_single_nonneg k l a
    rw [Finsupp.add_apply] at hnn
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm,
      Int.toNat_of_nonneg hnn, n]
    rw [← hExp]
  have hmap (u : UniversalCoefficientRing r) := RingHom.congr_fun
    (AddMonoidAlgebra.mapRingHom_comp_algebraMap
      (M := I →₀ ℤ) (specialize s.state.polynomial hdeg)) u
  simp only [RingHom.comp_apply] at hmap
  dsimp only [φ] at hcoeff
  simp only [Algebra.smul_def, map_mul, hmap, AlgHom.commutes, hcoeff]
  rw [mul_assoc, ← Algebra.smul_def, t'.chart.val_monomial_mul,
    ← hexp, ← laurentChart_mapRingHom_prod_laurentCoord_pow r hdeg w ih n]
  simp [n, Algebra.smul_def]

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
    rw [ExchangeData.map_mutationWord_trivial, map_exchangeData_specialize,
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
      isMutationWord_laurentChart_term r hdeg w k l hstate ih
  rw [hmut.coordinate_eq]
  exact (t'.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel hleft

/-- Coefficientwise specialization of the universal Laurent coordinates gives the coordinates
along every admitted word in a classical scalar-coefficient seed over a commutative ring. -/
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
theorem existsUnique_laurentExpansion_of_commRing (s : Seed cC row 1 B)
    {t : Seed cC row 1 B} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing C I, p ∈ partiallyLaurent C (Set.range row) ∧
      s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  refine ⟨s.laurentChartExpansion ∅ ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩,
    ⟨by simpa using (s.laurentChartExpansion_mem_partiallyLaurent ∅
        ⟨_, ht.coordinate_mem_chartAlgebra_empty i⟩), s.laurentChart_laurentChartExpansion ∅ _⟩,
    fun q ⟨_, hq⟩ ↦ ((s.laurentChartExpansion_eq_iff ∅).2 hq).symm⟩

end CommRingLaurent

end TauCeti.Seed

namespace TauCeti.UniversalCoefficientRing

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
