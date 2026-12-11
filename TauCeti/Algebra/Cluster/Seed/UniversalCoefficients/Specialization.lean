/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.UniversalCoefficients.FrozenOrder
public import TauCeti.Algebra.Cluster.Seed.Gauge
public import TauCeti.Algebra.Cluster.Seed.Expansion
public import TauCeti.Algebra.Cluster.Seed.Regular
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.ZMod.Basic

/-!
# Universal specialization and polynomial Laurent phenomenon

Every seed with unit twist parameter `u = 1` over an arbitrary commutative ring, possibly
with zero divisors, specializes polynomial exchange data from the universal polynomial seed.
Pulling back the tropical frozen-order nonnegativity proved over the universal domain yields
the polynomial Laurent phenomenon (`A_{C,S} ≤ U_{C,S}`) and, for generating admissible seeds,
the base-change surjection `C ⊗[UniversalCoefficientRing r] A_{R_univ,S} →ₐ[C] A_{C,S}`.
-/

public section

namespace TauCeti

open LaurentRing

section SeedHelpers

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}

/-- Evaluating a partial Laurent polynomial with no negative frozen exponents lands in the
chart algebra for every choice of frozen inverses. -/
theorem Seed.laurentChart_mem_chartAlgebra_of_mem_partiallyLaurent (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) {p : LaurentRing R I}
    (hp : p ∈ partiallyLaurent R (Set.range row)) :
    s.laurentChart p ∈ s.chartAlgebra S := by
  rw [← p.sum_coeff_single, Finsupp.sum, map_sum]
  refine Subalgebra.sum_mem _ fun m hm ↦ ?_
  rw [Seed.laurentChart_single]
  refine Subalgebra.smul_mem _ (s.monomial_mem_chartAlgebra S fun a ha hneg ↦ ?_) _
  exact (not_lt_of_ge ((mem_partiallyLaurent_iff.mp hp) m hm a (by simpa using ha)) hneg).elim

/-- Every chart algebra of a unit-parameter seed lies in the image of its Laurent chart. -/
theorem Seed.chartAlgebra_le_laurentChart_range (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.chartAlgebra S ≤ s.laurentChart.range := by
  intro x hx
  rw [s.mem_chartAlgebra_iff_existsUnique_expansion] at hx
  obtain ⟨p, ⟨_, hp⟩, _⟩ := hx
  refine ⟨p.sum fun a r ↦ AddMonoidAlgebra.single a r, ?_⟩
  rw [Finsupp.sum, map_sum]
  rw [Finsupp.sum] at hp
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Seed.laurentChart_single] using hp

end SeedHelpers

namespace UniversalCoefficientRing

section ChartSpecialization

variable {K I C A : Type*} [Fintype I] [DecidableEq I] {row : K ↪ I} {r : K → ℕ}

/-- Every generator of the universal polynomial cluster algebra lies in the initial chart
algebra for any choice of inverted frozen coordinates. -/
theorem seed_clusterAlgebra_le_chartAlgebra [DecidableEq K] (B : ExchangeMatrix row)
    (r : K → ℕ) (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    (S : Set {i : I // i ∉ Set.range row}) :
    (seed B r hr hd).clusterAlgebra S ≤ (seed B r hr hd).chartAlgebra S := by
  rw [(seed B r hr hd).clusterAlgebra_le_iff S _]
  refine ⟨fun _ ht k ↦ seed_reachable_coordinate_mem_chartAlgebra B r hr hd ht S (row k),
    fun j ↦ (seed B r hr hd).monomial_mem_chartAlgebra S fun a _ hneg ↦ ?_,
    fun j hj ↦ (seed B r hr hd).inv_frozen_mem_chartAlgebra S j hj⟩
  have hnonneg : 0 ≤ (Finsupp.single j.val (1 : ℤ)) a := by
    by_cases h : j.val = a <;> simp [h]
  exact (not_lt_of_ge hnonneg hneg).elim

/-- The universal polynomial cluster algebra lies in the Laurent chart range. -/
theorem seed_clusterAlgebra_le_laurentChart_range [DecidableEq K] (B : ExchangeMatrix row)
    (r : K → ℕ) (hr : ∀ k, 0 < r k) (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    (S : Set {i : I // i ∉ Set.range row}) :
    (seed B r hr hd).clusterAlgebra S ≤ (seed B r hr hd).laurentChart.range :=
  (seed_clusterAlgebra_le_chartAlgebra B r hr hd S).trans
    ((seed B r hr hd).chartAlgebra_le_laurentChart_range S)

/-- Specialize the universal Laurent chart along a ring homomorphism `φ : R_univ →+* C` into
the ambient ring of a unit-parameter seed `s`. -/
noncomputable def specializeChart [CommSemiring C] [Semiring A] [Algebra C A]
    (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (s : Seed (CoefficientSystem.trivial C) row 1 A)
    (φ : UniversalCoefficientRing r →+* C) :
    (seed B r hr hd).laurentChart.range →+* A :=
  s.laurentChart.toRingHom.comp
    ((AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ).comp
      (AlgEquiv.ofInjective (seed B r hr hd).laurentChart
        (seed B r hr hd).laurentChart_injective).symm.toRingHom)

/-- Evaluating `specializeChart` on a universal Laurent chart element maps its coefficients by `φ`
and evaluates in `s.laurentChart`. -/
theorem specializeChart_laurentChart [CommSemiring C] [Semiring A] [Algebra C A]
    (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (s : Seed (CoefficientSystem.trivial C) row 1 A)
    (φ : UniversalCoefficientRing r →+* C) (p : LaurentRing (UniversalCoefficientRing r) I) :
    specializeChart B hr hd s φ ⟨(seed B r hr hd).laurentChart p, p, rfl⟩ =
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ p) := by
  rw [specializeChart, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (fun x ↦ s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ x))
    ((AlgEquiv.ofInjective (seed B r hr hd).laurentChart
      (seed B r hr hd).laurentChart_injective).symm_apply_apply p)

/-- Scalar elements of the universal coefficient ring map via `φ` under `specializeChart`. -/
@[simp]
theorem specializeChart_algebraMap [CommSemiring C] [Semiring A] [Algebra C A]
    (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (s : Seed (CoefficientSystem.trivial C) row 1 A)
    (φ : UniversalCoefficientRing r →+* C) (u : UniversalCoefficientRing r) :
    specializeChart B hr hd s φ
        (algebraMap (UniversalCoefficientRing r) (seed B r hr hd).laurentChart.range u) =
      algebraMap C A (φ u) := by
  have hmem : (seed B r hr hd).laurentChart
      (algebraMap (UniversalCoefficientRing r) (LaurentRing (UniversalCoefficientRing r) I) u) =
      algebraMap (UniversalCoefficientRing r) _ u :=
    AlgHom.commutes (seed B r hr hd).laurentChart u
  have hsub : (algebraMap (UniversalCoefficientRing r) (seed B r hr hd).laurentChart.range u) =
      ⟨(seed B r hr hd).laurentChart (algebraMap _ _ u), _, rfl⟩ :=
    Subtype.ext hmem.symm
  rw [hsub, specializeChart_laurentChart, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AddMonoidAlgebra.mapRingHom_single, Seed.laurentChart_single]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Initial chart monomials of the universal seed specialize to the corresponding initial
monomials of `s`. -/
theorem specializeChart_monomial [CommSemiring C] [Semiring A] [Algebra C A]
    (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (s : Seed (CoefficientSystem.trivial C) row 1 A)
    (φ : UniversalCoefficientRing r →+* C) (a : I →₀ ℤ)
    (ha : ((seed B r hr hd).chart.monomial a :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
      (seed B r hr hd).laurentChart.range) :
    specializeChart B hr hd s φ ⟨((seed B r hr hd).chart.monomial a : _), ha⟩ =
      (s.chart.monomial a : A) := by
  have hmem : (seed B r hr hd).laurentChart
      (AddMonoidAlgebra.single a (1 : UniversalCoefficientRing r)) =
      ((seed B r hr hd).chart.monomial a : _) := by
    simp
  have hsub : (⟨((seed B r hr hd).chart.monomial a : _), ha⟩ :
        (seed B r hr hd).laurentChart.range) =
      ⟨(seed B r hr hd).laurentChart (AddMonoidAlgebra.single a 1), _, rfl⟩ :=
    Subtype.ext hmem.symm
  rw [hsub, specializeChart_laurentChart]
  simp [AddMonoidAlgebra.mapRingHom_single]

/-- Inverse initial coordinates specialize to inverse initial coordinates. -/
theorem specializeChart_inv_coordinate [CommSemiring C] [Semiring A] [Algebra C A]
    (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (s : Seed (CoefficientSystem.trivial C) row 1 A)
    (φ : UniversalCoefficientRing r →+* C) (i : I)
    (hi : (((((seed B r hr hd).chart.monomial (Finsupp.single i 1))⁻¹ :
        (FractionRing (LaurentRing (UniversalCoefficientRing r) I))ˣ) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
      (seed B r hr hd).laurentChart.range)) :
    specializeChart B hr hd s φ
      ⟨(((seed B r hr hd).chart.monomial (Finsupp.single i 1))⁻¹ :
        (FractionRing (LaurentRing (UniversalCoefficientRing r) I))ˣ), hi⟩ =
      (((s.chart.monomial (Finsupp.single i 1))⁻¹ : Aˣ) : A) := by
  have hsub : (⟨(((seed B r hr hd).chart.monomial (Finsupp.single i 1))⁻¹ :
        (FractionRing (LaurentRing (UniversalCoefficientRing r) I))ˣ), hi⟩ :
        (seed B r hr hd).laurentChart.range) =
      ⟨((seed B r hr hd).chart.monomial (-Finsupp.single i 1) : _), by
        simpa only [(seed B r hr hd).chart.monomial_inv (seed B r hr hd).isAlt] using hi⟩ :=
    Subtype.ext (congrArg Units.val
      ((seed B r hr hd).chart.monomial_inv (seed B r hr hd).isAlt (Finsupp.single i 1)))
  rw [hsub, specializeChart_monomial, s.chart.monomial_inv s.isAlt]

private theorem laurentChart_mul_exchangeExponent {R B' : Type*} [CommSemiring R] [CommRing B']
    [Algebra R B'] (t : Seed (CoefficientSystem.trivial R) row 1 B') (k : K) (l : ℕ) :
    (t.chart.monomial (t.state.exchangeExponent k l) : B') *
        t.chart.monomial (Finsupp.single (row k) 1) =
      ∏ a : I, (t.chart.monomial (Finsupp.single a 1) : B') ^
        ((t.state.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) a).toNat := by
  have hmul : (t.chart.monomial (t.state.exchangeExponent k l) : B') *
      t.chart.monomial (Finsupp.single (row k) 1) =
      t.laurentChart (AddMonoidAlgebra.single
        (t.state.exchangeExponent k l + Finsupp.single (row k) 1) 1) := by
    rw [← one_mul (1 : R), ← AddMonoidAlgebra.single_mul_single, map_mul,
      t.laurentChart_single, t.laurentChart_single, one_smul, one_smul]
  rw [hmul, LaurentRing.single_eq_smul_prod, one_smul,
    Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _), Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [← Int.toNat_of_nonneg (t.state.exchangeExponent_add_single_nonneg k l a)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, LaurentRing.val_unitX, Seed.laurentChart_X]

private theorem laurentChart_mapRingHom_classicalLaurentExpansion_step [DecidableEq K]
    [CommRing C] [CommRing A] [Algebra C A] (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    {s : Seed (CoefficientSystem.trivial C) row 1 A} {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    {w : List K} {k : K}
    {s₁ s' : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    {t₁ t' : Seed (CoefficientSystem.trivial C) row 1 A}
    (hs₁ : (seed B r hr hd).IsMutationWord w s₁) (hs_step : s₁.IsMutation k s')
    (ht₁ : s.IsMutationWord w t₁) (ht_step : t₁.IsMutation k t')
    (ih : ∀ a : I, s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ
        ((seed B r hr hd).classicalLaurentExpansion hs₁.reachable a)) =
      (t₁.chart.monomial (Finsupp.single a 1) : A)) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ
      ((seed B r hr hd).classicalLaurentExpansion (hs₁.reachable.trans hs_step.step.reachable)
        (row k))) = (t'.chart.monomial (Finsupp.single (row k) 1) : A) := by
  let s₀ := seed B r hr hd
  let p₁ := fun a ↦ s₀.classicalLaurentExpansion hs₁.reachable a
  let p' := s₀.classicalLaurentExpansion (hs₁.reachable.trans hs_step.step.reachable) (row k)
  have hdeg : (s₁.state.polynomial k).degree = (t₁.state.polynomial k).degree := by
    rw [ht₁.state_eq, hs₁.state_eq, seed_state, hstate, ← ExchangeData.map_mutationWord_trivial]
    simp
  have htstate : t₁.state = s₁.state.map φ.toMonoidWithZeroHom := by
    rw [ht₁.state_eq, hs₁.state_eq, seed_state, hstate, ← ExchangeData.map_mutationWord_trivial]
  have hexp (l : ℕ) : s₁.state.exchangeExponent k l = t₁.state.exchangeExponent k l :=
    s₁.state.exchangeExponent_congr (by simp [htstate]) hdeg l
  have hcoeff (l : ℕ) : φ ((s₁.state.polynomial k).coeff l) = (t₁.state.polynomial k).coeff l := by
    simp [htstate]
  have hid : p' * p₁ (row k) = ∑ l ∈ Finset.range ((s₁.state.polynomial k).degree + 1),
      (s₁.state.polynomial k).coeff l •
        ∏ a : I,
          p₁ a ^ ((s₁.state.exchangeExponent k l + Finsupp.single (row k) (1 : ℤ)) a).toNat := by
    apply s₀.laurentChart_injective
    rw [map_mul, map_sum, s₀.laurentChart_classicalLaurentExpansion,
      s₀.laurentChart_classicalLaurentExpansion, hs_step.coordinate_eq, s₁.exchangeElement_def,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.smul_def, mul_assoc, map_smul, CoefficientSystem.trivial_toScalar,
      MonoidWithZeroHom.id_apply, Algebra.smul_def, laurentChart_mul_exchangeExponent s₁ k l,
      map_prod]
    congr 1
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [map_pow, s₀.laurentChart_classicalLaurentExpansion]
  have hspec := congrArg (fun q ↦ s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ q)) hid
  rw [map_mul, map_mul, map_sum, map_sum] at hspec
  have hrhs : s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ p') *
      (t₁.chart.monomial (Finsupp.single (row k) 1) : A) =
      (t'.chart.monomial (Finsupp.single (row k) 1) : A) *
        (t₁.chart.monomial (Finsupp.single (row k) 1) : A) := by
    conv_lhs => rw [← ih (row k), hspec]
    rw [ht_step.coordinate_eq, t₁.exchangeElement_def, Finset.sum_mul, hdeg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.smul_def, map_mul, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.mapRingHom_single, map_mul,
      Seed.laurentChart_single, map_prod, map_prod, s.chart.monomial_zero, Units.val_one,
      smul_mul_assoc, one_mul]
    conv_rhs =>
      rw [smul_mul_assoc, laurentChart_mul_exchangeExponent t₁ k l,
        CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply]
    dsimp only [p₁, s₀]
    simp_rw [map_pow, ih, hcoeff l, hexp l]
  exact ((t₁.chart.monomial (Finsupp.single (row k) 1)).isUnit).mul_right_cancel hrhs

private theorem laurentChart_mapRingHom_classicalLaurentExpansion [DecidableEq K] [CommRing C]
    [CommRing A] [Algebra C A] (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    {s : Seed (CoefficientSystem.trivial C) row 1 A} {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    {w : List K}
    {s' : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    {t' : Seed (CoefficientSystem.trivial C) row 1 A}
    (hw_u : (seed B r hr hd).IsMutationWord w s') (hw_s : s.IsMutationWord w t') (i : I) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ
      ((seed B r hr hd).classicalLaurentExpansion hw_u.reachable i)) =
      (t'.chart.monomial (Finsupp.single i 1) : A) := by
  induction w using List.reverseRecOn generalizing s' t' i with
  | nil =>
    rw [Seed.isMutationWord_nil_iff] at hw_u hw_s
    subst hw_u hw_s
    simp
  | append_singleton w k ih =>
    obtain ⟨s₁, hs₁, hs_step⟩ := Seed.isMutationWord_append_iff.mp hw_u
    rw [Seed.isMutationWord_singleton_iff] at hs_step
    obtain ⟨t₁, ht₁, ht_step⟩ := Seed.isMutationWord_append_iff.mp hw_s
    rw [Seed.isMutationWord_singleton_iff] at ht_step
    obtain rfl | hi := eq_or_ne i (row k)
    · exact laurentChart_mapRingHom_classicalLaurentExpansion_step B hr hd hstate hs₁ hs_step ht₁
        ht_step (fun a ↦ ih hs₁ ht₁ a)
    · have hc : (seed B r hr hd).classicalLaurentExpansion hw_u.reachable i =
          (seed B r hr hd).classicalLaurentExpansion hs₁.reachable i := by
        apply (seed B r hr hd).classicalLaurentExpansion_unique
        rw [(seed B r hr hd).laurentChart_classicalLaurentExpansion,
          hs_step.coordinate_eq_of_ne i hi]
      rw [hc, ih hs₁ ht₁ i, ht_step.coordinate_eq_of_ne i hi]

/-- Along any shared mutation word, `specializeChart` maps each coordinate of the universal
reachable seed to the corresponding coordinate of the specialized reachable seed. -/
theorem specializeChart_isMutationWord_coordinate [DecidableEq K] [CommRing C] [CommRing A]
    [Algebra C A] (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k)
    {s : Seed (CoefficientSystem.trivial C) row 1 A} {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    {w : List K}
    {s' : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    {t' : Seed (CoefficientSystem.trivial C) row 1 A}
    (hw_u : (seed B r hr hd).IsMutationWord w s') (hw_s : s.IsMutationWord w t') (i : I)
    (hmem : (s'.chart.monomial (Finsupp.single i 1) :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
      (seed B r hr hd).laurentChart.range :=
      ⟨_, (seed B r hr hd).laurentChart_classicalLaurentExpansion hw_u.reachable i⟩) :
    specializeChart B hr hd s φ ⟨((s'.chart.monomial (Finsupp.single i 1) : _)), hmem⟩ =
      (t'.chart.monomial (Finsupp.single i 1) : A) := by
  have heq : (seed B r hr hd).laurentChart
      ((seed B r hr hd).classicalLaurentExpansion hw_u.reachable i) =
      (s'.chart.monomial (Finsupp.single i 1) : _) :=
    (seed B r hr hd).laurentChart_classicalLaurentExpansion hw_u.reachable i
  have hsub : (⟨((s'.chart.monomial (Finsupp.single i 1) : _)), hmem⟩ :
        (seed B r hr hd).laurentChart.range) =
      ⟨(seed B r hr hd).laurentChart
        ((seed B r hr hd).classicalLaurentExpansion hw_u.reachable i), _, rfl⟩ :=
    Subtype.ext heq.symm
  rw [hsub, specializeChart_laurentChart]
  exact laurentChart_mapRingHom_classicalLaurentExpansion B hr hd hstate hw_u hw_s i

end ChartSpecialization

end UniversalCoefficientRing

namespace Seed

section LaurentPhenomenon

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [CommRing B] [Algebra R B] {row : K ↪ I}

private theorem existsUnique_laurentChart_partiallyLaurent_eq_trivial
    (s : Seed (CoefficientSystem.trivial R) row 1 B)
    {t : Seed (CoefficientSystem.trivial R) row 1 B} (ht : s.Reachable t) (i : I) :
    ∃ p : LaurentRing R I, p ∈ partiallyLaurent R (Set.range row) ∧
      s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  let r : K → ℕ := fun k ↦ (s.state.polynomial k).degree
  have hr : ∀ k, 0 < r k := fun k ↦ (s.state.polynomial k).degree_pos
  have hd : ∀ a k, (r k : ℤ) ∣ s.state.exchange.matrix a k := s.state.degree_dvd
  let φ := UniversalCoefficientRing.specialize s.state.polynomial (fun _ ↦ rfl)
  have hstate : s.state = (UniversalCoefficientRing.exchangeData s.state.exchange r hr hd).map
      φ.toMonoidWithZeroHom :=
    (UniversalCoefficientRing.map_exchangeData_specialize s.state).symm
  obtain ⟨w, hw_s⟩ := reachable_iff_exists_isMutationWord.mp ht
  let s₀ := UniversalCoefficientRing.seed s.state.exchange r hr hd
  have hadm := UniversalCoefficientRing.admissible_seed s.state.exchange hr hd
  let u₀ : {u : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I)) | u.Admissible} := ⟨s₀, hadm⟩
  let s' := (isTotal_admissible.mutationWord u₀ w).val
  have hw_u : s₀.IsMutationWord w s' := isTotal_admissible.isMutationWord_mutationWord u₀ w
  refine ⟨AddMonoidAlgebra.mapRingHom (I →₀ ℤ) φ (s₀.classicalLaurentExpansion hw_u.reachable i),
    LaurentRing.mapRingHom_mem_partiallyLaurent φ
      (UniversalCoefficientRing.classicalLaurentExpansion_mem_partiallyLaurent
        s.state.exchange r hr hd hw_u.reachable i),
    UniversalCoefficientRing.laurentChart_mapRingHom_classicalLaurentExpansion
      s.state.exchange hr hd hstate hw_u hw_s i⟩

/-- Every coordinate of every reachable seed of a unit-parameter seed over a commutative ring
has a unique Laurent expansion with no negative frozen exponents. -/
theorem existsUnique_laurentChart_partiallyLaurent_eq {c : CoefficientSystem 𝕂 R}
    (s : Seed c row 1 B) {t : Seed c row 1 B} (ht : s.Reachable t) (i : I) :
    ∃! p : LaurentRing R I, p ∈ partiallyLaurent R (Set.range row) ∧
      s.laurentChart p = (t.chart.monomial (Finsupp.single i 1) : B) := by
  obtain ⟨t', ht', htt'⟩ := (gaugeEquivalent_toScalarSeed s).exists_reachable ht
  obtain ⟨p, hp, hchart⟩ :=
    existsUnique_laurentChart_partiallyLaurent_eq_trivial s.toScalarSeed ht' i
  obtain ⟨u, hu⟩ := htt'.exists_monomial_eq_smul (Finsupp.single i 1)
  have hchart_eq : s.laurentChart p = (t'.chart.monomial (Finsupp.single i 1) : B) := by
    rw [← hchart, ← p.sum_coeff_single, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Seed.laurentChart_single, Seed.laurentChart_single, Seed.toScalarSeed_monomial]
  have hval : s.laurentChart (((u⁻¹ : Rˣ) : R) • p) =
      (t.chart.monomial (Finsupp.single i 1) : B) := by
    rw [map_smul, hchart_eq, hu, ← mul_smul, Units.inv_mul, one_smul]
  refine ⟨((u⁻¹ : Rˣ) : R) • p, ⟨Subalgebra.smul_mem _ hp _, hval⟩,
    fun q hq ↦ s.laurentChart_injective (hq.2.trans hval.symm)⟩

/-- Every coordinate of every reachable seed of a unit-parameter seed lies in every initial
chart algebra. -/
theorem Reachable.coordinate_mem_chartAlgebra_of_unitParam {c : CoefficientSystem 𝕂 R}
    {s t : Seed c row 1 B} (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : B) ∈ s.chartAlgebra S := by
  obtain ⟨p, ⟨hp, hchart⟩, _⟩ := existsUnique_laurentChart_partiallyLaurent_eq s ht i
  exact hchart ▸ s.laurentChart_mem_chartAlgebra_of_mem_partiallyLaurent S hp

/-- Every unit-parameter cluster algebra lies in its initial chart algebra. -/
theorem clusterAlgebra_le_chartAlgebra_of_unitParam {c : CoefficientSystem 𝕂 R}
    (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.chartAlgebra S := by
  rw [s.clusterAlgebra_le_iff S _]
  refine ⟨fun _ ht k ↦ ht.coordinate_mem_chartAlgebra_of_unitParam S (row k),
    fun j ↦ s.monomial_mem_chartAlgebra S fun a _ hneg ↦ ?_,
    fun j hj ↦ s.inv_frozen_mem_chartAlgebra S j hj⟩
  have hnonneg : 0 ≤ (Finsupp.single j.val (1 : ℤ)) a := by
    by_cases h : j.val = a <;> simp [h]
  exact (not_lt_of_ge hnonneg hneg).elim

/-- Polynomial cluster Laurent phenomenon (`A_{C,S} ≤ U_{C,S}`): every unit-parameter cluster
algebra over a commutative ring is contained in its upper cluster algebra. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_unitParam {c : CoefficientSystem 𝕂 R}
    (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S :=
  (s.clusterAlgebra_le_upperClusterAlgebra_iff S).mpr fun t ht v hv ↦ by
    rw [Seed.mem_clusterVariables_iff] at hv
    obtain ⟨s', hs', k, rfl⟩ := hv
    exact (ht.symm.trans hs').coordinate_mem_chartAlgebra_of_unitParam S (row k)

/-- Over a commutative ring embedded into a field, every classical Laurent expansion of a
unit-parameter seed has nonnegative frozen exponents. -/
theorem classicalLaurentExpansion_mem_partiallyLaurent {D : Type*} [Field D] [Algebra R D]
    {c : CoefficientSystem 𝕂 R} (s : Seed c row 1 D) {t : Seed c row 1 D}
    (ht : s.Reachable t) (i : I) :
    s.classicalLaurentExpansion ht i ∈ partiallyLaurent R (Set.range row) := by
  obtain ⟨p, ⟨hp, hchart⟩, _⟩ := existsUnique_laurentChart_partiallyLaurent_eq s ht i
  rwa [← s.classicalLaurentExpansion_unique ht i hchart]

end LaurentPhenomenon

end Seed

namespace UniversalCoefficientRing

section ClusterAlgebraSpecialization

variable {K I C A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  {r : K → ℕ} [CommRing C] [CommRing A] [Algebra C A]

private noncomputable def specializeChartPullback (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (s : Seed (CoefficientSystem.trivial C) row 1 A)
    (φ : UniversalCoefficientRing r →+* C) (S : Set {i : I // i ∉ Set.range row}) :
    Subalgebra (UniversalCoefficientRing r)
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I)) where
  carrier := {x | ∃ hx : x ∈ (seed B r hr hd).laurentChart.range,
    specializeChart B hr hd s φ ⟨x, hx⟩ ∈ s.clusterAlgebra S}
  zero_mem' := ⟨zero_mem _,
    (specializeChart B hr hd s φ).map_zero ▸ zero_mem (s.clusterAlgebra S)⟩
  one_mem' := ⟨one_mem _,
    (specializeChart B hr hd s φ).map_one ▸ one_mem (s.clusterAlgebra S)⟩
  add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨add_mem ha hb,
    ((specializeChart B hr hd s φ).map_add ⟨_, ha⟩ ⟨_, hb⟩).symm ▸ add_mem ha' hb'⟩
  mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ ↦ ⟨mul_mem ha hb,
    ((specializeChart B hr hd s φ).map_mul ⟨_, ha⟩ ⟨_, hb⟩).symm ▸ mul_mem ha' hb'⟩
  algebraMap_mem' u := by
    refine ⟨algebraMap_mem (seed B r hr hd).laurentChart.range u, ?_⟩
    have hu : (⟨algebraMap (UniversalCoefficientRing r) _ u,
          algebraMap_mem (seed B r hr hd).laurentChart.range u⟩ :
          (seed B r hr hd).laurentChart.range) = algebraMap _ _ u := rfl
    rw [hu, specializeChart_algebraMap]
    exact Subalgebra.algebraMap_mem _ _

private theorem mem_specializeChartPullback (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) (s : Seed (CoefficientSystem.trivial C) row 1 A)
    (φ : UniversalCoefficientRing r →+* C) (S : Set {i : I // i ∉ Set.range row})
    {x : FractionRing (LaurentRing (UniversalCoefficientRing r) I)} :
    x ∈ specializeChartPullback B hr hd s φ S ↔
      ∃ hx : x ∈ (seed B r hr hd).laurentChart.range,
        specializeChart B hr hd s φ ⟨x, hx⟩ ∈ s.clusterAlgebra S :=
  Iff.rfl

/-- When `s` is admissible on a generating chart and carries the specialized exchange data,
chart specialization maps every element of the universal polynomial cluster algebra into
`s.clusterAlgebra S`. -/
theorem specializeChart_mem_clusterAlgebra (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    {x : FractionRing (LaurentRing (UniversalCoefficientRing r) I)}
    (hx : x ∈ (seed B r hr hd).clusterAlgebra S) :
    specializeChart B hr hd s φ
        ⟨x, seed_clusterAlgebra_le_laurentChart_range B r hr hd S hx⟩ ∈
      s.clusterAlgebra S := by
  have hle : (seed B r hr hd).clusterAlgebra S ≤ specializeChartPullback B hr hd s φ S := by
    rw [(seed B r hr hd).clusterAlgebra_le_iff S _]
    simp only [mem_specializeChartPullback]
    refine ⟨?_, ?_, ?_⟩
    · intro s' hs' k
      obtain ⟨w, hw_u⟩ := Seed.reachable_iff_exists_isMutationWord.mp hs'
      obtain ⟨t', hw_s, _⟩ := hgen.existsUnique_isMutationWord hadm w
      refine ⟨⟨_, (seed B r hr hd).laurentChart_classicalLaurentExpansion
          hw_u.reachable (row k)⟩, ?_⟩
      rw [specializeChart_isMutationWord_coordinate B hr hd hstate hw_u hw_s (row k)]
      exact s.mutable_coordinate_mem_clusterAlgebra hw_s.reachable S k
    · intro j
      have hj : ((seed B r hr hd).chart.monomial (Finsupp.single j.val 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
          (seed B r hr hd).laurentChart.range :=
        ⟨AddMonoidAlgebra.single (Finsupp.single j.val 1) 1, by simp⟩
      refine ⟨hj, ?_⟩
      rw [specializeChart_monomial]
      exact s.frozen_coordinate_mem_clusterAlgebra S j
    · intro j hj
      have hj_mem : ((((seed B r hr hd).chart.monomial (Finsupp.single j.val 1))⁻¹ :
          (FractionRing (LaurentRing (UniversalCoefficientRing r) I))ˣ) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
          (seed B r hr hd).laurentChart.range := by
        refine ⟨AddMonoidAlgebra.single (-Finsupp.single j.val 1) 1, ?_⟩
        simp [(seed B r hr hd).chart.monomial_inv (seed B r hr hd).isAlt]
      refine ⟨hj_mem, ?_⟩
      rw [specializeChart_inv_coordinate B hr hd s φ j.val]
      exact s.inv_frozen_mem_clusterAlgebra S hj
  exact ((mem_specializeChartPullback B hr hd s φ S).mp (hle hx)).choose_spec

/-- The specialization ring homomorphism from the universal polynomial cluster algebra
`A_{R_univ, S}` to `s.clusterAlgebra S`. -/
noncomputable def specializeClusterAlgebra (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row}) :
    (seed B r hr hd).clusterAlgebra S →+* s.clusterAlgebra S :=
  ((specializeChart B hr hd s φ).comp
      (Subalgebra.inclusion (seed_clusterAlgebra_le_laurentChart_range B r hr hd S)).toRingHom
    ).codRestrict (s.clusterAlgebra S) fun x ↦
      specializeChart_mem_clusterAlgebra B hr hd hstate hgen hadm S x.property

/-- The ambient value of `specializeClusterAlgebra` is `specializeChart`. -/
@[simp]
theorem val_specializeClusterAlgebra (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    (x : (seed B r hr hd).clusterAlgebra S) :
    ((specializeClusterAlgebra B hr hd hstate hgen hadm S x : s.clusterAlgebra S) : A) =
      specializeChart B hr hd s φ
        ⟨x, seed_clusterAlgebra_le_laurentChart_range B r hr hd S x.property⟩ := by
  rw [specializeClusterAlgebra]
  rfl

/-- Scalar elements of `UniversalCoefficientRing r` map by `φ` under
`specializeClusterAlgebra`. -/
@[simp]
theorem specializeClusterAlgebra_algebraMap (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    (u : UniversalCoefficientRing r) :
    specializeClusterAlgebra B hr hd hstate hgen hadm S
        (algebraMap (UniversalCoefficientRing r) _ u) =
      algebraMap C (s.clusterAlgebra S) (φ u) := by
  ext
  simp

/-- Frozen coordinates map to frozen coordinates under `specializeClusterAlgebra`. -/
theorem specializeClusterAlgebra_frozen (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    (j : {i : I // i ∉ Set.range row}) :
    specializeClusterAlgebra B hr hd hstate hgen hadm S
        ⟨((seed B r hr hd).chart.monomial (Finsupp.single j.val 1) : _),
          (seed B r hr hd).frozen_coordinate_mem_clusterAlgebra S j⟩ =
      ⟨s.chart.monomial (Finsupp.single j.val 1), s.frozen_coordinate_mem_clusterAlgebra S j⟩ := by
  ext
  exact specializeChart_monomial B hr hd s φ (Finsupp.single j.val 1) _

/-- Inverse frozen coordinates map to inverse frozen coordinates under
`specializeClusterAlgebra`. -/
theorem specializeClusterAlgebra_inv_frozen (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    specializeClusterAlgebra B hr hd hstate hgen hadm S
        ⟨(((seed B r hr hd).chart.monomial (Finsupp.single j.val 1))⁻¹ :
            (FractionRing (LaurentRing (UniversalCoefficientRing r) I))ˣ),
          (seed B r hr hd).inv_frozen_mem_clusterAlgebra S hj⟩ =
      ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Aˣ) : A),
        s.inv_frozen_mem_clusterAlgebra S hj⟩ := by
  ext
  exact specializeChart_inv_coordinate B hr hd s φ j.val _

/-- Along any shared mutation word, `specializeClusterAlgebra` maps each universal cluster
variable to the corresponding specialized cluster variable. -/
theorem specializeClusterAlgebra_mutable_coordinate (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    {φ : UniversalCoefficientRing r →+* C}
    (hstate : s.state = (exchangeData B r hr hd).map φ.toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    {w : List K}
    {s' : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I))}
    {t' : Seed (CoefficientSystem.trivial C) row 1 A}
    (hw_u : (seed B r hr hd).IsMutationWord w s') (hw_s : s.IsMutationWord w t') (k : K) :
    specializeClusterAlgebra B hr hd hstate hgen hadm S
        ⟨(s'.chart.monomial (Finsupp.single (row k) 1) : _),
          (seed B r hr hd).mutable_coordinate_mem_clusterAlgebra hw_u.reachable S k⟩ =
      ⟨(t'.chart.monomial (Finsupp.single (row k) 1) : A),
        s.mutable_coordinate_mem_clusterAlgebra hw_s.reachable S k⟩ := by
  ext
  exact specializeChart_isMutationWord_coordinate B hr hd hstate hw_u hw_s (row k)

end ClusterAlgebraSpecialization

section BaseChange

open scoped TensorProduct

variable {K I C A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  {r : K → ℕ} [CommRing C] [Algebra (UniversalCoefficientRing r) C] [CommRing A] [Algebra C A]

/-- The base-change `C`-algebra homomorphism
`C ⊗[UniversalCoefficientRing r] A_{R_univ,S} →ₐ[C] A_{C,S}` induced by specializing
universal coefficients to `C`. -/
noncomputable def baseChangeClusterAlgebra (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    (hstate : s.state = (exchangeData B r hr hd).map
      (algebraMap (UniversalCoefficientRing r) C).toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row}) :
    C ⊗[UniversalCoefficientRing r] ((seed B r hr hd).clusterAlgebra S) →ₐ[C]
      s.clusterAlgebra S :=
  letI : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.compHom (s.clusterAlgebra S) (algebraMap (UniversalCoefficientRing r) C)
  haveI : IsScalarTower (UniversalCoefficientRing r) C (s.clusterAlgebra S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let g : (seed B r hr hd).clusterAlgebra S →ₐ[UniversalCoefficientRing r] s.clusterAlgebra S :=
    { toRingHom := specializeClusterAlgebra B hr hd hstate hgen hadm S
      commutes' := fun u ↦ by
        exact specializeClusterAlgebra_algebraMap B hr hd hstate hgen hadm S u }
  Algebra.TensorProduct.lift (Algebra.ofId C (s.clusterAlgebra S)) g
    (fun _ _ ↦ Commute.all _ _)

/-- Base change maps simple tensors `c ⊗ₜ x` to `c • specializeClusterAlgebra x`. -/
@[simp]
theorem baseChangeClusterAlgebra_tmul (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    (hstate : s.state = (exchangeData B r hr hd).map
      (algebraMap (UniversalCoefficientRing r) C).toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    (c : C) (x : (seed B r hr hd).clusterAlgebra S) :
    baseChangeClusterAlgebra B hr hd hstate hgen hadm S (c ⊗ₜ x) =
      c • specializeClusterAlgebra B hr hd hstate hgen hadm S x := by
  let : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.compHom (s.clusterAlgebra S) (algebraMap (UniversalCoefficientRing r) C)
  have : IsScalarTower (UniversalCoefficientRing r) C (s.clusterAlgebra S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  simp [baseChangeClusterAlgebra, Algebra.smul_def]

/-- The base-change map sends `1 ⊗ₜ x` to `specializeClusterAlgebra x`. -/
theorem baseChangeClusterAlgebra_one_tmul (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    (hstate : s.state = (exchangeData B r hr hd).map
      (algebraMap (UniversalCoefficientRing r) C).toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row})
    (x : (seed B r hr hd).clusterAlgebra S) :
    baseChangeClusterAlgebra B hr hd hstate hgen hadm S (1 ⊗ₜ x) =
      specializeClusterAlgebra B hr hd hstate hgen hadm S x := by
  simp

/-- The base-change algebra homomorphism `C ⊗[UniversalCoefficientRing r] A_{R_univ,S} →ₐ[C]
A_{C,S}` is surjective for every generating admissible seed `s`. -/
theorem baseChangeClusterAlgebra_surjective (B : ExchangeMatrix row) (hr : ∀ k, 0 < r k)
    (hd : ∀ i k, (r k : ℤ) ∣ B.matrix i k) {s : Seed (CoefficientSystem.trivial C) row 1 A}
    (hstate : s.state = (exchangeData B r hr hd).map
      (algebraMap (UniversalCoefficientRing r) C).toMonoidWithZeroHom)
    (hgen : s.IsGenerating) (hadm : s.Admissible) (S : Set {i : I // i ∉ Set.range row}) :
    Function.Surjective (baseChangeClusterAlgebra B hr hd hstate hgen hadm S) := by
  let f := baseChangeClusterAlgebra B hr hd hstate hgen hadm S
  have hle : s.clusterAlgebra S ≤ f.range.map (s.clusterAlgebra S).val := by
    rw [s.clusterAlgebra_le_iff S _]
    refine ⟨?_, ?_, ?_⟩
    · intro t' ht' k
      obtain ⟨w, hw_s⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht'
      let s₀ := seed B r hr hd
      let u₀ : {u : Seed (CoefficientSystem.trivial (UniversalCoefficientRing r)) row 1
          (FractionRing (LaurentRing (UniversalCoefficientRing r) I)) | u.Admissible} :=
        ⟨s₀, admissible_seed B hr hd⟩
      let s' := (Seed.isTotal_admissible.mutationWord u₀ w).val
      have hw_u : s₀.IsMutationWord w s' := Seed.isTotal_admissible.isMutationWord_mutationWord u₀ w
      refine ⟨⟨(t'.chart.monomial (Finsupp.single (row k) 1) : A),
          s.mutable_coordinate_mem_clusterAlgebra hw_s.reachable S k⟩,
        ⟨1 ⊗ₜ ⟨(s'.chart.monomial (Finsupp.single (row k) 1) : _),
          s₀.mutable_coordinate_mem_clusterAlgebra hw_u.reachable S k⟩, ?_⟩, rfl⟩
      dsimp only [f]
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, baseChangeClusterAlgebra_one_tmul,
        specializeClusterAlgebra_mutable_coordinate B hr hd hstate hgen hadm S hw_u hw_s k]
    · intro j
      refine ⟨⟨(s.chart.monomial (Finsupp.single j.val 1) : A),
          s.frozen_coordinate_mem_clusterAlgebra S j⟩,
        ⟨1 ⊗ₜ ⟨((seed B r hr hd).chart.monomial (Finsupp.single j.val 1) : _),
          (seed B r hr hd).frozen_coordinate_mem_clusterAlgebra S j⟩, ?_⟩, rfl⟩
      dsimp only [f]
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, baseChangeClusterAlgebra_one_tmul,
        specializeClusterAlgebra_frozen]
    · intro j hj
      refine ⟨⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Aˣ) : A),
          s.inv_frozen_mem_clusterAlgebra S hj⟩,
        ⟨1 ⊗ₜ ⟨(((seed B r hr hd).chart.monomial (Finsupp.single j.val 1))⁻¹ :
            (FractionRing (LaurentRing (UniversalCoefficientRing r) I))ˣ),
          (seed B r hr hd).inv_frozen_mem_clusterAlgebra S hj⟩, ?_⟩, rfl⟩
      dsimp only [f]
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, baseChangeClusterAlgebra_one_tmul,
        specializeClusterAlgebra_inv_frozen _ _ _ _ _ _ _ hj]
  intro y
  obtain ⟨z, ⟨w, hw⟩, hzw⟩ := hle y.property
  exact ⟨w, Subtype.ext (by simpa [← hzw] using congrArg Subtype.val hw)⟩

end BaseChange

section Examples

private example :
    let H : ExchangePolynomial (ZMod 6) :=
      { degree := 2
        degree_pos := by decide
        coeff := fun | 0 => 1 | 1 => 5 | 2 => 1 | _ => 0
        coeff_eq_zero := fun l hl ↦ by
          match l with
          | 0 | 1 | 2 => exact absurd hl (by decide)
          | _ + 3 => rfl
        isUnit_coeff_zero := by decide
        isUnit_coeff_degree := by decide }
    let B : ExchangeMatrix (Function.Embedding.refl Unit) :=
      ⟨0, fun _ ↦ 1, ⟨fun _ ↦ by decide, fun _ _ ↦ by simp⟩⟩
    let d : ExchangeData (ZMod 6) (Function.Embedding.refl Unit) :=
      { exchange := B
        polynomial := fun _ ↦ H
        degree_dvd := fun _ _ ↦ dvd_zero _ }
    let s := Seed.ofTotalQuotient d (ExchangeData.isNormalized_trivial _)
    s.IsGenerating ∧ s.clusterAlgebra ∅ ≤ s.upperClusterAlgebra ∅ := by
  intro H B d s
  exact ⟨Seed.isGenerating_ofTotalQuotient d _,
    Seed.clusterAlgebra_le_upperClusterAlgebra_of_unitParam s ∅⟩

end Examples

end UniversalCoefficientRing

end TauCeti
