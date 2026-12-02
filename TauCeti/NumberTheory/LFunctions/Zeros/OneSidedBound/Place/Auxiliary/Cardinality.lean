/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.RamificationInertia.ConjugateFactors

/-!
# Residue sizes at the chosen auxiliary places

The conjugate quadratic level factor selects half the primes above each auxiliary prime.
Complete splitting makes every residue degree one, so the two blocks have the same number
of factors and their residue sizes have product `(p₀ * p₁) ^ f`. This counts the possible
scalar tuples when bounding the scalar-coset contribution to a second moment.

The counts are those of `New.Data.card_chosenPlace` and `New.Data.prod_q_chosenPlace` in
`New/UpperBound/Objects/LiftChains.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

noncomputable section

open Ideal IntermediateField IsDedekindDomain Module NumberField NumberField.IsCMField
open TauCeti.NumberField
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)
local notation "ι" => algebraMap (𝓞 P.baseField) (𝓞 E)
local notation "z" => ι (ringOfIntegersComplexConj P.baseField D.πM)

/-- In the host, the product of the selected auxiliary factor with its conjugate is
`p₀ * p₁`. -/
private theorem chosen_mul_complexConj [IsCMField E] :
    z * ringOfIntegersComplexConj E z = ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) := by
  have hz : ringOfIntegersComplexConj E z = ι D.πM := by
    apply RingOfIntegers.ext
    apply (algebraMap E ℂ).injective
    simp only [coe_ringOfIntegersComplexConj]
    rw [complexEmbedding_complexConj E (algebraMap E ℂ)]
    -- Compare both inclusions of the quadratic integers in the complex numbers.
    have hι (a : 𝓞 P.baseField) : algebraMap E ℂ ((ι a : 𝓞 E) : E) =
        algebraMap P.baseField ℂ (a : P.baseField) := by
      rw [RingOfIntegers.coe_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) (𝓞 E) E,
        IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField E,
        ← IsScalarTower.algebraMap_apply P.baseField E ℂ,
        ← RingOfIntegers.coe_eq_algebraMap]
    rw [hι, hι, coe_ringOfIntegersComplexConj,
      complexEmbedding_complexConj P.baseField (algebraMap P.baseField ℂ)]
    exact star_star _
  rw [hz, mul_comm z (ι D.πM)]
  simpa only [map_mul, map_natCast, Nat.cast_mul] using congrArg ι D.πM_mul_conj

/-- Both rational auxiliary primes split completely in the host. -/
private theorem auxiliary_split {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁) :
    ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard = finrank ℚ E := by
  let : Fact p.Prime := ⟨hp.elim (· ▸ D.prime_p₀) (· ▸ D.prime_p₁)⟩
  let s := 22 * D.e
  let n := P.q₁ s * P.d
  let ξ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hξ : IsPrimitiveRoot ξ n :=
    Complex.isPrimitiveRoot_exp n (Nat.mul_ne_zero (P.q₁_pos s).ne' P.prime_d.ne_zero)
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ξ⟯ := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hmod : p ≡ 1 [MOD P.q₂ s ^ 2] := hp.elim (· ▸ D.p₀_modEq) (· ▸ D.p₁_modEq)
  exact P.ncard_primesOver_eq_finrank_of_level_modEq_one s
    (IntermediateField.inclusion (P.hostField_le_cyclotomic s hξ))
    (hmod.of_dvd (dvd_pow_self _ two_ne_zero))

open scoped Classical in
/-- Over a completely split auxiliary prime `p`, the places selected by the quadratic
level factor are exactly `f` in number, where `f` is the number of infinite places. -/
theorem card_filter_auxiliaryPrimePlaces_liesOver {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁) :
    (D.auxiliaryPrimePlaces.filter (fun w ↦ w.asIdeal.LiesOver (span {(p : ℤ)}))).card =
      Fintype.card (InfinitePlace E) := by
  classical
  let : Fact p.Prime := ⟨hp.elim (· ▸ D.prime_p₀) (· ▸ D.prime_p₁)⟩
  let pI : Ideal ℤ := span {(p : ℤ)}
  let S := D.auxiliaryPrimePlaces.filter fun w ↦ w.asIdeal.LiesOver pI
  let : IsCMField E := IsCMField.of_isAbelianGalois E
  have : Finite (pI.primesOver (𝓞 E)) := (Algebra.QuasiFinite.finite_primesOver pI).to_subtype
  have he (w : pI.primesOver (𝓞 E)) : w.val.ramificationIdx ℤ = 1 :=
    (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank pI w.val
      (by rw [NumberField.RingOfIntegers.rank]; exact D.auxiliary_split hp)).1
  let e : S ≃ {w : pI.primesOver (𝓞 E) // z ∈ w.val} :=
    { toFun := fun w ↦ ⟨⟨w.val.asIdeal, w.val.isPrime, (Finset.mem_filter.mp w.property).2⟩,
        D.mem_auxiliaryPrimePlaces_iff.mp (Finset.mem_filter.mp w.property).1⟩
      invFun := fun w ↦ ⟨heightOneSpectrumOfLiesOver p w.val.val, Finset.mem_filter.mpr
        ⟨D.mem_auxiliaryPrimePlaces_iff.mpr (by simpa using w.property),
          by simpa using w.val.property.2⟩⟩
      left_inv := fun w ↦ Subtype.ext (HeightOneSpectrum.ext (by simp))
      right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
  obtain ⟨q, hq, hpq, hM⟩ : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ D.p₀ * D.p₁ = p * q := by
    rcases hp with rfl | rfl
    · exact ⟨D.p₁, D.prime_p₁, D.p₀_ne_p₁, rfl⟩
    · exact ⟨D.p₀, D.prime_p₀, D.p₀_ne_p₁.symm, mul_comm ..⟩
  have hc : (q : ℤ) ∉ pI := by
    rw [mem_span_singleton, Int.natCast_dvd_natCast]
    exact fun hd ↦ hpq ((Nat.dvd_prime hq).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)
  have hmul : z * ringOfIntegersComplexConj E z = algebraMap ℤ (𝓞 E) ((p : ℤ) * q) := by
    simp [D.chosen_mul_complexConj, hM]
  have h := Ideal.card_primesOver_eq_two_mul_of_mul_eq_algebraMap
    ((ringOfIntegersComplexConj E).restrictScalars ℤ) (a := z) (r := (p : ℤ)) (c := (q : ℤ))
    (by simpa using (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 E) ≠ 0))
    hc he hmul
  rw [← ENat.card_congr e] at h
  simp only [ENat.card_eq_coe_natCard] at h
  have hcard : (pI.primesOver (𝓞 E)).ncard = 2 * S.card := by
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := S), Fintype.card_coe] using
      (by exact_mod_cast h : Nat.card (pI.primesOver (𝓞 E)) = 2 * Nat.card S)
  rw [D.auxiliary_split hp, IsTotallyComplex.finrank] at hcard
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcard.symm

/-- The product of residue-field sizes at the chosen auxiliary places is `(p₀ * p₁) ^ f`,
where `f` is the number of infinite places of the host. -/
theorem prod_absNorm_auxiliaryPrimePlaces :
    ∏ w ∈ D.auxiliaryPrimePlaces, w.asIdeal.absNorm =
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := by
  classical
  let : Fact D.p₀.Prime := ⟨D.prime_p₀⟩
  let : Fact D.p₁.Prime := ⟨D.prime_p₁⟩
  let : IsCMField E := IsCMField.of_isAbelianGalois E
  let above (p : ℕ) (w : HeightOneSpectrum (𝓞 E)) := w.asIdeal.LiesOver (span {(p : ℤ)})
  have hpart (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces) :
      ¬ above D.p₀ w ↔ above D.p₁ w := by
    dsimp only [above]
    rw [liesOver_span_natCast_iff w.isPrime.ne_top, liesOver_span_natCast_iff w.isPrime.ne_top]
    have hM := w.asIdeal.mul_mem_right (ringOfIntegersComplexConj E z)
      (D.mem_auxiliaryPrimePlaces_iff.mp hw)
    rw [D.chosen_mul_complexConj, Nat.cast_mul] at hM
    have h₀₁ : IsCoprime (D.p₀ : ℤ) (D.p₁ : ℤ) := by
      simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using
        (Nat.coprime_primes D.prime_p₀ D.prime_p₁).2 D.p₀_ne_p₁
    exact ⟨fun h₀ ↦ (w.isPrime.mul_mem_iff_mem_or_mem.mp hM).resolve_left h₀,
      fun h₁ ↦ w.isPrime.notMem_of_isCoprime_of_mem
        (by simpa using h₀₁.symm.map (algebraMap ℤ (𝓞 E))) h₁⟩
  have hblock (p : ℕ) (hp : p = D.p₀ ∨ p = D.p₁) :
      ∏ w ∈ D.auxiliaryPrimePlaces with above p w, w.asIdeal.absNorm =
        p ^ Fintype.card (InfinitePlace E) := by
    let : Fact p.Prime := ⟨hp.elim (· ▸ D.prime_p₀) (· ▸ D.prime_p₁)⟩
    calc
      _ = ∏ _w ∈ D.auxiliaryPrimePlaces with above p _w, p := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have : w.asIdeal.LiesOver (span {(p : ℤ)}) := (Finset.mem_filter.mp hw).2
        exact w.asIdeal.absNorm_eq_of_ncard_primesOver_eq_finrank (D.auxiliary_split hp)
      _ = _ := by
        rw [Finset.prod_const, D.card_filter_auxiliaryPrimePlaces_liesOver hp]
  rw [← Finset.prod_filter_mul_prod_filter_not D.auxiliaryPrimePlaces (above D.p₀),
    Finset.filter_congr hpart, hblock D.p₀ (.inl rfl), hblock D.p₁ (.inr rfl), mul_pow]

end TauCeti.OneSidedBound.AdmissibleData
