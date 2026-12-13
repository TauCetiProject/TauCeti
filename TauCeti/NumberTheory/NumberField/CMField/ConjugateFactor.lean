/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.RingTheory.RamificationInertia.ConjugateFactors
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Contraction of primes selected by a conjugate factor

In a CM field, suppose `z · conj z` vanishes to order one at every prime above a given
rational prime. Among the primes above each prime of the maximal real subfield, precisely
one contains `z`. Contraction thus reindexes the chosen residue factors by primes of the
real subfield. In particular this applies to a factor `z · conj z = p` of a completely
split rational prime `p`.

This realizes the conjugate-pair selection used in `New.Data.isSplitLevel_piNPlaces`
and `New.Data.card_piNPlaces` in `grh/src/New/UpperBound/Objects/Columns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`, by contraction
rather than by counting pairs.

Prime by prime, if `a · conj a = r · c` with `r ∤ c`, a prime of ramification index one above
`r` contains `a` exactly when its complex conjugate does not
(`Ideal.mem_complexConj_smul_iff_notMem_of_mul_eq`).
-/

public section

open NumberField NumberField.IsCMField
open scoped Pointwise

namespace Ideal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If `z · conj z` belongs to each prime over `p` but not its square, contraction identifies
those primes containing `z` with the primes over `p` in the maximal real subfield. -/
noncomputable def primesOverConjugateFactorEquiv (p : Ideal ℤ) (z : 𝓞 E)
    (hz : ∀ P : p.primesOver (𝓞 E),
      z * ringOfIntegersComplexConj E z ∈ P.val ∧
      z * ringOfIntegersComplexConj E z ∉ P.val ^ 2) :
    {P : p.primesOver (𝓞 E) // z ∈ P.val} ≃ p.primesOver (𝓞 (maximalRealSubfield E)) := by
  classical
  let R := 𝓞 (maximalRealSubfield E)
  let f (P : {P : p.primesOver (𝓞 E) // z ∈ P.val}) : p.primesOver R :=
    ⟨P.val.val.under R, inferInstance, inferInstance⟩
  let c := (ringOfIntegersComplexConj E).restrictScalars ℤ
  let e := primesOverEquivSumOfConjugateFactors p c z hz
  have he₀ (P : {P : p.primesOver (𝓞 E) // z ∈ P.val}) : (e (.inl P)).val = P.val.val :=
    congrArg Subtype.val (primesOverEquivSumOfConjugateFactors_apply_inl p c z hz P)
  have he₁ (P : {P : p.primesOver (𝓞 E) // z ∈ P.val}) :
      (e (.inr P)).val = complexConj E • P.val.val :=
    (congrArg Subtype.val (primesOverEquivSumOfConjugateFactors_apply_inr p c z hz P)).trans
      (coe_smul_primesOver c P.val)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro P Q heq
    have hu : P.val.val.under R = Q.val.val.under R := congrArg Subtype.val heq
    obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R (𝓞 E)
      (E ≃ₐ[maximalRealSubfield E] E) _ _ hu
    have hcard : Nat.card (E ≃ₐ[maximalRealSubfield E] E) = 2 :=
      (IsGalois.card_aut_eq_finrank _ _).trans (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
    by_cases hσ₁ : σ = 1
    · exact Subtype.ext (Subtype.ext (by simpa [hσ₁] using hσ.symm))
    have hσc := ExistsUnique.unique (Nat.card_eq_two_iff' 1 |>.mp hcard) hσ₁ (complexConj_ne_one E)
    have hsame : e (.inl Q) = e (.inr P) :=
      Subtype.ext ((he₀ Q).trans ((hσc ▸ hσ).trans (he₁ P).symm))
    exact (Sum.inl_ne_inr (e.injective hsame)).elim
  · intro Q
    obtain ⟨P⟩ : Nonempty (Q.val.primesOver (𝓞 E)) := inferInstance
    let P' : p.primesOver (𝓞 E) := ⟨P.val, P.property.1, Ideal.LiesOver.trans P.val Q.val p⟩
    obtain ⟨S | S, hS⟩ := e.surjective P'
    · have hmap : S.val.val = P.val := (he₀ S).symm.trans (congrArg Subtype.val hS)
      exact ⟨S, Subtype.ext ((congrArg (under R) hmap).trans P.property.2.over.symm)⟩
    · have hmap : complexConj E • S.val.val = P.val :=
        (he₁ S).symm.trans (congrArg Subtype.val hS)
      exact ⟨S, Subtype.ext ((under_smul R S.val.val (complexConj E)).symm.trans
        ((congrArg (under R) hmap).trans P.property.2.over.symm))⟩

/-- In a CM field, let `a * conj a = r * c` with `r ≠ 0` and `r ∤ c`. A prime above `r` of
ramification index one contains `a` exactly when its complex conjugate does not. -/
theorem mem_complexConj_smul_iff_notMem_of_mul_eq {r c : ℤ} {a : 𝓞 E} (hr : r ≠ 0)
    (hc : ¬r ∣ c) (ha : a * ringOfIntegersComplexConj E a = r * c)
    (R : (span {r}).primesOver (𝓞 E)) (he : R.val.ramificationIdx ℤ = 1) :
    a ∈ ((complexConj E).restrictScalars ℚ • R).val ↔ a ∉ R.val := by
  have hR : ringOfIntegersComplexConj E a ∈ R.val ↔ a ∉ R.val :=
    R.val.mem_iff_notMem_of_mul_eq_algebraMap (r := r) (c := c) (by simpa using hr)
      (by rwa [mem_span_singleton]) he (by simpa [mul_comm] using ha)
  have hσ : a ∈ R.val.map (ringOfIntegersComplexConj E) ↔
      ringOfIntegersComplexConj E a ∈ R.val := by
    rw [← (AlgEquiv.symm_apply_eq _).2 (ringOfIntegersComplexConj_apply_apply E a).symm]
    exact (symm_apply_mem_of_equiv_iff (f := (ringOfIntegersComplexConj E).toRingEquiv)).symm
  simpa only [TauCeti.coe_smul_primesOver_ringOfIntegers, AlgEquiv.restrictScalars_smul_ideal,
    ← IsCMField.map_ringOfIntegersComplexConj_eq_smul, hσ] using hR

/-- The reindexing of the chosen primes is contraction of the ideal. -/
@[simp] theorem primesOverConjugateFactorEquiv_apply (p : Ideal ℤ) (z : 𝓞 E)
    (hz : ∀ P : p.primesOver (𝓞 E),
      z * ringOfIntegersComplexConj E z ∈ P.val ∧
      z * ringOfIntegersComplexConj E z ∉ P.val ^ 2)
    (P : {P : p.primesOver (𝓞 E) // z ∈ P.val}) :
    (primesOverConjugateFactorEquiv p z hz P).val =
      P.val.val.under (𝓞 (maximalRealSubfield E)) := (rfl)

end Ideal

namespace TauCeti.NumberField

open Ideal IsDedekindDomain Module

/-- Over a completely split rational prime of a CM field, a conjugate factor whose product
with its conjugate has valuation one selects as many primes as there are infinite places. -/
theorem card_conjugateFactor_places {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {p : ℕ} {a : 𝓞 E} {c : ℤ}
    (hs : ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard = finrank ℚ E)
    (hc : c ∉ span {(p : ℤ)})
    (hmul : a * ringOfIntegersComplexConj E a = algebraMap ℤ (𝓞 E) ((p : ℤ) * c))
    {W : Finset (HeightOneSpectrum (𝓞 E))}
    (hW : ∀ w, w ∈ W ↔ w.asIdeal.LiesOver (span {(p : ℤ)}) ∧ a ∈ w.asIdeal) :
    W.card = Fintype.card (InfinitePlace E) := by
  classical
  let P : Ideal ℤ := span {(p : ℤ)}
  -- The zero ideal has just one prime above it, whereas the CM degree is positive and even.
  have hp₀ : p ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, span_singleton_zero, primesOver_bot, Set.ncard_singleton,
      IsTotallyComplex.finrank] at hs
    omega
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero (hs.trans_ne finrank_pos.ne')
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver P := hQ.2
  have hP : P.IsPrime := by rw [Q.over_def P]; infer_instance
  let : Fact p.Prime := ⟨Nat.prime_iff_prime_int.mpr <|
    (span_singleton_prime (Int.ofNat_ne_zero.mpr hp₀)).mp hP⟩
  have : Finite (P.primesOver (𝓞 E)) := (Algebra.QuasiFinite.finite_primesOver P).to_subtype
  have he (w : P.primesOver (𝓞 E)) : w.val.ramificationIdx ℤ = 1 :=
    w.val.ramificationIdx_eq_one_of_ncard_primesOver_int_eq_finrank P hs
  let e : W ≃ {w : P.primesOver (𝓞 E) // a ∈ w.val} :=
    { toFun := fun w ↦ ⟨⟨w.val.asIdeal, w.val.isPrime, ((hW w.val).mp w.property).1⟩,
        ((hW w.val).mp w.property).2⟩
      invFun := fun w ↦ ⟨heightOneSpectrumOfLiesOver p w.val.val, (hW _).mpr
        ⟨by simpa using w.val.property.2, by simpa using w.property⟩⟩
      left_inv := fun w ↦ Subtype.ext (HeightOneSpectrum.ext (by simp))
      right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
  have h := Ideal.card_primesOver_eq_two_mul_of_mul_eq_algebraMap
    ((ringOfIntegersComplexConj E).restrictScalars ℤ) (r := (p : ℤ)) (c := c)
    (by simpa using (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 E) ≠ 0))
    hc he hmul
  rw [← ENat.card_congr e] at h
  simp only [ENat.card_eq_coe_natCard] at h
  have hcard : (P.primesOver (𝓞 E)).ncard = 2 * W.card := by
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := W), Fintype.card_coe] using
      (by exact_mod_cast h : Nat.card (P.primesOver (𝓞 E)) = 2 * Nat.card W)
  rw [hs, IsTotallyComplex.finrank] at hcard
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add]
  omega

end TauCeti.NumberField
