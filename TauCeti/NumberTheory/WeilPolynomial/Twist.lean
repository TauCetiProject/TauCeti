/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.NumberTheory.MahlerMeasure

/-!
# Polynomial twists and the twist degree

Two monic polynomials `P` and `Q` are *twists* of each other at a positive exponent `r` if their
`r`-th Weil powers agree, `TauCeti.weilPower hP r = TauCeti.weilPower hQ r`. The *twist degree*
`TauCeti.twistDegree hP hQ` is the least positive exponent at which this happens, and `0` if there
is none.

For example, `X² - 3X + 3` and `X² + 3X + 3` have the same second Weil power `X² - 3X + 9` and the
same third Weil power `X² + 27`. So their twist degree is `2`, and it does not divide every
exponent at which they are twists.

If `P` and `Q` are the characteristic polynomials of the Frobenius of two abelian varieties over a
finite field, then `P` and `Q` are twists at exponent `r` when the two polynomials of the
Frobenius over the extension of degree `r` agree. A polynomial twist of `P` need not come from an
abelian variety.

## Main results

* `TauCeti.weilPower_eq_weilPower_of_dvd`: twists at exponent `r` are twists at every multiple.
* `TauCeti.weilPower_eq_weilPower_iff`: over an algebraically closed field, `P` and `Q` are twists
  at exponent `r` exactly when the `r`-th powers of their roots agree with multiplicity.
* `TauCeti.rootMultiplicity_zero_eq_of_weilPower_eq`: over a reduced ring, twists have the same
  multiplicity of the root `0`.
* `TauCeti.IsWeilPolynomial.of_weilPower_eq`: a twist of a Weil `q`-polynomial is a Weil
  `q`-polynomial.
* `TauCeti.finite_setOf_exists_weilPower_eq`: a monic integer polynomial has only finitely many
  monic integer twists, over all positive exponents together.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R] {P Q : R[X]}

/-- The twist degree of two monic polynomials: the least positive `r` at which their `r`-th Weil
powers agree, and `0` if there is no such `r`. -/
noncomputable def twistDegree (hP : P.Monic) (hQ : Q.Monic) : ℕ :=
  sInf {r | 0 < r ∧ weilPower hP r = weilPower hQ r}

/-- The defining formula of `twistDegree`. -/
theorem twistDegree_def (hP : P.Monic) (hQ : Q.Monic) :
    twistDegree hP hQ = sInf {r | 0 < r ∧ weilPower hP r = weilPower hQ r} := by
  rw [twistDegree]

/-- The twist degree is symmetric. -/
theorem twistDegree_comm (hP : P.Monic) (hQ : Q.Monic) :
    twistDegree hP hQ = twistDegree hQ hP := by
  simp only [twistDegree_def, eq_comm]

/-- The twist degree is at most every positive exponent at which the Weil powers agree. -/
theorem twistDegree_le {hP : P.Monic} {hQ : Q.Monic} {r : ℕ} (hr : 0 < r)
    (h : weilPower hP r = weilPower hQ r) : twistDegree hP hQ ≤ r := by
  rw [twistDegree_def]
  exact Nat.sInf_le ⟨hr, h⟩

/-- The twist degree is positive exactly when the Weil powers agree at some positive exponent. -/
theorem twistDegree_pos_iff {hP : P.Monic} {hQ : Q.Monic} :
    0 < twistDegree hP hQ ↔ ∃ r, 0 < r ∧ weilPower hP r = weilPower hQ r := by
  rw [twistDegree_def]
  refine ⟨fun h ↦ ?_, fun h ↦
    (Nat.sInf_mem (s := {r | 0 < r ∧ weilPower hP r = weilPower hQ r}) h).1⟩
  exact ⟨_, Nat.sInf_mem (Nat.nonempty_of_pos_sInf h)⟩

/-- If the twist degree is positive, the Weil powers agree at the twist degree. -/
theorem weilPower_twistDegree {hP : P.Monic} {hQ : Q.Monic} (h : 0 < twistDegree hP hQ) :
    weilPower hP (twistDegree hP hQ) = weilPower hQ (twistDegree hP hQ) := by
  rw [twistDegree_def] at h ⊢
  exact (Nat.sInf_mem (Nat.nonempty_of_pos_sInf h)).2

/-- The twist degree of a monic polynomial with itself is `1`. -/
@[simp]
theorem twistDegree_self (hP : P.Monic) : twistDegree hP hP = 1 :=
  le_antisymm (twistDegree_le one_pos rfl) (twistDegree_pos_iff.mpr ⟨1, one_pos, rfl⟩)

/-- The twist degree is `1` exactly when the two polynomials are equal. -/
@[simp]
theorem twistDegree_eq_one_iff {hP : P.Monic} {hQ : Q.Monic} :
    twistDegree hP hQ = 1 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := weilPower_twistDegree (h ▸ one_pos : 0 < twistDegree hP hQ)
    rwa [h, weilPower_one, weilPower_one] at this
  · rintro rfl
    exact twistDegree_self hP

/-- If the Weil powers of `P` and `Q` agree at exponent `r`, they agree at every multiple of
`r`. -/
theorem weilPower_eq_weilPower_of_dvd {hP : P.Monic} {hQ : Q.Monic} {r s : ℕ}
    (h : weilPower hP r = weilPower hQ r) (hrs : r ∣ s) : weilPower hP s = weilPower hQ s := by
  obtain ⟨t, rfl⟩ := hrs
  rw [← weilPower_weilPower hP, ← weilPower_weilPower hQ]
  simp only [h]

/-- Monic polynomials with the same Weil power at some exponent have the same degree. -/
theorem natDegree_eq_of_weilPower_eq {hP : P.Monic} {hQ : Q.Monic} {r : ℕ}
    (h : weilPower hP r = weilPower hQ r) : P.natDegree = Q.natDegree := by
  simpa using congrArg natDegree h

section Roots

variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]

/-- Let `P` and `Q` split over a field `K` containing `R`. Their `r`-th Weil powers agree exactly
when the `r`-th powers of their roots in `K` agree, with multiplicity. -/
theorem weilPower_eq_weilPower_iff_of_splits (hP : P.Monic) (hQ : Q.Monic)
    (hsP : (P.map (algebraMap R K)).Splits) (hsQ : (Q.map (algebraMap R K)).Splits) (r : ℕ) :
    weilPower hP r = weilPower hQ r ↔
      (P.aroots K).map (· ^ r) = (Q.aroots K).map (· ^ r) := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_injective _ (FaithfulSMul.algebraMap_injective R K) ?_⟩
  · rw [← aroots_weilPower_of_splits hP hsP, ← aroots_weilPower_of_splits hQ hsQ, h]
  · have hprod := congrArg (fun m : Multiset K ↦ (m.map fun a ↦ X - C a).prod) h
    simpa only [map_weilPower_of_splits hP hsP, map_weilPower_of_splits hQ hsQ,
      Multiset.map_map, Function.comp_def] using hprod

/-- Over an algebraically closed field `K` containing `R`, the `r`-th Weil powers of `P` and `Q`
agree exactly when the `r`-th powers of their roots agree, with multiplicity. -/
theorem weilPower_eq_weilPower_iff [IsAlgClosed K] (hP : P.Monic) (hQ : Q.Monic) (r : ℕ) :
    weilPower hP r = weilPower hQ r ↔
      (P.aroots K).map (· ^ r) = (Q.aroots K).map (· ^ r) :=
  weilPower_eq_weilPower_iff_of_splits hP hQ (IsAlgClosed.splits _) (IsAlgClosed.splits _) r

end Roots

/-- The case of an integral domain of `rootMultiplicity_zero_eq_of_weilPower_eq`. -/
private theorem rootMultiplicity_zero_eq_of_isDomain [IsDomain R] {hP : P.Monic} {hQ : Q.Monic}
    {r : ℕ} (hr : 0 < r) (h : weilPower hP r = weilPower hQ r) :
    P.rootMultiplicity 0 = Q.rootMultiplicity 0 := by
  classical
  let K := AlgebraicClosure (FractionRing R)
  have hinj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  have key (S : R[X]) : S.rootMultiplicity 0 = ((S.aroots K).map (· ^ r)).count 0 := by
    rw [eq_rootMultiplicity_map hinj, map_zero, ← count_roots, ← aroots_def,
      Multiset.count_map, Multiset.count_eq_card_filter_eq]
    simp only [eq_comm (a := (0 : K)), pow_eq_zero_iff hr.ne']
  rw [key, key, (weilPower_eq_weilPower_iff hP hQ r).mp h]

/-- Over a reduced ring, monic polynomials whose Weil powers agree at a positive exponent have the
same multiplicity of the root `0`. -/
theorem rootMultiplicity_zero_eq_of_weilPower_eq [IsReduced R] {hP : P.Monic} {hQ : Q.Monic}
    {r : ℕ} (hr : 0 < r) (h : weilPower hP r = weilPower hQ r) :
    P.rootMultiplicity 0 = Q.rootMultiplicity 0 := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim P Q]
  have key {A B : R[X]} {hA : A.Monic} {hB : B.Monic} (h : weilPower hA r = weilPower hB r) :
      A.rootMultiplicity 0 ≤ B.rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hB.ne_zero, map_zero, sub_zero, X_pow_dvd_iff]
    intro d hd
    refine (nilpotent_iff_mem_prime.mpr fun J hJ ↦ ?_).eq_zero
    let f := Ideal.Quotient.mk J
    have hf : weilPower (hA.map f) r = weilPower (hB.map f) r := by
      rw [← map_weilPower f hA, ← map_weilPower f hB, h]
    have hdvd : (X - C 0) ^ A.rootMultiplicity 0 ∣ A := pow_rootMultiplicity_dvd A 0
    have hle : A.rootMultiplicity 0 ≤ (B.map f).rootMultiplicity 0 := by
      rw [← rootMultiplicity_zero_eq_of_isDomain hr hf,
        le_rootMultiplicity_iff (hA.map f).ne_zero]
      simpa using Polynomial.map_dvd f hdvd
    rw [le_rootMultiplicity_iff (hB.map f).ne_zero, map_zero, sub_zero, X_pow_dvd_iff] at hle
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [f] using hle d hd)
  exact le_antisymm (key h) (key h.symm)

/-- A twist of a Weil `q`-polynomial is a Weil `q`-polynomial: if a monic `Q` has the same Weil
power as `P` at a positive exponent, then `Q` is a Weil `q`-polynomial. -/
theorem IsWeilPolynomial.of_weilPower_eq {q : ℕ} {P Q : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hQ : Q.Monic) {r : ℕ} (hr : 0 < r)
    (h : TauCeti.weilPower hP.monic r = TauCeti.weilPower hQ r) : IsWeilPolynomial q Q :=
  (isWeilPolynomial_weilPower_iff hQ hr).mp (h ▸ hP.weilPower r)

/-- A monic integer polynomial `P` has only finitely many monic integer twists: there are only
finitely many monic `Q` whose Weil power agrees with that of `P` at some positive exponent. -/
theorem finite_setOf_exists_weilPower_eq {P : ℤ[X]} (hP : P.Monic) :
    {Q : ℤ[X] | ∃ hQ : Q.Monic, ∃ r, 0 < r ∧ weilPower hP r = weilPower hQ r}.Finite := by
  -- A root of a twist has the same modulus as some root of `P`, so the roots are bounded.
  refine (Polynomial.finite_monic_norm_aroots_le P.natDegree
    ((P.aroots ℂ).map (‖·‖)).sum).subset ?_
  rintro Q ⟨hQ, r, hr, h⟩
  refine ⟨hQ, (natDegree_eq_of_weilPower_eq h).ge, fun z hz ↦ ?_⟩
  have hz' : z ^ r ∈ (P.aroots ℂ).map (· ^ r) := by
    rw [(weilPower_eq_weilPower_iff hP hQ r).mp h]
    exact Multiset.mem_map_of_mem _ hz
  obtain ⟨α, hα, hαz⟩ := Multiset.mem_map.mp hz'
  have hnorm : ‖z‖ = ‖α‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hr.ne').mp
    (by rw [← norm_pow, ← norm_pow, hαz])
  rw [hnorm]
  exact Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ hα)

end TauCeti
