/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Inversion
public import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Ring.Parity

/-!
# Uniqueness of Kazhdan–Lusztig polynomials

`TauCeti.PConditions` records the reciprocal characterization of the Kazhdan–Lusztig
polynomials over the integers, using the native Bruhat order and the constructed
`CoxeterSystem.rPolynomial`. It requires support on comparable pairs, diagonal one,
the strict half-degree bound, and the reciprocal identity on each finite Bruhat interval.
The bounded reciprocal is `Polynomial.reflect`, so no negative powers are used.

`TauCeti.PConditions.eq` proves uniqueness by induction on the length difference of the
endpoints. After removing the lower endpoint from the reciprocal sum, all remaining
entries have smaller length difference. Below half the interval length, the difference
between a polynomial and its reciprocal determines the polynomial.

The low-degree coefficient recursion `TauCeti.PConditions.coeff_eq_neg_sum` isolates the
truncation step. Together with the Eulerian identity of Bruhat intervals it forces the constant
coefficient to be one (`TauCeti.PConditions.coeff_zero`). This file does not establish existence
or consistency of the reciprocal identities.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
Theorem 5.1.4.
-/

public section

open Polynomial

namespace TauCeti

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The support, diagonal, degree and reciprocal conditions characterizing the
Kazhdan–Lusztig polynomial family. The indeterminate `X` is customarily denoted by `q`.
The degree bound is imposed only for distinct comparable endpoints, so diagonal entries
are allowed to be one. -/
structure PConditions (P : W → W → ℤ[X]) : Prop where
  /-- Entries outside Bruhat order vanish. -/
  zero_of_not_bruhatLE : ∀ u v, ¬cs.BruhatLE u v → P u v = 0
  /-- Every diagonal entry is one. -/
  diagonal : ∀ w, P w w = 1
  /-- Strict intervals have degree less than half their length difference. -/
  degree_lt : ∀ u v, cs.BruhatLE u v → u ≠ v →
    2 * (P u v).natDegree < cs.length v - cs.length u
  /-- The bounded reciprocal is the convolution with the R-polynomials. -/
  reciprocal : ∀ u v, cs.BruhatLE u v →
    reflect (cs.length v - cs.length u) (P u v) =
      ∑ a ∈ (cs.interval_finite u v).toFinset, cs.rPolynomial u a * P a v

namespace PConditions

variable {cs} {P Q : W → W → ℤ[X]} (hP : PConditions cs P)

include hP

/-- Coefficients at or above half the length difference vanish on a strict interval. -/
theorem coeff_eq_zero {u v : W} (huv : cs.BruhatLE u v) (hne : u ≠ v)
    {k : ℕ} (hk : cs.length v - cs.length u ≤ 2 * k) : (P u v).coeff k = 0 := by
  have hd := hP.degree_lt u v huv hne
  exact coeff_eq_zero_of_natDegree_lt (by omega)

variable [DecidableEq W] in
/-- Removing the lower endpoint from the reciprocal identity gives a triangular equation:
each remaining entry has a strictly larger lower endpoint. -/
theorem reflect_sub {u v : W} (huv : cs.BruhatLE u v) :
    reflect (cs.length v - cs.length u) (P u v) - P u v =
      ∑ a ∈ (cs.interval_finite u v).toFinset.erase u, cs.rPolynomial u a * P a v := by
  classical
  have hu : u ∈ (cs.interval_finite u v).toFinset := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨cs.bruhatLE_refl u, huv⟩
  have hs := Finset.sum_erase_add (s := (cs.interval_finite u v).toFinset)
    (f := fun a => cs.rPolynomial u a * P a v) hu
  rw [cs.rConditions_rPolynomial.diagonal, one_mul] at hs
  rw [hP.reciprocal u v huv, ← hs, add_sub_cancel_right]

variable [DecidableEq W] in
/-- Each coefficient below half the interval length is determined by entries with a
strictly larger lower endpoint. This is the coefficient recursion used for truncation. -/
theorem coeff_eq_neg_sum {u v : W} (huv : cs.BruhatLE u v)
    {k : ℕ} (hk : 2 * k < cs.length v - cs.length u) :
    (P u v).coeff k =
      -∑ a ∈ (cs.interval_finite u v).toFinset.erase u,
        (cs.rPolynomial u a * P a v).coeff k := by
  classical
  have hne : u ≠ v := by
    rintro rfl
    simp at hk
  have hc := congrArg (fun f : ℤ[X] => f.coeff k) (hP.reflect_sub huv)
  have hd := hP.degree_lt u v huv hne
  have hkd : k ≤ cs.length v - cs.length u := by omega
  have hz : (P u v).coeff (cs.length v - cs.length u - k) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_sub, coeff_reflect, revAt_le hkd, hz, zero_sub,
    finsetSum_coeff] at hc
  exact neg_eq_iff_eq_neg.mp hc

/-- Every entry on a comparable pair has constant coefficient one. The proof uses the
Eulerian identity for the actual Bruhat interval, in addition to the reciprocal conditions. -/
theorem coeff_zero {u v : W} (huv : cs.BruhatLE u v) : (P u v).coeff 0 = 1 := by
  classical
  suffices hc : ∀ n u v, cs.BruhatLE u v → cs.length v - cs.length u = n →
      (P u v).coeff 0 = 1 from hc _ u v huv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v huv hd
    by_cases hne : u = v
    · subst v
      simp [hP.diagonal]
    have hlt := huv.length_lt_of_ne hne
    rw [hP.coeff_eq_neg_sum huv (by omega)]
    have hterm : ∀ a ∈ (cs.interval_finite u v).toFinset.erase u,
        (cs.rPolynomial u a * P a v).coeff 0 =
          (-1 : ℤ) ^ (cs.length a - cs.length u) := by
      intro a ha
      obtain ⟨hau, ha⟩ := Finset.mem_erase.mp ha
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
      have hlen := ha.1.length_lt_of_ne (Ne.symm hau)
      have hle := ha.2.length_le
      rw [mul_coeff_zero, cs.rConditions_rPolynomial.coeff_zero ha.1,
        ih (cs.length v - cs.length a) (by omega) a v ha.2 rfl, mul_one]
    rw [Finset.sum_congr rfl hterm]
    have heuler := cs.sum_neg_one_pow_length_eq_zero hne
    have hs : ∑ a ∈ (cs.interval_finite u v).toFinset,
        (-1 : ℤ) ^ (cs.length a - cs.length u) = 0 := by
      rw [← mul_zero ((-1 : ℤ) ^ cs.length u), ← heuler, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
      rw [← pow_add, TauCeti.neg_one_pow_add_eq_sub ha.1.length_le]
    have hu : u ∈ (cs.interval_finite u v).toFinset := by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨cs.bruhatLE_refl u, huv⟩
    have hsum := Finset.sum_erase_add (s := (cs.interval_finite u v).toFinset)
      (f := fun a => (-1 : ℤ) ^ (cs.length a - cs.length u)) hu
    simp only [Nat.sub_self, pow_zero, hs] at hsum
    omega

/-- The reciprocal and strict degree conditions determine at most one family on an arbitrary
Coxeter group. In particular, no finiteness assumption on the group is needed. -/
theorem eq (hQ : PConditions cs Q) : P = Q := by
  classical
  suffices heq : ∀ n u v, cs.length v - cs.length u = n → P u v = Q u v by
    exact funext fun u => funext fun v => heq _ u v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hd
    by_cases huv : cs.BruhatLE u v
    · by_cases hne : u = v
      · subst v
        rw [hP.diagonal, hQ.diagonal]
      · apply Polynomial.eq_of_reflect_sub_eq (hP.degree_lt u v huv hne)
          (hQ.degree_lt u v huv hne)
        rw [hP.reflect_sub huv, hQ.reflect_sub huv]
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨hau, ha⟩ := Finset.mem_erase.mp ha
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
        have hlen := ha.1.length_lt_of_ne (Ne.symm hau)
        have hle := ha.2.length_le
        rw [ih (cs.length v - cs.length a) (by omega) a v rfl]
    · rw [hP.zero_of_not_bruhatLE u v huv, hQ.zero_of_not_bruhatLE u v huv]

omit hP in
/-- The type of families satisfying the reciprocal characterization is a subsingleton.
This statement does not assert that the type is inhabited. -/
instance subsingleton : Subsingleton {P : W → W → ℤ[X] // PConditions cs P} :=
  ⟨fun P Q => Subtype.ext (P.property.eq Q.property)⟩

end PConditions

end TauCeti
