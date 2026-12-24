/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Determinant
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.RingTheory.ZMod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Boundary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.FiniteField

/-!
# Relative `K₁` of an ideal with finite semisimple quotient

Let `I` be a two-sided ideal of a ring `R` such that `R ⧸ I` is finite and semisimple. Then
`K₂(R ⧸ I)` is trivial (`TauCeti.AlgebraicK2.instSubsingletonOfFinite`), so by the exact sequence

  `K₂(R ⧸ I) → K₁(R, I) → K₁(R) → K₁(R ⧸ I)`

the relative group `K₁(R, I)` is the kernel of `K₁(R) → K₁(R ⧸ I)`. If moreover `R` is commutative
and `SK₁(R)` is trivial, for instance if `R` is a Euclidean domain, then `SK₁(R, I)` is trivial, so
`K₁(R, I)` is the group of units of `R` congruent to `1` modulo `I`, and every matrix of
determinant one congruent to the identity modulo `I` lies, after stabilization, in the normal
closure of the elementary matrices with parameter in `I`.

For `R = ℤ` and `n` squarefree this gives `SK₁(ℤ, nℤ) = 0`, and `K₁(ℤ, nℤ) = 0` exactly for
`n > 2`. In particular `K₁(ℤ, 5ℤ) = 0`.

The hypotheses on the quotient matter: for a Euclidean domain, `SK₁(R, I)` can be nontrivial when
`R ⧸ I` is finite but not reduced (Bass, Milnor and Serre, for `R = ℤ[i]`).

## Main results

* `TauCeti.idealAlgebraicK1.toAlgebraicK1_ker_injective_of_finite`,
  `TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_finite`: `K₁(R, I) → K₁(R)` is injective
  when `R ⧸ I` is finite and semisimple.
* `TauCeti.specialIdealAlgebraicK1_ker_eq_bot_of_finite`,
  `TauCeti.specialIdealAlgebraicK1_eq_bot_of_finite`: `SK₁(R, I)` is trivial when `SK₁(R)` is
  trivial and `R ⧸ I` is finite and reduced.
* `TauCeti.specialIdealAlgebraicK1_int_eq_bot`: `SK₁(ℤ, nℤ)` is trivial for squarefree `n`.
* `TauCeti.subsingleton_idealAlgebraicK1_int_iff`: for squarefree `n`, the group `K₁(ℤ, nℤ)` is
  trivial exactly when `n > 2`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Theorem 5.7.1 and Corollary 6.1.1.
-/

public section

open TwoSidedIdeal

namespace TauCeti

namespace idealAlgebraicK1

variable {R S : Type*} [Ring R] [Ring S]

/-- For a surjective homomorphism `f : R →+* S` onto a finite semisimple ring, the forgetful map
`K₁(R, ker f) → K₁(R)` is injective. -/
theorem toAlgebraicK1_ker_injective_of_finite {f : R →+* S} (hf : Function.Surjective f)
    [Finite S] [IsSemisimpleRing S] : Function.Injective (toAlgebraicK1 (ker f)) :=
  (AlgebraicK2.map_surjective_iff_toAlgebraicK1_injective hf).1
    (Function.surjective_to_subsingleton _)

/-- For a two-sided ideal `I` with finite semisimple quotient ring, the forgetful map
`K₁(R, I) → K₁(R)` is injective. -/
theorem toAlgebraicK1_injective_of_finite (I : TwoSidedIdeal R) [Finite I.ringCon.Quotient]
    [IsSemisimpleRing I.ringCon.Quotient] : Function.Injective (toAlgebraicK1 I) :=
  (AlgebraicK2.map_mk'_surjective_iff_toAlgebraicK1_injective I).1
    (Function.surjective_to_subsingleton _)

end idealAlgebraicK1

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If `SK₁(R)` is trivial, then `SK₁(R, ker f)` is trivial for every homomorphism `f : R →+* S`
to a finite reduced ring. The homomorphism need not be surjective: its range is again finite and
reduced. -/
theorem specialIdealAlgebraicK1_ker_eq_bot_of_finite (h : specialAlgebraicK1 R = ⊥)
    (f : R →+* S) [Finite S] [IsReduced S] : specialIdealAlgebraicK1 (ker f) = ⊥ := by
  have : IsReduced f.range := isReduced_of_injective f.range.subtype Subtype.val_injective
  have := IsArtinianRing.isSemisimpleRing_of_isReduced f.range
  have hker : ker f.rangeRestrict = ker f := by
    ext x
    simp [mem_ker, Subtype.ext_iff]
  rw [specialIdealAlgebraicK1_eq_bot_iff_toAlgebraicK1_injective h, ← hker]
  exact idealAlgebraicK1.toAlgebraicK1_ker_injective_of_finite f.rangeRestrict_surjective

/-- If `SK₁(R)` is trivial, then `SK₁(R, I)` is trivial for every ideal `I` with finite reduced
quotient ring. -/
theorem specialIdealAlgebraicK1_eq_bot_of_finite (h : specialAlgebraicK1 R = ⊥)
    (I : TwoSidedIdeal R) [Finite I.ringCon.Quotient] [IsReduced I.ringCon.Quotient] :
    specialIdealAlgebraicK1 I = ⊥ :=
  have := IsArtinianRing.isSemisimpleRing_of_isReduced I.ringCon.Quotient
  (specialIdealAlgebraicK1_eq_bot_iff_toAlgebraicK1_injective h).2
    (idealAlgebraicK1.toAlgebraicK1_injective_of_finite I)

end CommRing

/-! ### The integers -/

variable {n : ℕ}

/-- **`SK₁(ℤ, nℤ)` is trivial for squarefree `n`.** -/
theorem specialIdealAlgebraicK1_int_eq_bot (hn : Squarefree n) :
    specialIdealAlgebraicK1 (Ideal.span {(n : ℤ)}).toTwoSided = ⊥ := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have : IsReduced (ZMod n) := isReduced_zmod.2 (.inl hn)
  have hker : ker (Int.castRingHom (ZMod n)) = (Ideal.span {(n : ℤ)}).toTwoSided := by
    ext x
    rw [Ideal.mem_toTwoSided, ← ZMod.ker_intCastRingHom, mem_ker, RingHom.mem_ker]
  rw [← hker]
  exact specialIdealAlgebraicK1_ker_eq_bot_of_finite
    (specialAlgebraicK1_eq_bot_of_euclideanDomain ℤ) _

/-- For squarefree `n`, the relative group `K₁(ℤ, nℤ)` is trivial exactly when `n > 2`. For
`n ≤ 2` it is generated by the class of the unit `-1 ≡ 1 mod n`. -/
theorem subsingleton_idealAlgebraicK1_int_iff (hn : Squarefree n) :
    Subsingleton (idealAlgebraicK1 (Ideal.span {(n : ℤ)}).toTwoSided) ↔ 2 < n := by
  have e := idealAlgebraicK1.detEquiv (specialIdealAlgebraicK1_int_eq_bot hn)
  rw [e.toEquiv.subsingleton_congr, Ideal.asIdeal_toTwoSided]
  -- The units of `ℤ` are `±1`, and `-1 ≡ 1 mod n` exactly when `n ∣ 2`.
  have hmem : (-1 : ℤˣ) ∈ (Ideal.span {(n : ℤ)}).principalUnitGroup ↔ n ∣ 2 := by
    rw [Ideal.mem_principalUnitGroup, Ideal.mem_span_singleton, ← Int.natCast_dvd_natCast]
    simp
  have hdvd : n ∣ 2 ↔ ¬ 2 < n :=
    ⟨fun h ↦ (Nat.le_of_dvd two_pos h).not_gt, fun h ↦ by
      have := hn.ne_zero
      interval_cases n <;> simp_all⟩
  rw [← not_iff_not, ← hdvd, ← hmem, not_subsingleton_iff_nontrivial,
    Subgroup.nontrivial_iff_exists_ne_one]
  constructor
  · rintro ⟨u, hu, h1⟩
    rwa [(Int.units_eq_one_or u).resolve_left h1] at hu
  · exact fun h ↦ ⟨-1, h, by decide⟩

end TauCeti
