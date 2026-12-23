/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.ResidueDegree.Compositum
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Complete splitting after adjoining roots of unity

A rational prime splitting completely in a number field `K` continues to split completely in
`K(μₙ)` if it is congruent to one modulo `n`. The relative cyclotomic extension is unramified at
that prime, and the residue degree is the least common multiple of the original residue degree
and the order of the prime modulo `n` (`Ideal.inertiaDeg_eq_lcm_of_isCyclotomicExtension_rat`).
-/

public section

open NumberField Ideal

namespace IsCyclotomicExtension

/-- If `q` splits completely in `K` and `q ≡ 1 mod n`, then it splits completely in the
`n`-th cyclotomic extension `E/K`. -/
theorem ncard_primesOver_eq_finrank_of_modEq_one {K E : Type*} [Field K] [NumberField K]
    [Field E] [CharZero E] [Algebra K E] {n q : ℕ} [IsCyclotomicExtension {n} K E]
    (hq : q.Prime) (hmod : q ≡ 1 [MOD n])
    (hsplit : ((span {(q : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K) :
    ((span {(q : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hq.ne_one (by simpa [Nat.ModEq] using hmod)
  have : NeZero n := ⟨hn⟩
  have : NumberField E := IsCyclotomicExtension.numberField {n} K E
  have : Fact q.Prime := ⟨hq⟩
  have hcop : q.Coprime n := Nat.coprime_of_mul_modEq_one 1 (by simpa using hmod)
  have hcast : (q : ZMod n) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff q 1 n).mpr hmod
  rw [← RingOfIntegers.rank] at hsplit ⊢
  refine (Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    _).2 ?_
  rintro Q ⟨hQ, hQover⟩
  let P : Ideal (𝓞 K) := Q.under (𝓞 K)
  have : P.LiesOver (span {(q : ℤ)}) := LiesOver.tower_bot Q P _
  have hP := ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (span {(q : ℤ)}) P hsplit
  have hnot : (n : 𝓞 K) ∉ P :=
    (P.natCast_mem_iff_dvd_of_liesOver).not.mpr (hq.coprime_iff_not_dvd.mp hcop)
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := isUnramifiedAt_of_natCast_notMem E n hnot Q
  constructor
  · rw [ramificationIdx_tower (q := P), ramificationIdx_eq_one Q (𝓞 K), hP.1, mul_one]
  · rw [Q.inertiaDeg_eq_lcm_of_isCyclotomicExtension_rat (F := K) hq hcop, hP.2, hcast,
      orderOf_one, Nat.lcm_one_left]

end IsCyclotomicExtension
