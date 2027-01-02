/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# The ramification index and residue degree of a Galois extension up to isomorphism

Mathlib defines `Ideal.ramificationIdxIn p B` and `Ideal.inertiaDegIn p B` as the ramification index
and the residue degree of one chosen prime of `B` above `p`. They do not depend on the choice when
`B` is a Galois extension of the base ring `A`. This file shows that they then depend only on the
isomorphism class of `B` as an `A`-algebra.

## Main results

* `Ideal.ramificationIdxIn_congr`: `p.ramificationIdxIn B = p.ramificationIdxIn C` for an
  `A`-algebra isomorphism `B ≃ₐ[A] C`.
* `Ideal.inertiaDegIn_congr`: `p.inertiaDegIn B = p.inertiaDegIn C` for such an isomorphism.
-/

public section

namespace Ideal

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- An algebra isomorphism preserves the existence of a prime above `p`. -/
private theorem exists_isPrime_liesOver_of_algEquiv (e : B ≃ₐ[A] C) {p : Ideal A}
    (h : ∃ P : Ideal B, P.IsPrime ∧ P.LiesOver p) : ∃ P : Ideal C, P.IsPrime ∧ P.LiesOver p :=
  let ⟨P, _, _⟩ := h
  ⟨P.map (e : B →+* C), map_isPrime_of_equiv (e : B ≃+* C), map_equiv_liesOver P p e⟩

variable (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

include G

/-- **The ramification index of a Galois extension is an isomorphism invariant.** If `B` is Galois
over `A` with group `G`, then the ramification indices of `p` in `B` and in an isomorphic
`A`-algebra agree. -/
theorem ramificationIdxIn_congr (e : B ≃ₐ[A] C) (p : Ideal A) :
    p.ramificationIdxIn B = p.ramificationIdxIn C := by
  by_cases h : ∃ P : Ideal C, P.IsPrime ∧ P.LiesOver p
  · obtain ⟨_, _⟩ := h.choose_spec
    have : (h.choose.map (e.symm : C →+* B)).IsPrime := map_isPrime_of_equiv (e.symm : C ≃+* B)
    have : (h.choose.map (e.symm : C →+* B)).LiesOver p := map_equiv_liesOver h.choose p e.symm
    rw [ramificationIdxIn_eq_ramificationIdx p (h.choose.map (e.symm : C →+* B)) G,
      ramificationIdx_map_algEquiv, ramificationIdxIn, dite_eq_left h]
  · rw [ramificationIdxIn, ramificationIdxIn, dite_eq_right h,
      dite_eq_right (h ∘ exists_isPrime_liesOver_of_algEquiv e)]

/-- **The residue degree of a Galois extension is an isomorphism invariant.** If `B` is Galois
over `A` with group `G`, then the residue degrees of `p` in `B` and in an isomorphic `A`-algebra
agree. -/
theorem inertiaDegIn_congr (e : B ≃ₐ[A] C) (p : Ideal A) :
    p.inertiaDegIn B = p.inertiaDegIn C := by
  by_cases h : ∃ P : Ideal C, P.IsPrime ∧ P.LiesOver p
  · obtain ⟨_, _⟩ := h.choose_spec
    have : (h.choose.map (e.symm : C →+* B)).IsPrime := map_isPrime_of_equiv (e.symm : C ≃+* B)
    have : (h.choose.map (e.symm : C →+* B)).LiesOver p := map_equiv_liesOver h.choose p e.symm
    rw [inertiaDegIn_eq_inertiaDeg p (h.choose.map (e.symm : C →+* B)) G,
      inertiaDeg_map_algEquiv, inertiaDegIn, dite_eq_left h]
  · rw [inertiaDegIn, inertiaDegIn, dite_eq_right h,
      dite_eq_right (h ∘ exists_isPrime_liesOver_of_algEquiv e)]

end Ideal
