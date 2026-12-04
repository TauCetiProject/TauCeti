/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Square-zero braid generators

Let `cs` be a Coxeter system. If a family in a monoid with zero satisfies the braid relations
and each generator squares to zero, then every non-reduced word evaluates to zero.
Together with Matsumoto's theorem, this gives the nilCoxeter multiplication rule: products
along reduced expressions multiply to the product for the group element when lengths add,
and to zero otherwise.

`CoxeterSystem.existsUnique_nilCoxeterLift` constructs the unique family indexed by the
Coxeter group with these multiplication laws and the prescribed simple generators. This
applies both to nilCoxeter algebras and to polynomial divided-difference operators, without
requiring a domain or a faithful representation.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Section 2.2 (the nilHecke relations).
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Section 3.3 (the word property).

The reduced-expression independence is supplied by `TauCeti.matsumoto`.
-/

public section

namespace CoxeterSystem

variable {B W G : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) [MonoidWithZero G] (f : B → G)
    (hself : ∀ i, f i * f i = 0)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)

include hself hbraid

/-- Square-zero generators satisfying the braid relations annihilate every non-reduced word.
No finiteness assumption on the Coxeter system is needed. -/
theorem prod_map_eq_zero_of_not_isReduced {ω : List B} (hω : ¬cs.IsReduced ω) :
    (ω.map f).prod = 0 := by
  classical
  induction ω with
  | nil => exact (hω (by simp [IsReduced])).elim
  | cons i ω ih =>
    by_cases hred : cs.IsReduced ω
    · have hd : cs.IsLeftDescent (cs.wordProd ω) i := by
        by_contra hn
        exact hω (cs.isReduced_cons_of_not_isLeftDescent hn hred rfl)
      obtain ⟨τ, hτ, hprod⟩ := cs.exists_isReduced (cs.simple i * cs.wordProd ω)
      have hcons : cs.IsReduced (i :: τ) :=
        cs.isReduced_cons_of_isLeftDescent hd hτ hprod.symm
      have heq : cs.wordProd ω = cs.wordProd (i :: τ) := by
        rw [cs.wordProd_cons, ← hprod, cs.simple_mul_simple_cancel_left]
      have hev := TauCeti.matsumoto cs f hbraid hred hcons heq
      simp only [List.map_cons, List.prod_cons] at hev ⊢
      rw [hev, ← mul_assoc, hself, zero_mul]
    · simp [ih hred]

/-- If a family indexed by a Coxeter group agrees with evaluation on reduced words, its
products obey the nilCoxeter rule for square-zero braid generators. This lets a consumer use
any construction of the reduced-word family. -/
theorem mul_eq_ite_of_reducedWordLift (F : W → G)
    (hF : ∀ ω : List B, cs.IsReduced ω → F (cs.wordProd ω) = (ω.map f).prod)
    (v w : W) :
    F v * F w = if cs.length (v * w) = cs.length v + cs.length w then F (v * w) else 0 := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  obtain ⟨τ, hτ, rfl⟩ := cs.exists_isReduced w
  have hred : cs.IsReduced (ω ++ τ) ↔
      cs.length (cs.wordProd ω * cs.wordProd τ) =
        cs.length (cs.wordProd ω) + cs.length (cs.wordProd τ) := by
    simp only [IsReduced, cs.wordProd_append, List.length_append, hω.eq, hτ.eq]
  rw [hF ω hω, hF τ hτ, ← List.prod_append, ← List.map_append]
  split_ifs with h
  · rw [← cs.wordProd_append, hF (ω ++ τ) (hred.mpr h)]
  · exact cs.prod_map_eq_zero_of_not_isReduced f hself hbraid (mt hred.mp h)

/-- Square-zero braid generators extend uniquely to a family `F` on the Coxeter group with
`F 1 = 1`, the prescribed simple values, and nilCoxeter multiplication. In particular, the
extension is a function on the group, rather than a group homomorphism. -/
theorem existsUnique_nilCoxeterLift :
    ∃! F : W → G, F 1 = 1 ∧ (∀ i, F (cs.simple i) = f i) ∧
      ∀ v w, F v * F w =
        if cs.length (v * w) = cs.length v + cs.length w then F (v * w) else 0 := by
  classical
  obtain ⟨F, hF, huniq⟩ := TauCeti.existsUnique_reducedWordLift cs f hbraid
  have hFone : F 1 = 1 := by
    simpa using hF [] (by simp [IsReduced])
  have hFsimple : ∀ i, F (cs.simple i) = f i := by
    intro i
    simpa using hF [i] (by simp [IsReduced])
  refine ⟨F, ⟨hFone, hFsimple, cs.mul_eq_ite_of_reducedWordLift f hself hbraid F hF⟩, ?_⟩
  rintro F' ⟨hF'one, hF'simple, hF'mul⟩
  apply huniq F'
  intro ω hω
  induction ω with
  | nil => simpa using hF'one
  | cons i ω ih =>
    have htail : cs.IsReduced ω := by simpa using hω.drop 1
    have hadd : cs.length (cs.simple i * cs.wordProd ω) =
        cs.length (cs.simple i) + cs.length (cs.wordProd ω) := by
      rw [← cs.wordProd_cons, hω.eq, htail.eq, cs.length_simple, List.length_cons,
        Nat.add_comm]
    have hm := hF'mul (cs.simple i) (cs.wordProd ω)
    simp only [hadd, ↓reduceIte] at hm
    rw [cs.wordProd_cons, ← hm, hF'simple, ih htail]
    simp

end CoxeterSystem
