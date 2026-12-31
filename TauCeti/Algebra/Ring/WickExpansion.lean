/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Commutator
import Mathlib.Tactic.NoncommRing

/-!
# Wick expansions in an arbitrary ring

This file expands an ordered product of letters past a power in a possibly noncommutative ring.
Each position in the word is marked either uncontracted or contracted. The positions, rather than
the values of the letters, are chosen, so repeated letters remain distinct choices with their
correct multiplicities.

The one-letter step reuses
`TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq`; the work here is the finite
positional-subset expansion for an entire ordered word. This normal-ordering identity is useful
for Weyl algebras and enveloping algebras of two-step nilpotent Lie algebras, without any grading,
characteristic, or vertex-algebra assumptions.

The definitions and proof are ported from Fedor K. Popov's Apache-2.0 Lean VOA repository. We
thank Fedor K. Popov and Leonardo Rastelli for the original port and its mathematics.
-/

public section

namespace TauCeti.WickExpansion

/-- The two markings of every position in a word.

The first list records uncontracted positions and the second contracted positions. Recursing on
the list, instead of passing to a set of values, retains the multiplicities of repeated letters.
-/
def choices {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | x :: xs =>
      ((choices xs).map fun p => (x :: p.1, p.2)) ++
        ((choices xs).map fun p => (p.1, x :: p.2))

/-- The summand belonging to one positional marking, with uncontracted letters before contracted
letters. -/
def wickTerm {R ι : Type*} [Ring R] (F : R) (a b : ι → R) (k : ℕ)
    (p : List ι × List ι) : R :=
  (-1 : R) ^ p.2.length * (k.descFactorial p.2.length : R) *
    (F ^ (k - p.2.length) * (p.1.map a).prod * (p.2.map b).prod)

/-- The finite Wick expansion, with one summand for every positional marking of the word. -/
def wickSum {R ι : Type*} [Ring R] (F : R) (a b : ι → R) (k : ℕ) (xs : List ι) : R :=
  ((choices xs).map (wickTerm F a b k)).sum

private theorem b_comm_prod {R ι : Type*} [Ring R] (a b : ι → R)
    (hAB : ∀ i j, a i * b j = b j * a i) (x : ι) (xs : List ι) :
    b x * (xs.map a).prod = (xs.map a).prod * b x := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc, ← ih, ← mul_assoc, ← hAB y x, mul_assoc]

private theorem coefficient_succ {R : Type*} [Ring R] (k t : ℕ) :
    (-1 : R) ^ (t + 1) * (k.descFactorial (t + 1) : R) =
      -((k - t : ℕ) : R) * ((-1 : R) ^ t * (k.descFactorial t : R)) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  simp only [mul_neg_one, neg_mul]
  congr 1
  calc
    (-1 : R) ^ t * ((k - t : ℕ) * (k.descFactorial t : R)) =
        ((-1 : R) ^ t * (k - t : ℕ)) * (k.descFactorial t : R) :=
      (mul_assoc _ _ _).symm
    _ = ((k - t : ℕ) * (-1 : R) ^ t) * (k.descFactorial t : R) := by
      rw [((k - t).cast_commute ((-1 : R) ^ t)).eq]
    _ = (k - t : ℕ) * ((-1 : R) ^ t * (k.descFactorial t : R)) :=
      mul_assoc _ _ _

private theorem coefficient_comm {R : Type*} [Ring R] (y : R) (k t : ℕ) :
    y * ((-1 : R) ^ t * (k.descFactorial t : R)) =
      ((-1 : R) ^ t * (k.descFactorial t : R)) * y := by
  calc
    y * ((-1 : R) ^ t * (k.descFactorial t : R)) =
        (y * (-1 : R) ^ t) * (k.descFactorial t : R) := by rw [mul_assoc]
    _ = ((-1 : R) ^ t * y) * (k.descFactorial t : R) := by
      rw [((Commute.neg_one_right y).pow_right t).eq]
    _ = (-1 : R) ^ t * (y * (k.descFactorial t : R)) := by rw [mul_assoc]
    _ = (-1 : R) ^ t * ((k.descFactorial t : R) * y) := by
      rw [((k.descFactorial t).cast_commute y).eq]
    _ = ((-1 : R) ^ t * (k.descFactorial t : R)) * y := by rw [mul_assoc]

private theorem move_letter {R : Type*} [Ring R] {F A B : R}
    (hFA : F * A - A * F = B) (hFB : F * B = B * F) (r : ℕ) :
    A * F ^ r = F ^ r * A - (r : R) * (F ^ (r - 1) * B) := by
  have hAF : A * F = F * A + -B := by
    rw [← sub_eq_add_neg, ← hFA]
    abel
  have hcommB : Commute F B := hFB
  have hcomm : Commute F (-B) := hcommB.neg_right
  have h := TauCeti.Associative.mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq hAF hcomm r
  simpa only [nsmul_eq_mul, mul_neg, sub_eq_add_neg] using h

private theorem wickTerm_step {R ι : Type*} [Ring R] (F : R) (a b : ι → R)
    (hFA : ∀ i, F * a i - a i * F = b i) (hFB : ∀ i, F * b i = b i * F)
    (hAB : ∀ i j, a i * b j = b j * a i) (k : ℕ) (x : ι)
    (p : List ι × List ι) :
    a x * wickTerm F a b k p =
      wickTerm F a b k (x :: p.1, p.2) + wickTerm F a b k (p.1, x :: p.2) := by
  let t := p.2.length
  by_cases ht : t ≤ k
  · have he : k - (t + 1) = (k - t) - 1 := by omega
    have hp := move_letter (hFA x) (hFB x) (k - t)
    have hb := b_comm_prod a b hAB x p.1
    have hca := coefficient_comm (a x) k t
    let c : R := (-1 : R) ^ t * (k.descFactorial t : R)
    let P : R := (p.1.map a).prod
    let Q : R := (p.2.map b).prod
    let r : ℕ := k - t
    simp only [wickTerm, List.length_cons, List.map_cons, List.prod_cons]
    rw [he, coefficient_succ k t]
    change a x * c = c * a x at hca
    change a x * F ^ r = F ^ r * a x - (r : R) * (F ^ (r - 1) * b x) at hp
    change b x * P = P * b x at hb
    have hrc : (r : R) * c = c * (r : R) := r.cast_commute c
    change a x * (c * (F ^ r * P * Q)) =
      c * (F ^ r * (a x * P) * Q) +
        (-(r : R) * c) * (F ^ (r - 1) * P * (b x * Q))
    calc
      a x * (c * (F ^ r * P * Q)) = c * ((a x * F ^ r) * P * Q) := by
        rw [← mul_assoc, hca]
        noncomm_ring
      _ = c * ((F ^ r * a x - (r : R) * (F ^ (r - 1) * b x)) * P * Q) := by rw [hp]
      _ = c * (F ^ r * (a x * P) * Q) +
          (-(r : R) * c) * (F ^ (r - 1) * P * (b x * Q)) := by
        noncomm_ring [hb, hrc]
  · have hzero : k.descFactorial t = 0 := Nat.descFactorial_of_lt (by omega)
    dsimp [t] at hzero
    simp [wickTerm, hzero]

/-- Moving an ordered word past `F ^ k` gives the finite positional Wick expansion.

The hypotheses say that the commutator of `F` with `a i` is `b i`, every `b i` commutes with
`F`, and every `a i` commutes with every `b j`. No commutation among the `a` family or among the
`b` family is required, so their original order is preserved.
-/
theorem wick_identity {R ι : Type*} [Ring R] (F : R) (a b : ι → R)
    (hFA : ∀ i, F * a i - a i * F = b i) (hFB : ∀ i, F * b i = b i * F)
    (hAB : ∀ i j, a i * b j = b j * a i) (k : ℕ) (xs : List ι) :
    (xs.map a).prod * F ^ k = wickSum F a b k xs := by
  induction xs with
  | nil => simp [wickSum, choices, wickTerm]
  | cons x xs ih =>
      change (a x * (xs.map a).prod) * F ^ k = _
      rw [mul_assoc, ih]
      simp only [wickSum, choices, List.map_append, List.sum_append, List.map_map,
        Function.comp_def]
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro p _hp
      exact wickTerm_step F a b hFA hFB hAB k x p

end TauCeti.WickExpansion
