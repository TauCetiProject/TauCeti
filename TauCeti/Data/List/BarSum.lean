/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.NatInt
public import TauCeti.Algebra.FreeMonoid.Antidiagonal
public import TauCeti.Data.List.OfFn
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Module

/-!
# The bar boundary of a word

The bar boundary of a word is the alternating sum of the words obtained by multiplying two adjacent
letters. It is treated as an operator on functions `F : List α → M` of a word, with values in an
abelian group. No linear structure on the letters is needed, and identities of chains in bar
complexes follow by taking for `F w` the pure tensor with entries `w`.

This file also has the operators on functions of words with which the boundary is combined: the
functions of the first or the last letter of a word, and the sum over the decompositions of a word
into two words.

## Main definitions

* `List.elimHead K`, `List.elimLast K`: functions of the first or the last letter of a word and the
  remaining letters.
* `List.splitSum K w`: the sum of `K s p` over the decompositions `w = s ++ p`.
* `List.barSum w F`: the alternating sum of `F` over the words obtained from `w` by multiplying two
  adjacent letters.

## Main statements

* `List.barSum_eq_sum`: the bar boundary as a sum over `List.contractNth`.
* `List.barSum_append_cons`: the bar boundary of a concatenation.
* `List.barSum_splitSum`: the bar boundary acts on the two words of a decomposition.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
-/

public section

namespace List

variable {α β M N G : Type*}

/-! ### Functions of the first or the last letter -/

section Elim

variable [Zero M]

/-- The function of a word which applies `K` to its first letter and the word of the remaining
letters, and is zero at the empty word. -/
def elimHead (K : α → List α → M) : List α → M
  | [] => 0
  | d :: w => K d w

/-- The function `elimHead K` vanishes at the empty word. -/
@[simp]
theorem elimHead_nil (K : α → List α → M) : elimHead K [] = 0 := (rfl)

/-- The function `elimHead K` applies `K` to the first letter and the remaining letters. -/
@[simp]
theorem elimHead_cons (K : α → List α → M) (d : α) (w : List α) : elimHead K (d :: w) = K d w :=
  (rfl)

/-- The function of a word which applies `K` to its last letter and the word of the remaining
letters, and is zero at the empty word. -/
def elimLast (K : α → List α → M) (w : List α) : M :=
  w.getLast?.elim 0 fun d ↦ K d w.dropLast

/-- The function `elimLast K` vanishes at the empty word. -/
@[simp]
theorem elimLast_nil (K : α → List α → M) : elimLast K [] = 0 := by simp [elimLast]

/-- The function `elimLast K` applies `K` to the last letter and the remaining letters. -/
@[simp]
theorem elimLast_concat (K : α → List α → M) (w : List α) (d : α) :
    elimLast K (w ++ [d]) = K d w := by
  simp [elimLast]

/-- The function `elimLast K` applies `K` to the only letter of a word with one letter. -/
@[simp]
theorem elimLast_singleton (K : α → List α → M) (a : α) : elimLast K [a] = K a [] :=
  elimLast_concat K [] a

/-- Adding a first letter to a nonempty word does not change its last letter. -/
@[simp]
theorem elimLast_cons_cons (K : α → List α → M) (a b : α) (w : List α) :
    elimLast K (a :: b :: w) = elimLast (fun d w' ↦ K d (a :: w')) (b :: w) := by
  simp [elimLast]

/-- The function `elimHead K` is natural in the alphabet. -/
theorem elimHead_map (f : β → α) (K : α → List α → M) (w : List β) :
    elimHead K (w.map f) = elimHead (fun d t ↦ K (f d) (t.map f)) w := by
  cases w <;> simp

/-- The function `elimLast K` is natural in the alphabet. -/
theorem elimLast_map (f : β → α) (K : α → List α → M) (w : List β) :
    elimLast K (w.map f) = elimLast (fun d t ↦ K (f d) (t.map f)) w := by
  rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp

/-- The function `elimHead K` vanishes if `K` is zero. -/
@[simp]
theorem elimHead_zero (w : List α) : elimHead (fun _ _ ↦ (0 : M)) w = 0 := by
  cases w <;> simp

/-- The function `elimLast K` vanishes if `K` is zero. -/
@[simp]
theorem elimLast_zero (w : List α) : elimLast (fun _ _ ↦ (0 : M)) w = 0 := by
  rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp

/-- A map which preserves zero commutes with `elimHead`. -/
theorem map_elimHead [Zero N] [FunLike G M N] [ZeroHomClass G M N] (f : G) (K : α → List α → M)
    (w : List α) : f (elimHead K w) = elimHead (fun d t ↦ f (K d t)) w := by
  cases w <;> simp

/-- A map which preserves zero commutes with `elimLast`. -/
theorem map_elimLast [Zero N] [FunLike G M N] [ZeroHomClass G M N] (f : G) (K : α → List α → M)
    (w : List α) : f (elimLast K w) = elimLast (fun d t ↦ f (K d t)) w := by
  rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp

end Elim

/-- The function `elimHead K` is additive in `K`. -/
theorem elimHead_add [AddZeroClass M] (K L : α → List α → M) (w : List α) :
    elimHead (fun d t ↦ K d t + L d t) w = elimHead K w + elimHead L w := by
  cases w <;> simp

/-- The function `elimLast K` is additive in `K`. -/
theorem elimLast_add [AddZeroClass M] (K L : α → List α → M) (w : List α) :
    elimLast (fun d t ↦ K d t + L d t) w = elimLast K w + elimLast L w := by
  rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp

/-- The function `elimHead K` commutes with subtraction. -/
theorem elimHead_sub [SubNegZeroMonoid M] (K L : α → List α → M) (w : List α) :
    elimHead (fun d t ↦ K d t - L d t) w = elimHead K w - elimHead L w := by
  cases w <;> simp

/-- The function `elimLast K` commutes with subtraction. -/
theorem elimLast_sub [SubNegZeroMonoid M] (K L : α → List α → M) (w : List α) :
    elimLast (fun d t ↦ K d t - L d t) w = elimLast K w - elimLast L w := by
  rcases eq_nil_or_concat' w with rfl | ⟨w, d, rfl⟩ <;> simp

/-! ### Sums over decompositions -/

section AddCommMonoid

variable [AddCommMonoid M] [AddCommMonoid N] [FunLike G M N] [AddMonoidHomClass G M N]

/-- The sum of `K s p` over the decompositions `w = s ++ p` of a word into two words. This is the sum
over the factorizations of `w` in the free monoid. -/
noncomputable def splitSum (K : List α → List α → M) (w : List α) : M :=
  ∑ x ∈ Finset.mulAntidiagonal (FreeMonoid.ofList w), K x.1.toList x.2.toList

/-- The sum over the decompositions of `w`, indexed by the length of the first word. -/
theorem splitSum_eq_sum (K : List α → List α → M) (w : List α) :
    splitSum K w = ∑ i ∈ Finset.range (w.length + 1), K (w.take i) (w.drop i) :=
  FreeMonoid.sum_mulAntidiagonal _ _

/-- The empty word has one decomposition. -/
@[simp]
theorem splitSum_nil (K : List α → List α → M) : splitSum K [] = K [] [] := by
  simp [splitSum_eq_sum]

/-- The decompositions of `a :: w`: the first word is empty or starts with `a`. -/
theorem splitSum_cons (K : List α → List α → M) (a : α) (w : List α) :
    splitSum K (a :: w) = K [] (a :: w) + splitSum (fun s p ↦ K (a :: s) p) w := by
  simpa [splitSum] using FreeMonoid.sum_mulAntidiagonal_of_mul a (FreeMonoid.ofList w)
    fun x ↦ K x.1.toList x.2.toList

/-- The decompositions of `w ++ a :: w'`: the letter `a` is in the second or in the first word. -/
theorem splitSum_append_cons (K : List α → List α → M) (w : List α) (a : α) (w' : List α) :
    splitSum K (w ++ a :: w') = splitSum (fun s p ↦ K s (p ++ a :: w')) w +
      splitSum (fun s p ↦ K (w ++ a :: s) p) w' := by
  induction w generalizing K with
  | nil => simp [splitSum_cons]
  | cons b w ih => simp only [cons_append, splitSum_cons, ih, add_assoc]

/-- The decompositions of `w ++ [a]`: the second word is empty or ends with `a`. -/
theorem splitSum_concat (K : List α → List α → M) (w : List α) (a : α) :
    splitSum K (w ++ [a]) = splitSum (fun s p ↦ K s (p ++ [a])) w + K (w ++ [a]) [] := by
  simpa using splitSum_append_cons K w a []

/-- A function of the last letter of the first word of a decomposition gives the same sum as the
function of the first letter of the second word. -/
theorem splitSum_elimLast_eq_elimHead (A : List α → α → List α → M) (w : List α) :
    splitSum (fun s p ↦ elimLast (fun d s' ↦ A s' d p) s) w =
      splitSum (fun s p ↦ elimHead (fun d p' ↦ A s d p') p) w := by
  induction w generalizing A with
  | nil => simp
  | cons a w ih =>
    have h₁ : splitSum (fun s p ↦ elimLast (fun d s' ↦ A s' d p) (a :: s)) w =
        A [] a w + splitSum (fun s p ↦ elimLast (fun d s' ↦ A (a :: s') d p) s) w := by
      cases w with
      | nil => simp
      | cons b w => simp [splitSum_cons]
    rw [splitSum_cons, h₁, ih (fun s ↦ A (a :: s)), splitSum_cons]
    simp

/-- The sum over decompositions is additive in the function. -/
theorem splitSum_add (K L : List α → List α → M) (w : List α) :
    splitSum (fun s p ↦ K s p + L s p) w = splitSum K w + splitSum L w :=
  Finset.sum_add_distrib

/-- The sum over decompositions of the zero function vanishes. -/
@[simp]
theorem splitSum_zero (w : List α) : splitSum (fun _ _ ↦ (0 : M)) w = 0 :=
  Finset.sum_const_zero

/-- The sum over the decompositions of `w` depends only on the values at these decompositions. -/
theorem splitSum_congr {K L : List α → List α → M} {w : List α}
    (h : ∀ s p, s ++ p = w → K s p = L s p) : splitSum K w = splitSum L w :=
  Finset.sum_congr rfl fun _ hx ↦ h _ _ <| by
    rw [← FreeMonoid.toList_mul, Finset.mem_mulAntidiagonal.1 hx, FreeMonoid.toList_ofList]

/-- The sum over decompositions is natural in the alphabet. -/
theorem splitSum_map (f : β → α) (K : List α → List α → M) (w : List β) :
    splitSum K (w.map f) = splitSum (fun s p ↦ K (s.map f) (p.map f)) w := by
  simp [splitSum_eq_sum]

/-- An additive map commutes with the sum over decompositions. -/
theorem map_splitSum (f : G) (K : List α → List α → M) (w : List α) :
    f (splitSum K w) = splitSum (fun s p ↦ f (K s p)) w :=
  map_sum f _ _

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup M]

/-- The sum over decompositions commutes with subtraction of functions. -/
theorem splitSum_sub (K L : List α → List α → M) (w : List α) :
    splitSum (fun s p ↦ K s p - L s p) w = splitSum K w - splitSum L w :=
  Finset.sum_sub_distrib _ _

/-- The sum over decompositions commutes with integer multiples of functions. -/
theorem splitSum_zsmul (n : ℤ) (K : List α → List α → M) (w : List α) :
    splitSum (fun s p ↦ n • K s p) w = n • splitSum K w :=
  Finset.smul_sum.symm

end AddCommGroup

/-! ### The bar boundary -/

section Bar

variable [Mul α] [AddCommGroup M] [AddCommGroup N] [FunLike G M N] [AddMonoidHomClass G M N]

/-- The bar boundary: the alternating sum of `F` over the words obtained from `w` by multiplying two
adjacent letters, starting with the product of the first two letters. -/
def barSum : List α → (List α → M) → M
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: w, F => F (a * b :: w) - barSum (b :: w) (fun w ↦ F (a :: w))

/-- The bar boundary of the empty word vanishes. -/
@[simp]
theorem barSum_nil (F : List α → M) : barSum [] F = 0 := by simp [barSum]

/-- The bar boundary of a word with one letter vanishes. -/
@[simp]
theorem barSum_singleton (a : α) (F : List α → M) : barSum [a] F = 0 := by simp [barSum]

/-- The recursion for the bar boundary. -/
theorem barSum_cons_cons (a b : α) (w : List α) (F : List α → M) :
    barSum (a :: b :: w) F = F (a * b :: w) - barSum (b :: w) (fun w ↦ F (a :: w)) := by
  simp [barSum]

/-- The bar boundary as an alternating sum over the positions of the multiplied letters. -/
theorem barSum_eq_sum (w : List α) (F : List α → M) : barSum w F =
    ∑ i ∈ Finset.range (w.length - 1), (-1 : ℤ) ^ i • F (w.contractNth i (· * ·)) := by
  induction w generalizing F with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [barSum_cons_cons, ih, length_cons, length_cons, Nat.add_sub_cancel, Nat.add_sub_cancel,
        length_cons, Finset.sum_range_succ', add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp [pow_succ]

/-- The bar boundary is additive in the function. -/
theorem barSum_add (w : List α) (F G : List α → M) :
    barSum w (fun t ↦ F t + G t) = barSum w F + barSum w G := by
  induction w generalizing F G with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w => simp only [barSum_cons_cons, ih]; module

/-- The bar boundary of a word, as an additive map of the function. -/
def barSumHom (w : List α) : (List α → M) →+ M := AddMonoidHom.mk' (barSum w) (barSum_add w)

/-- The additive map `barSumHom` is the bar boundary. -/
@[simp]
theorem barSumHom_apply (w : List α) (F : List α → M) : barSumHom w F = barSum w F := (rfl)

/-- The bar boundary commutes with subtraction of functions. -/
theorem barSum_sub (w : List α) (F G : List α → M) :
    barSum w (fun t ↦ F t - G t) = barSum w F - barSum w G :=
  map_sub (barSumHom w) F G

/-- The bar boundary for the zero function vanishes. -/
@[simp]
theorem barSum_zero (w : List α) : barSum w (fun _ ↦ (0 : M)) = 0 :=
  map_zero (barSumHom w)

/-- The bar boundary commutes with integer multiples of functions. -/
theorem barSum_zsmul (w : List α) (n : ℤ) (F : List α → M) :
    barSum w (fun t ↦ n • F t) = n • barSum w F :=
  map_zsmul (barSumHom w) n F

/-- The bar boundary of `w` depends only on the values at words with one letter less than `w`. -/
theorem barSum_congr {w : List α} {F G : List α → M}
    (h : ∀ t, t.length + 1 = w.length → F t = G t) : barSum w F = barSum w G := by
  induction w generalizing F G with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [barSum_cons_cons, barSum_cons_cons, h _ (by simp),
        ih fun t ht ↦ h _ (by simpa using ht)]

/-- An additive map commutes with the bar boundary. -/
theorem map_barSum (f : G) (w : List α) (F : List α → M) :
    f (barSum w F) = barSum w (fun t ↦ f (F t)) := by
  induction w generalizing F with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w => rw [barSum_cons_cons, barSum_cons_cons, map_sub, ih]

/-- The bar boundary is natural for multiplicative maps of the letters. -/
theorem barSum_map [Mul β] (f : β → α) (hf : ∀ x y, f (x * y) = f x * f y) (w : List β)
    (F : List α → M) : barSum (w.map f) F = barSum w (fun t ↦ F (t.map f)) := by
  induction w generalizing F with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w => simp only [map_cons, barSum_cons_cons, hf] at ih ⊢; rw [ih]

/-- The bar boundary of a word, separating the product with its first letter. -/
theorem barSum_cons (a : α) (w : List α) (F : List α → M) :
    barSum (a :: w) F = elimHead (fun b t ↦ F (a * b :: t)) w - barSum w (fun t ↦ F (a :: t)) := by
  cases w <;> simp [barSum_cons_cons]

/-- The bar boundary of a concatenation `p ++ c :: s`, separating the product of `c` and the letter
before it. -/
theorem barSum_append_cons (p s : List α) (c : α) (F : List α → M) :
    barSum (p ++ c :: s) F = barSum p (fun t ↦ F (t ++ c :: s)) +
      (-1 : ℤ) ^ (p.length + 1) • elimLast (fun d t ↦ F (t ++ d * c :: s)) p +
        (-1 : ℤ) ^ p.length • barSum (c :: s) (fun t ↦ F (p ++ t)) := by
  induction p generalizing F with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil =>
      simp only [cons_append, nil_append, barSum_cons_cons, barSum_singleton, elimLast_singleton,
        length_cons, length_nil]
      module
    | cons b p =>
      have h := ih fun t ↦ F (a :: t)
      simp only [cons_append, barSum_cons_cons] at h ⊢
      simp only [h, elimLast_cons_cons, length_cons, cons_append]
      module

/-- The bar boundary of a word, for a sum over decompositions: the boundary acts on the first word
`s`, and with the sign `(-1) ^ |s|` on the second word `p`. No term has the product of the last
letter of `s` and the first letter of `p`. -/
theorem barSum_splitSum (K : List α → List α → M) (w : List α) :
    barSum w (splitSum K) = splitSum (fun s p ↦
      barSum s (fun t ↦ K t p) + (-1 : ℤ) ^ s.length • barSum p (K s)) w := by
  induction w generalizing K with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp [splitSum_cons]
    | cons b w =>
      have h := ih fun s p ↦ K (a :: s) p
      have key : splitSum (fun s p ↦ barSum (a :: b :: s) (fun t ↦ K t p) +
            (-1 : ℤ) ^ (a :: b :: s).length • barSum p (K (a :: b :: s))) w =
          splitSum (fun s p ↦ K (a * b :: s) p) w -
            splitSum (fun s p ↦ barSum (b :: s) (fun t ↦ K (a :: t) p) +
              (-1 : ℤ) ^ (b :: s).length • barSum p (K (a :: b :: s))) w := by
        rw [← splitSum_sub]
        refine splitSum_congr fun s p _ ↦ ?_
        rw [barSum_cons_cons, length_cons, length_cons]
        module
      simp only [splitSum_cons _ b] at h
      rw [barSum_cons_cons, splitSum_cons _ (a * b), splitSum_cons _ a, splitSum_cons _ b, key]
      simp only [splitSum_cons _ a, barSum_add]
      rw [h]
      simp only [barSum_cons_cons a, barSum_nil, barSum_singleton, length_nil, length_cons]
      module

end Bar

end List
