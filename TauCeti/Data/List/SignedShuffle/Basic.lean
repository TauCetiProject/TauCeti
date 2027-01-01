/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.List.Perm.Basic
public import TauCeti.Data.List.OfFn
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Signed sums over the shuffles of two words

The chain-level products of Hochschild and cyclic homology are sums over shuffles of two words, with
the signs of the shuffles. This file contains the combinatorics of these sums. They are treated as
operators on functions `F : List α → M` of a word, with values in an abelian group: for words `u`
and `v`, the signed shuffle sum is `∑_w ± F w`, over the shuffles `w` of `u` and `v`. No linear
structure on the letters is needed, and identities of chains follow by taking for `F w` the pure
tensor with entries `w`.

The sign of a shuffle is that of the permutation which takes `u ++ v` to it. The signed
shuffle sum is therefore determined by the recursion
```text
(a :: u) sh (b :: v) = a (u sh (b :: v)) + (-1) ^ (|u| + 1) b ((a :: u) sh v).
```

The bar boundary of a word is the alternating sum of the words obtained by multiplying two adjacent
letters. It is a signed derivation for the shuffle product, up to the terms in which a letter of
`u` meets a letter of `v`. Each such pair contributes its commutator, so that these terms vanish if
the letters of `u` commute with the letters of `v`.

## Main definitions

* `List.shuffleSum u v F`: the signed sum of `F` over the shuffles of `u` and `v`.
* `List.barSum w F`: the alternating sum of `F` over the words obtained from `w` by multiplying two
  adjacent letters.
* `List.commutatorSum u v F`: the contribution to the bar boundary of the shuffles of `u` and `v` of
  the products of a letter of `u` and a letter of `v`.
* `List.splitSum K w`: the sum of `K s p` over the decompositions `w = s ++ p`.

## Main statements

* `List.shuffleSum_concat_concat`: the recursion for the last letters.
* `List.shuffleSum_barSum`: the bar boundary of a shuffle product.
* `List.commutatorSum_eq_zero`: the correction term vanishes for commuting letters.
* `List.shuffleSum_splitSum`: the shuffle product is compatible with deconcatenation.

The unsigned shuffles are `List.shuffles`.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.2 and 4.2.
* S. Eilenberg, S. Mac Lane, *On the groups H(Π, n), I*, Ann. of Math. 58 (1953), §5.
-/

public section

namespace List

variable {α β M N G : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike G M N]
  [AddMonoidHomClass G M N]

/-- Induction on two words along the recursion for shuffles. The induction principle generated for
`List.shuffles` is not available here, since the body of that definition is not exposed. -/
private theorem shuffle_induction {P : List α → List α → Prop} (nil_left : ∀ v, P [] v)
    (nil_right : ∀ a u, P (a :: u) [])
    (cons_cons : ∀ a u b v, P u (b :: v) → P (a :: u) v → P (a :: u) (b :: v)) :
    ∀ u v, P u v
  | [], v => nil_left v
  | a :: u, [] => nil_right a u
  | a :: u, b :: v => cons_cons a u b v
      (shuffle_induction nil_left nil_right cons_cons u (b :: v))
      (shuffle_induction nil_left nil_right cons_cons (a :: u) v)

/-! ### The signed shuffle sum -/

/-- The sum of `F` over the shuffles of the words `u` and `v`, each with its sign, defined by the
recursion `(a :: u) sh (b :: v) = a (u sh (b :: v)) + (-1) ^ (|u| + 1) b ((a :: u) sh v)`. -/
def shuffleSum : List α → List α → (List α → M) → M
  | [], v, F => F v
  | a :: u, [], F => F (a :: u)
  | a :: u, b :: v, F => shuffleSum u (b :: v) (fun w ↦ F (a :: w)) +
      (-1 : ℤ) ^ (u.length + 1) • shuffleSum (a :: u) v (fun w ↦ F (b :: w))

/-- The only shuffle of the empty word and `v` is `v`. -/
@[simp]
theorem shuffleSum_nil_left (v : List α) (F : List α → M) : shuffleSum [] v F = F v := by
  simp [shuffleSum]

/-- The only shuffle of `u` and the empty word is `u`. -/
@[simp]
theorem shuffleSum_nil_right (u : List α) (F : List α → M) : shuffleSum u [] F = F u := by
  cases u <;> simp [shuffleSum]

/-- The recursion for the first letter of a shuffle. -/
theorem shuffleSum_cons_cons (a b : α) (u v : List α) (F : List α → M) :
    shuffleSum (a :: u) (b :: v) F = shuffleSum u (b :: v) (fun w ↦ F (a :: w)) +
      (-1 : ℤ) ^ (u.length + 1) • shuffleSum (a :: u) v (fun w ↦ F (b :: w)) := by
  simp [shuffleSum]

/-- The signed shuffle sum is additive in the function. -/
theorem shuffleSum_add (u v : List α) (F G : List α → M) :
    shuffleSum u v (fun w ↦ F w + G w) = shuffleSum u v F + shuffleSum u v G := by
  induction u, v using shuffle_induction generalizing F G with
  | nil_left v => simp
  | nil_right a u => simp
  | cons_cons a u b v ih₁ ih₂ => simp only [shuffleSum_cons_cons, ih₁, ih₂]; module

/-- The signed shuffle sum, as an additive map of the function. -/
def shuffleSumHom (u v : List α) : (List α → M) →+ M :=
  AddMonoidHom.mk' (shuffleSum u v) (shuffleSum_add u v)

/-- The additive map `shuffleSumHom` is the signed shuffle sum. -/
@[simp]
theorem shuffleSumHom_apply (u v : List α) (F : List α → M) :
    shuffleSumHom u v F = shuffleSum u v F :=
  (rfl)

/-- The signed shuffle sum commutes with subtraction of functions. -/
theorem shuffleSum_sub (u v : List α) (F G : List α → M) :
    shuffleSum u v (fun w ↦ F w - G w) = shuffleSum u v F - shuffleSum u v G :=
  map_sub (shuffleSumHom u v) F G

/-- The signed shuffle sum commutes with integer multiples of functions. -/
theorem shuffleSum_zsmul (u v : List α) (n : ℤ) (F : List α → M) :
    shuffleSum u v (fun w ↦ n • F w) = n • shuffleSum u v F :=
  map_zsmul (shuffleSumHom u v) n F

/-- The signed shuffle sum of the zero function vanishes. -/
@[simp]
theorem shuffleSum_zero (u v : List α) : shuffleSum u v (fun _ ↦ (0 : M)) = 0 :=
  map_zero (shuffleSumHom u v)

/-- The signed shuffle sum depends only on the values at the permutations of `u ++ v`. -/
theorem shuffleSum_congr {u v : List α} {F G : List α → M} (h : ∀ w, w ~ u ++ v → F w = G w) :
    shuffleSum u v F = shuffleSum u v G := by
  induction u, v using shuffle_induction generalizing F G with
  | nil_left v => simpa using h v (by simp)
  | nil_right a u => simpa using h (a :: u) (by simp)
  | cons_cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons, shuffleSum_cons_cons, ih₁ fun w hw ↦ h _ (hw.cons a),
      ih₂ fun w hw ↦ h _ ((hw.cons b).trans perm_middle.symm)]

/-- An additive map commutes with the signed shuffle sum. -/
theorem map_shuffleSum (f : G) (u v : List α) (F : List α → M) :
    f (shuffleSum u v F) = shuffleSum u v (fun w ↦ f (F w)) := by
  induction u, v using shuffle_induction generalizing F with
  | nil_left v => simp
  | nil_right a u => simp
  | cons_cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons, shuffleSum_cons_cons, map_add, map_zsmul, ih₁, ih₂]

/-- The signed shuffle sum is natural in the alphabet. -/
theorem shuffleSum_map (f : β → α) (u v : List β) (F : List α → M) :
    shuffleSum (u.map f) (v.map f) F = shuffleSum u v (fun w ↦ F (w.map f)) := by
  induction u, v using shuffle_induction generalizing F with
  | nil_left v => simp
  | nil_right a u => simp
  | cons_cons a u b v ih₁ ih₂ =>
    simp only [map_cons] at ih₁ ih₂ ⊢
    simp only [shuffleSum_cons_cons, ih₁, ih₂, length_map, map_cons]

/-- Two signed shuffle sums can be interchanged. -/
theorem shuffleSum_comm (u v : List α) (u' v' : List β) (K : List α → List β → M) :
    shuffleSum u v (fun w ↦ shuffleSum u' v' (K w)) =
      shuffleSum u' v' (fun w' ↦ shuffleSum u v (fun w ↦ K w w')) := by
  have h : shuffleSum u v K = fun w' ↦ shuffleSum u v (fun w ↦ K w w') :=
    funext fun w' ↦ map_shuffleSum (Pi.evalAddMonoidHom _ w') u v K
  rw [← h]
  exact (map_shuffleSum (shuffleSumHom u' v') u v K).symm

/-- The signed shuffle sum for a one-letter word `[b]`, in terms of its last letter. -/
private theorem shuffleSum_concat_singleton (a b : α) (u : List α) (F : List α → M) :
    shuffleSum (u ++ [a]) [b] F =
      -shuffleSum u [b] (fun w ↦ F (w ++ [a])) + F (u ++ [a] ++ [b]) := by
  induction u generalizing F with
  | nil => simp [shuffleSum_cons_cons]; abel
  | cons c u ih =>
    simp only [cons_append, shuffleSum_cons_cons, ih, shuffleSum_nil_right, length_append,
      length_cons, length_nil]
    module

/-- The recursion for the last letter of a shuffle. -/
theorem shuffleSum_concat_concat (a b : α) (u v : List α) (F : List α → M) :
    shuffleSum (u ++ [a]) (v ++ [b]) F =
      (-1 : ℤ) ^ (v.length + 1) • shuffleSum u (v ++ [b]) (fun w ↦ F (w ++ [a])) +
        shuffleSum (u ++ [a]) v (fun w ↦ F (w ++ [b])) := by
  induction u, v using shuffle_induction generalizing F with
  | nil_left v =>
    induction v generalizing F with
    | nil => simp [shuffleSum_cons_cons]; abel
    | cons c v ih =>
      simp only [nil_append, cons_append, shuffleSum_nil_left] at ih ⊢
      simp only [shuffleSum_cons_cons, ih, shuffleSum_nil_left, length_nil, length_cons,
        cons_append]
      module
  | nil_right c u => simpa using shuffleSum_concat_singleton a b (c :: u) F
  | cons_cons c u d v ih₁ ih₂ =>
    simp only [cons_append] at ih₁ ih₂ ⊢
    simp only [shuffleSum_cons_cons, ih₁, ih₂, length_append, length_cons, length_nil,
      cons_append]
    module

/-! ### Functions of the first or the last letter -/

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

/-- Adding a first letter to a nonempty word does not change its last letter. -/
@[simp]
theorem elimLast_cons_cons (K : α → List α → M) (a b : α) (w : List α) :
    elimLast K (a :: b :: w) = elimLast (fun d w' ↦ K d (a :: w')) (b :: w) := by
  simp [elimLast]

/-- The first letter of a shuffle is the first letter of one of the two words. -/
theorem shuffleSum_elimHead (u v : List α) (K : α → List α → M) :
    shuffleSum u v (elimHead K) = elimHead (fun x u' ↦ shuffleSum u' v (K x)) u +
      (-1 : ℤ) ^ u.length • elimHead (fun y v' ↦ shuffleSum u v' (K y)) v := by
  cases u <;> cases v <;> simp [shuffleSum_cons_cons]

/-- The last letter of a shuffle is the last letter of one of the two words. -/
theorem shuffleSum_elimLast (u v : List α) (K : α → List α → M) :
    shuffleSum u v (elimLast K) =
      (-1 : ℤ) ^ v.length • elimLast (fun x u' ↦ shuffleSum u' v (K x)) u +
        elimLast (fun y v' ↦ shuffleSum u v' (K y)) v := by
  rcases eq_nil_or_concat' u with rfl | ⟨u, a, rfl⟩ <;>
    rcases eq_nil_or_concat' v with rfl | ⟨v, b, rfl⟩ <;>
    simp [shuffleSum_concat_concat]

/-! ### The bar boundary -/

section Bar

variable [Mul α]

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

/-- The product with the first letter, as a function of the word. This is the irreducible form of
the function in `barSum_cons`, in which simplification does not enter the function `F`. -/
private def mulHead (a : α) (F : List α → M) : List α → M := elimHead fun b w ↦ F (a * b :: w)

private theorem mulHead_nil (a : α) (F : List α → M) : mulHead a F [] = 0 := rfl

private theorem mulHead_cons (a b : α) (F : List α → M) (w : List α) :
    mulHead a F (b :: w) = F (a * b :: w) := rfl

private theorem barSum_cons_eq_mulHead (a : α) (w : List α) (F : List α → M) :
    barSum (a :: w) F = mulHead a F w - barSum w (fun t ↦ F (a :: t)) := by
  cases w <;> simp [barSum_cons_cons, mulHead]

/-- The bar boundary of a word, separating the product with its first letter. -/
theorem barSum_cons (a : α) (w : List α) (F : List α → M) :
    barSum (a :: w) F = elimHead (fun b t ↦ F (a * b :: t)) w - barSum w (fun t ↦ F (a :: t)) :=
  barSum_cons_eq_mulHead a w F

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
      have h : elimLast (fun d t ↦ F (t ++ d * c :: s)) [a] = F (a * c :: s) :=
        elimLast_concat _ [] a
      simp only [cons_append, nil_append, barSum_cons_cons, barSum_singleton, h, length_cons,
        length_nil]
      module
    | cons b p =>
      have h := ih fun t ↦ F (a :: t)
      simp only [cons_append, barSum_cons_cons] at h ⊢
      simp only [h, elimLast_cons_cons, length_cons, cons_append]
      module

/-- The contribution to the bar boundary of the shuffles of `u` and `v` of the products of a letter
of `u` and a letter of `v`. Each pair of such letters contributes the difference of its two
products. -/
def commutatorSum : List α → List α → (List α → M) → M
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | a :: u, b :: v, F => (-1 : ℤ) ^ u.length •
      (shuffleSum u v (fun w ↦ F (a * b :: w)) - shuffleSum u v (fun w ↦ F (b * a :: w))) -
      commutatorSum u (b :: v) (fun w ↦ F (a :: w)) -
        (-1 : ℤ) ^ (u.length + 1) • commutatorSum (a :: u) v (fun w ↦ F (b :: w))

/-- There are no mixed products if the first word is empty. -/
@[simp]
theorem commutatorSum_nil_left (v : List α) (F : List α → M) : commutatorSum [] v F = 0 := by
  simp [commutatorSum]

/-- There are no mixed products if the second word is empty. -/
@[simp]
theorem commutatorSum_nil_right (u : List α) (F : List α → M) : commutatorSum u [] F = 0 := by
  cases u <;> simp [commutatorSum]

/-- The recursion for the contribution of the mixed products. -/
theorem commutatorSum_cons_cons (a b : α) (u v : List α) (F : List α → M) :
    commutatorSum (a :: u) (b :: v) F = (-1 : ℤ) ^ u.length •
      (shuffleSum u v (fun w ↦ F (a * b :: w)) - shuffleSum u v (fun w ↦ F (b * a :: w))) -
      commutatorSum u (b :: v) (fun w ↦ F (a :: w)) -
        (-1 : ℤ) ^ (u.length + 1) • commutatorSum (a :: u) v (fun w ↦ F (b :: w)) := by
  simp [commutatorSum]

/-- If the letters of `u` commute with the letters of `v`, the mixed products cancel. -/
theorem commutatorSum_eq_zero {u v : List α} (h : ∀ a ∈ u, ∀ b ∈ v, Commute a b)
    (F : List α → M) : commutatorSum u v F = 0 := by
  induction u, v using shuffle_induction generalizing F with
  | nil_left v => simp
  | nil_right a u => simp
  | cons_cons a u b v ih₁ ih₂ =>
    rw [commutatorSum_cons_cons, ih₁ fun x hx ↦ h x (by simp [hx]),
      ih₂ fun x hx y hy ↦ h x hx y (by simp [hy]), (h a (by simp) b (by simp)).eq]
    simp

private theorem shuffleSum_mulHead_left (a b : α) (u v : List α) (F : List α → M) :
    shuffleSum u (b :: v) (mulHead a F) =
      (-1 : ℤ) ^ u.length • shuffleSum u v (fun w ↦ F (a * b :: w)) +
        mulHead a (fun u' ↦ shuffleSum u' (b :: v) F) u -
          (-1 : ℤ) ^ u.length • mulHead a (fun u' ↦ shuffleSum u' v (fun w ↦ F (b :: w))) u := by
  cases u with
  | nil => simp [mulHead_nil, mulHead_cons]
  | cons c u => simp only [shuffleSum_cons_cons, mulHead_cons, length_cons]; module

private theorem shuffleSum_mulHead_right (a b : α) (u v : List α) (F : List α → M) :
    shuffleSum (a :: u) v (mulHead b F) = shuffleSum u v (fun w ↦ F (b * a :: w)) +
      mulHead b (fun v' ↦ shuffleSum (a :: u) v' F) v -
        mulHead b (fun v' ↦ shuffleSum u v' (fun w ↦ F (a :: w))) v := by
  cases v with
  | nil => simp [mulHead_nil, mulHead_cons]
  | cons c v => simp only [shuffleSum_cons_cons, mulHead_cons]; module

/-- **The bar boundary of a shuffle product.** It is a signed derivation, up to the contribution
`commutatorSum` of the products of a letter of `u` and a letter of `v`. -/
theorem shuffleSum_barSum (u v : List α) (F : List α → M) :
    shuffleSum u v (fun w ↦ barSum w F) = barSum u (fun u' ↦ shuffleSum u' v F) +
      (-1 : ℤ) ^ u.length • barSum v (fun v' ↦ shuffleSum u v' F) + commutatorSum u v F := by
  have hsign (w : List α) (G : List α → M) :
      barSum w (fun t ↦ (-1 : ℤ) ^ (t.length + 1) • G t) = (-1 : ℤ) ^ w.length • barSum w G := by
    rw [← barSum_zsmul]; exact barSum_congr fun t ht ↦ by rw [ht]
  induction u, v using shuffle_induction generalizing F with
  | nil_left v => simp
  | nil_right a u => simp
  | cons_cons a u b v ih₁ ih₂ =>
    have hs (u v : List α) (c : α) : shuffleSum u v (fun w ↦ barSum (c :: w) F) =
        shuffleSum u v (mulHead c F) -
          shuffleSum u v (fun w ↦ barSum w (fun w ↦ F (c :: w))) := by
      simp only [barSum_cons_eq_mulHead]; exact shuffleSum_sub _ _ _ _
    rw [shuffleSum_cons_cons, hs, hs, ih₁, ih₂, shuffleSum_mulHead_left, shuffleSum_mulHead_right,
      commutatorSum_cons_cons]
    simp only [shuffleSum_cons_cons, length_cons, barSum_cons_eq_mulHead, barSum_add,
      barSum_zsmul, hsign]
    module

end Bar

/-! ### Deconcatenation -/

/-- The sum of `K s p` over the decompositions `w = s ++ p` of a word into two words. -/
def splitSum (K : List α → List α → M) (w : List α) : M :=
  ∑ i ∈ Finset.range (w.length + 1), K (w.take i) (w.drop i)

/-- The sum over the decompositions of `w`, indexed by the length of the first word. -/
theorem splitSum_eq_sum (K : List α → List α → M) (w : List α) :
    splitSum K w = ∑ i ∈ Finset.range (w.length + 1), K (w.take i) (w.drop i) := (rfl)

/-- The empty word has one decomposition. -/
@[simp]
theorem splitSum_nil (K : List α → List α → M) : splitSum K [] = K [] [] := by
  simp [splitSum]

/-- The decompositions of `a :: w`: the first word is empty or starts with `a`. -/
theorem splitSum_cons (K : List α → List α → M) (a : α) (w : List α) :
    splitSum K (a :: w) = K [] (a :: w) + splitSum (fun s p ↦ K (a :: s) p) w := by
  rw [splitSum, splitSum, length_cons, Finset.sum_range_succ', add_comm]
  simp

/-- The decompositions of `w ++ [a]`: the second word is empty or ends with `a`. -/
theorem splitSum_concat (K : List α → List α → M) (w : List α) (a : α) :
    splitSum K (w ++ [a]) = splitSum (fun s p ↦ K s (p ++ [a])) w + K (w ++ [a]) [] := by
  induction w generalizing K with
  | nil => simp [splitSum_cons]
  | cons b w ih => simp only [cons_append, splitSum_cons, ih, add_assoc]

/-- The sum over decompositions is additive in the function. -/
theorem splitSum_add (K L : List α → List α → M) (w : List α) :
    splitSum (fun s p ↦ K s p + L s p) w = splitSum K w + splitSum L w :=
  Finset.sum_add_distrib

/-- The sum over decompositions commutes with subtraction of functions. -/
theorem splitSum_sub (K L : List α → List α → M) (w : List α) :
    splitSum (fun s p ↦ K s p - L s p) w = splitSum K w - splitSum L w :=
  Finset.sum_sub_distrib _ _

/-- The sum over decompositions commutes with integer multiples of functions. -/
theorem splitSum_zsmul (n : ℤ) (K : List α → List α → M) (w : List α) :
    splitSum (fun s p ↦ n • K s p) w = n • splitSum K w :=
  Finset.smul_sum.symm

/-- The sum over decompositions of the zero function vanishes. -/
@[simp]
theorem splitSum_zero (w : List α) : splitSum (fun _ _ ↦ (0 : M)) w = 0 :=
  Finset.sum_const_zero

/-- The sum over the decompositions of `w` depends only on the values at these decompositions. -/
theorem splitSum_congr {K L : List α → List α → M} {w : List α}
    (h : ∀ s p, s ++ p = w → K s p = L s p) : splitSum K w = splitSum L w :=
  Finset.sum_congr rfl fun _ _ ↦ h _ _ (take_append_drop _ _)

/-- The sum over decompositions is natural in the alphabet. -/
theorem splitSum_map (f : β → α) (K : List α → List α → M) (w : List β) :
    splitSum K (w.map f) = splitSum (fun s p ↦ K (s.map f) (p.map f)) w := by
  simp [splitSum]

/-- An additive map commutes with the sum over decompositions. -/
theorem map_splitSum (f : G) (K : List α → List α → M) (w : List α) :
    f (splitSum K w) = splitSum (fun s p ↦ f (K s p)) w :=
  map_sum f _ _

/-- **The shuffle product is compatible with deconcatenation.** The decompositions of the shuffles
of `u` and `v` into two words are the pairs of a shuffle of `u₁` and `v₁` and a shuffle of `u₂` and
`v₂`, for `u = u₁ ++ u₂` and `v = v₁ ++ v₂`, with the sign for interchanging `u₂` and `v₁`. -/
theorem shuffleSum_splitSum (K : List α → List α → M) (u v : List α) :
    shuffleSum u v (splitSum K) = splitSum (fun u₁ u₂ ↦ splitSum (fun v₁ v₂ ↦
      (-1 : ℤ) ^ (u₂.length * v₁.length) •
        shuffleSum u₁ v₁ fun w₁ ↦ shuffleSum u₂ v₂ (K w₁)) v) u := by
  induction u, v using shuffle_induction generalizing K with
  | nil_left v => simp
  | nil_right a u => simp
  | cons_cons a u b v ih₁ ih₂ =>
    have hu (K : List α → List α → M) : (-1 : ℤ) ^ (u.length + 1) • splitSum K u =
        splitSum (fun s p ↦ (-1 : ℤ) ^ (s.length + p.length + 1) • K s p) u := by
      rw [← splitSum_zsmul]
      exact splitSum_congr fun s p h ↦ by rw [← h, length_append]
    have e₁ (n : ℕ) : (-1 : ℤ) ^ (u.length + 1) * (-1) ^ ((u.length + 1) * n) =
        (-1) ^ ((u.length + 1) * (n + 1)) := by ring
    have e₂ (l m n : ℕ) : (-1 : ℤ) ^ (l + m + 1) * (-1) ^ (m * n) =
        (-1) ^ (m * (n + 1)) * (-1) ^ (l + 1) := by ring
    have h₁ := ih₁ fun s p ↦ K (a :: s) p
    have h₂ := ih₂ fun s p ↦ K (b :: s) p
    rw [shuffleSum_cons_cons]
    simp only [splitSum_cons _ a, splitSum_cons _ b, shuffleSum_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
    simp only [smul_add, hu, shuffleSum_cons_cons, splitSum_add,
      shuffleSum_nil_left, shuffleSum_nil_right, length_nil, length_cons]
    simp only [← splitSum_zsmul, smul_smul, e₁, e₂, mul_zero, pow_zero, one_smul, one_mul]
    abel

/-- The bar boundary acts on the two words of a decomposition; the product of the last letter of the
first word and the first letter of the second word does not occur, since it cancels. -/
theorem barSum_splitSum [Mul α] (K : List α → List α → M) (w : List α) :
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

end List
