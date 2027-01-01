/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.CyclicSum
public import TauCeti.Data.List.SignedShuffle.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Signed sums over the cyclic shuffles of two words

A *cyclic shuffle* of two nonempty words `a :: u` and `b :: v` is a shuffle of a rotation of
`a :: u` and a rotation of `b :: v` in which the letter `a` comes before the letter `b`. The signed
sums over the cyclic shuffles correct the failure of Connes' operator `B` to be a derivation for the
shuffle product of Hochschild chains. This file contains the combinatorics of these sums, for
functions `F : List α → M` of a word with values in an abelian group, as in
`TauCeti.Data.List.SignedShuffle.Basic`.

On words, the Hochschild boundary is `List.hochschildSum`, and Connes' operator is the signed sum
`List.cyclicSum` over rotations.

The two main theorems compute the sum over the cyclic shuffles of a function which comes from a
boundary. Together they express the boundary of the cyclic shuffle product: the products of adjacent
letters give the cyclic shuffle products with the boundaries of the factors, and the rotations of
`(a * b) :: w` for the shuffles `w` of `u` and `v`, that is, Connes' operator on the shuffle
product; the faces which remove the initial unit give the shuffle products with Connes' operator on
one of the factors.

## Main definitions

* `List.cyclicShuffleSum a u b v F`: the signed sum of `F` over the cyclic shuffles of `a :: u` and
  `b :: v`.

## Main statements

* `List.shuffleSum_hochschildSum`: the Hochschild boundary is a signed derivation for the shuffle
  product of words with commuting letters.
* `List.cyclicShuffleSum_eq_splitSum`: an explicit formula for the sum over cyclic shuffles.
* `List.cyclicShuffleSum_add_elimLast`: comparing the sum over cyclic shuffles with the sum after
  moving the last letter to the front leaves the cyclic shuffles starting with `a` and the rotations
  of those ending with `b`.
* `List.cyclicShuffleSum_barSum`: the bar boundary of a cyclic shuffle product.

## Implementation notes

The condition that `a` comes before `b` is expressed by marking these two letters by the generators
of a free monoid of rank two, and the other letters by `1`. The condition is that the product of the
marks is the product of the two generators in the given order. Since the marks multiply with the
letters, the bar boundary of marked words is that of the unmarked words, except that the
two products of `a` and `b` have different marks.

## References

* J.-L. Loday, *Cyclic Homology*, §4.3.
* E. Getzler, J. D. S. Jones, *A∞-algebras and the cyclic bar complex*, Illinois J. Math. 34 (1990).
-/

public section

namespace List

variable {α β M N G : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike G M N]
  [AddMonoidHomClass G M N]

/-! ### The Hochschild boundary of a shuffle product -/

/-- **The Hochschild boundary is a signed derivation for the shuffle product** of words with
initial letters `a` and `b`, if the letters of the two words commute. The initial letter of the
product is `a * b`. The letters `a` and `b` need not commute with each other. -/
theorem shuffleSum_hochschildSum [Semigroup α] {a b : α} {u v : List α}
    (hu : ∀ x ∈ u, ∀ y ∈ b :: v, Commute x y) (hv : ∀ y ∈ v, Commute a y) (K : α → List α → M) :
    shuffleSum u v (fun w ↦ hochschildSum (a * b) w K) =
      hochschildSum a u (fun a' u' ↦ shuffleSum u' v (K (a' * b))) +
        (-1 : ℤ) ^ u.length • hochschildSum b v (fun b' v' ↦ shuffleSum u v' (K (a * b'))) := by
  have h₁ : elimHead (fun x u' ↦ shuffleSum u' v (K (a * b * x))) u =
      elimHead (fun x u' ↦ shuffleSum u' v (K (a * x * b))) u := by
    cases u with
    | nil => simp
    | cons x u =>
      rw [elimHead_cons, elimHead_cons, mul_assoc, ← (hu x (by simp) b (by simp)).eq, mul_assoc]
  have h₂ : elimLast (fun y v' ↦ shuffleSum u v' (K (y * (a * b)))) v =
      elimLast (fun y v' ↦ shuffleSum u v' (K (a * (y * b)))) v := by
    rcases eq_nil_or_concat' v with rfl | ⟨v, y, rfl⟩
    · simp
    · rw [elimLast_concat, elimLast_concat, ← mul_assoc, ← (hv y (by simp)).eq,
        mul_assoc]
  have hsign : shuffleSum u v (fun w ↦ (-1 : ℤ) ^ w.length •
      elimLast (fun d t ↦ K (d * (a * b)) t) w) = (-1 : ℤ) ^ (u.length + v.length) •
        shuffleSum u v (elimLast fun d t ↦ K (d * (a * b)) t) := by
    rw [← shuffleSum_zsmul]
    exact shuffleSum_congr fun w hw ↦ by rw [hw.length_eq, length_append]
  simp only [hochschildSum_def, shuffleSum_add, shuffleSum_sub, hsign]
  rw [shuffleSum_elimHead, shuffleSum_elimLast, shuffleSum_barSum, commutatorSum_eq_zero_of_commute
    fun x hx y hy ↦ hu x hx y (by simp [hy]), h₁, h₂]
  simp only [mul_assoc, pow_add]
  rcases neg_one_pow_eq_or ℤ v.length with h | h <;> rw [h] <;> module

/-! ### Marked words -/

section Marked

/-- The function of a word with letters marked in a monoid, which is `F` of the underlying word if
the product of the marks satisfies `p`, and zero otherwise. -/
private noncomputable def filterMark {S : Type*} [Monoid S] (p : S → Prop) (F : List α → M) :
    List (α × S) → M :=
  {w | p (w.map Prod.snd).prod}.indicator fun w ↦ F (w.map Prod.fst)

section

variable {S : Type*} [Monoid S] {p : S → Prop}

private theorem filterMark_of_pos (F : List α → M) {w : List (α × S)}
    (h : p (w.map Prod.snd).prod) : filterMark p F w = F (w.map Prod.fst) :=
  Set.indicator_of_mem (s := {w : List (α × S) | p (w.map Prod.snd).prod}) h _

private theorem filterMark_of_neg (F : List α → M) {w : List (α × S)}
    (h : ¬ p (w.map Prod.snd).prod) : filterMark p F w = 0 :=
  Set.indicator_of_notMem (s := {w : List (α × S) | p (w.map Prod.snd).prod}) h _

private theorem filterMark_congr {F G : List α → M} {w : List (α × S)}
    (h : F (w.map Prod.fst) = G (w.map Prod.fst)) : filterMark p F w = filterMark p G w := by
  by_cases hw : p (w.map Prod.snd).prod
  · rw [filterMark_of_pos _ hw, filterMark_of_pos _ hw, h]
  · rw [filterMark_of_neg _ hw, filterMark_of_neg _ hw]

private theorem filterMark_cons (p : S → Prop) (F : List α → M) (a : α) (s : S) :
    (fun w ↦ filterMark p F ((a, s) :: w)) =
      filterMark (fun t ↦ p (s * t)) (fun w ↦ F (a :: w)) := by
  ext w
  by_cases h : p (s * (w.map Prod.snd).prod)
  · rw [filterMark_of_pos _ (by simpa using h), filterMark_of_pos _ h]; simp
  · rw [filterMark_of_neg _ (by simpa using h), filterMark_of_neg _ h]

private theorem filterMark_concat (p : S → Prop) (F : List α → M) (a : α) (s : S) :
    (fun w ↦ filterMark p (elimLast fun d t ↦ F (d :: t)) (w ++ [(a, s)])) =
      filterMark (fun t ↦ p (t * s)) (fun w ↦ F (a :: w)) := by
  ext w
  by_cases h : p ((w.map Prod.snd).prod * s)
  · rw [filterMark_of_pos _ (by simpa using h), filterMark_of_pos _ h]; simp
  · rw [filterMark_of_neg _ (by simpa using h), filterMark_of_neg _ h]

private theorem barSum_filterMark [Mul α] (p : S → Prop) (F : List α → M) (w : List (α × S)) :
    barSum w (filterMark p F) = filterMark p (fun t ↦ barSum t F) w := by
  induction w generalizing p F with
  | nil => simp [filterMark, Set.indicator]
  | cons a w ih =>
    cases w with
    | nil => simp [filterMark, Set.indicator]
    | cons b w =>
      rw [barSum_cons_cons, filterMark_cons p F a.1 a.2, ih]
      by_cases h : p (a.2 * (b.2 * (w.map Prod.snd).prod))
      · rw [filterMark_of_pos _ (by simpa [mul_assoc] using h),
          filterMark_of_pos _ (by simpa using h), filterMark_of_pos _ (by simpa using h)]
        simp [barSum_cons_cons]
      · rw [filterMark_of_neg _ (by simpa [mul_assoc] using h),
          filterMark_of_neg _ (by simpa using h), filterMark_of_neg _ (by simpa using h), sub_zero]

/-- A letter with the trivial mark. -/
private abbrev unmarked (a : α) : α × S := (a, 1)

private theorem map_fst_map_unmarked (w : List α) :
    (w.map (unmarked (S := S))).map Prod.fst = w := by
  simp [Function.comp_def]

private theorem map_snd_map_unmarked (w : List α) :
    (w.map (unmarked (S := S))).map Prod.snd = replicate w.length 1 := by
  simp [Function.comp_def, map_const']

private theorem prod_map_snd_eq {X Y w : List (α × S)} {m : S} {i j : ℕ}
    (h : (X ++ Y).map Prod.snd = replicate i 1 ++ m :: replicate j 1) (hw : w ~ X ++ Y) :
    (w.map Prod.snd).prod = m := by
  have h₁ : m :: replicate (i + j) 1 ~ w.map Prod.snd := by
    refine ((hw.map Prod.snd).trans ?_).symm
    rw [h, replicate_add]; exact perm_middle
  rw [← h₁.prod_eq' (pairwise_cons.2 ⟨fun y hy ↦ by simp [eq_of_mem_replicate hy],
    pairwise_replicate.2 (Or.inr (Commute.refl 1))⟩)]
  simp

private theorem shuffleSum_filterMark_of_pos (F : List α → M) {X Y : List (α × S)} {m : S}
    (hp : p m) {i j : ℕ} (h : (X ++ Y).map Prod.snd = replicate i 1 ++ m :: replicate j 1) :
    shuffleSum X Y (filterMark p F) = shuffleSum (X.map Prod.fst) (Y.map Prod.fst) F := by
  rw [shuffleSum_map]
  exact shuffleSum_congr fun w hw ↦ filterMark_of_pos _ (by rwa [prod_map_snd_eq h hw])

private theorem shuffleSum_filterMark_of_neg (F : List α → M) {X Y : List (α × S)} {m : S}
    (hp : ¬ p m) {i j : ℕ} (h : (X ++ Y).map Prod.snd = replicate i 1 ++ m :: replicate j 1) :
    shuffleSum X Y (filterMark p F) = 0 :=
  (shuffleSum_congr fun w hw ↦ filterMark_of_neg _ (by rwa [prod_map_snd_eq h hw])).trans
    (shuffleSum_zero X Y)

private theorem shuffleSum_filterMark_unmarked_of_pos {F : List α → M} {u v : List α} (hp : p 1) :
    shuffleSum (u.map unmarked) (v.map unmarked) (filterMark p F) = shuffleSum u v F := by
  rw [shuffleSum_map]
  refine shuffleSum_congr fun w _ ↦ ?_
  rw [filterMark_of_pos _ (by simpa [Function.comp_def]), map_fst_map_unmarked]

private theorem shuffleSum_filterMark_unmarked_of_neg {F : List α → M} {u v : List α}
    (hp : ¬ p 1) : shuffleSum (u.map unmarked) (v.map unmarked) (filterMark p F) = 0 := by
  rw [shuffleSum_map, ← shuffleSum_zero u v]
  exact shuffleSum_congr fun w _ ↦ filterMark_of_neg _ (by simpa [Function.comp_def])

/-- A signed sum over the rotations of a word with one marked letter. -/
private theorem cyclicSum_marked {b : α} {m : S} {H : List (α × S) → M} {K : List α → M}
    {v : List α} (h : ∀ s p : List α, s ++ p = v →
      H (p.map unmarked ++ (b, m) :: s.map unmarked) = K (p ++ b :: s)) :
    cyclicSum (b, m) (v.map unmarked) H = cyclicSum b v K := by
  rw [cyclicSum_eq_splitSum, splitSum_map]
  rw [cyclicSum_eq_splitSum]
  exact splitSum_congr fun s p hs ↦ by rw [h s p hs, length_map, length_map]

end

/-- The generator marking the initial letter of the first word. -/
private abbrev markL : FreeMonoid Bool := FreeMonoid.of true

/-- The generator marking the initial letter of the second word. -/
private abbrev markR : FreeMonoid Bool := FreeMonoid.of false

/-- The condition that the initial letter of the first word comes before that of the second word. -/
private abbrev LeftFirst (t : FreeMonoid Bool) : Prop := t = markL * markR

private theorem not_leftFirst_one : ¬ LeftFirst 1 := fun h ↦ by
  simpa using congrArg FreeMonoid.toList h

private theorem not_leftFirst_markR_mul_markL : ¬ LeftFirst (markR * markL) := fun h ↦ by
  simpa using congrArg FreeMonoid.toList h

end Marked

/-! ### The signed sum over cyclic shuffles -/

/-- The signed sum of `F` over the cyclic shuffles of the words `a :: u` and `b :: v`: the shuffles
of a rotation of `a :: u` and a rotation of `b :: v` in which the given occurrence of `a` comes
before that of `b`. The sign is the product of the signs of the two rotations and the shuffle. -/
noncomputable def cyclicShuffleSum (a : α) (u : List α) (b : α) (v : List α) (F : List α → M) : M :=
  cyclicSum (a, markL) (u.map unmarked) fun X ↦ cyclicSum (b, markR) (v.map unmarked) fun Y ↦
    shuffleSum X Y (filterMark LeftFirst F)

/-- The shuffles of two rotations in which `a` comes before `b`, in terms of the position of `a`. -/
private theorem shuffleSum_filterMark_leftFirst (a b : α) (p s p' s' : List α) (F : List α → M) :
    shuffleSum (p.map unmarked ++ (a, markL) :: s.map unmarked)
      (p'.map unmarked ++ (b, markR) :: s'.map unmarked) (filterMark LeftFirst F) =
    splitSum (fun q r ↦ (-1 : ℤ) ^ ((s.length + 1) * q.length) • shuffleSum p q fun w ↦
      shuffleSum s (r ++ b :: s') fun w' ↦ F (w ++ a :: w')) p' := by
  have h₁ {w : List (α × FreeMonoid Bool)} {x y : List α} (hw : w ~ x.map unmarked ++
      y.map unmarked) : (w.map Prod.snd).prod = 1 := by
    refine prod_eq_one fun m hm ↦ ?_
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hm
    have := hw.mem_iff.1 hz
    aesop
  rw [shuffleSum_append_cons, splitSum_append_cons, splitSum_map, splitSum_map, length_map]
  -- if `b` comes before `a`, then the marks are in the wrong order
  have h₀ : splitSum (fun q r ↦ (-1 : ℤ) ^ ((s.length + 1) *
      (p'.map unmarked ++ (b, markR) :: q.map unmarked).length) •
        shuffleSum (p.map unmarked) (p'.map unmarked ++ (b, markR) :: q.map unmarked) fun w₁ ↦
          shuffleSum (s.map unmarked) (r.map unmarked) fun w₂ ↦
            filterMark LeftFirst F (w₁ ++ (a, markL) :: w₂)) s' = 0 := by
    rw [← splitSum_zero s']
    refine splitSum_congr fun q r _ ↦ ?_
    refine (congrArg _ ((shuffleSum_congr fun w₁ hw₁ ↦ ?_).trans (shuffleSum_zero _ _))).trans
      (smul_zero _)
    refine (shuffleSum_congr fun w₂ hw₂ ↦ filterMark_of_neg _ ?_).trans (shuffleSum_zero _ _)
    have hm := prod_map_snd_eq (m := markR) (i := p.length + p'.length) (j := q.length)
      (by simp only [map_append, map_cons, map_snd_map_unmarked, replicate_add, append_assoc]) hw₁
    rw [map_append, map_cons, prod_append, prod_cons, hm, h₁ hw₂, mul_one]
    exact not_leftFirst_markR_mul_markL
  rw [h₀, add_zero]
  refine splitSum_congr fun q r _ ↦ ?_
  rw [length_map]
  refine congrArg _ ?_
  have hq := shuffleSum_map Prod.fst (p.map (unmarked (S := FreeMonoid Bool))) (q.map unmarked)
    fun w ↦ shuffleSum s (r ++ b :: s') fun w' ↦ F (w ++ a :: w')
  rw [map_fst_map_unmarked, map_fst_map_unmarked] at hq
  rw [hq]
  refine shuffleSum_congr fun w₁ hw₁ ↦ ?_
  have hr := shuffleSum_map Prod.fst (s.map (unmarked (S := FreeMonoid Bool)))
    (r.map unmarked ++ (b, markR) :: s'.map unmarked) fun w' ↦ F (w₁.map Prod.fst ++ a :: w')
  simp only [map_append, map_cons, map_fst_map_unmarked] at hr
  rw [hr]
  refine shuffleSum_congr fun w₂ hw₂ ↦ ?_
  have hm := prod_map_snd_eq (m := markR) (i := s.length + r.length) (j := s'.length)
    (by simp only [map_append, map_cons, map_snd_map_unmarked, replicate_add, append_assoc]) hw₂
  rw [filterMark_of_pos _ (by rw [map_append, map_cons, prod_append, prod_cons, hm, h₁ hw₁,
    one_mul]), map_append, map_cons]

/-- **An explicit formula for the signed sum over cyclic shuffles.** A cyclic shuffle is given by
decompositions `u = s ++ p`, `v = s' ++ p'` and `p' = q ++ r`. It consists of a shuffle of `p` and
`q`, the letter `a`, and a shuffle of `s` and `r ++ b :: s'`. -/
theorem cyclicShuffleSum_eq_splitSum (a : α) (u : List α) (b : α) (v : List α) (F : List α → M) :
    cyclicShuffleSum a u b v F = splitSum (fun s p ↦ splitSum (fun s' p' ↦
      (-1 : ℤ) ^ (u.length * p.length + v.length * p'.length) •
        splitSum (fun q r ↦ (-1 : ℤ) ^ ((s.length + 1) * q.length) • shuffleSum p q fun w ↦
          shuffleSum s (r ++ b :: s') fun w' ↦ F (w ++ a :: w')) p') v) u := by
  rw [cyclicShuffleSum, cyclicSum_eq_splitSum, splitSum_map]
  refine splitSum_congr fun s p _ ↦ ?_
  rw [cyclicSum_eq_splitSum, splitSum_map, ← splitSum_zsmul]
  refine splitSum_congr fun s' p' _ ↦ ?_
  simp only [shuffleSum_filterMark_leftFirst, length_map, smul_smul, pow_add]

/-- The only cyclic shuffle of the words `[a]` and `[b]` is `[a, b]`. -/
@[simp]
theorem cyclicShuffleSum_nil_nil (a b : α) (F : List α → M) :
    cyclicShuffleSum a [] b [] F = F [a, b] := by
  simp [cyclicShuffleSum_eq_splitSum]

/-- The signed sum over cyclic shuffles depends only on the values at the permutations of the
concatenation of the two words. -/
theorem cyclicShuffleSum_congr {a b : α} {u v : List α} {F G : List α → M}
    (h : ∀ w, w ~ a :: u ++ b :: v → F w = G w) :
    cyclicShuffleSum a u b v F = cyclicShuffleSum a u b v G := by
  refine cyclicSum_congr fun s p hs ↦ cyclicSum_congr fun s' p' hs' ↦ shuffleSum_congr fun w hw ↦
    filterMark_congr (h _ ((hw.map Prod.fst).trans ?_))
  have h₁ : p ++ (a, markL) :: s ~ (a, markL) :: u.map unmarked := by
    rw [← hs]; exact perm_middle.trans (perm_append_comm.cons _)
  have h₂ : p' ++ (b, markR) :: s' ~ (b, markR) :: v.map unmarked := by
    rw [← hs']; exact perm_middle.trans (perm_append_comm.cons _)
  simpa only [map_append, map_cons, map_fst_map_unmarked] using (h₁.append h₂).map Prod.fst

/-- An additive map commutes with the signed sum over cyclic shuffles. -/
theorem map_cyclicShuffleSum (f : G) (a : α) (u : List α) (b : α) (v : List α)
    (F : List α → M) :
    f (cyclicShuffleSum a u b v F) = cyclicShuffleSum a u b v (fun w ↦ f (F w)) := by
  have h : (fun w ↦ f (filterMark LeftFirst F w)) =
      filterMark LeftFirst fun w ↦ f (F w) := by
    ext w
    by_cases hw : LeftFirst (w.map Prod.snd).prod
    · rw [filterMark_of_pos _ hw, filterMark_of_pos _ hw]
    · rw [filterMark_of_neg _ hw, filterMark_of_neg _ hw, map_zero]
  simp only [cyclicShuffleSum, map_cyclicSum, map_shuffleSum, h]

/-- The signed sum over cyclic shuffles is natural in the alphabet. -/
theorem cyclicShuffleSum_map (f : β → α) (a : β) (u : List β) (b : β) (v : List β)
    (F : List α → M) : cyclicShuffleSum (f a) (u.map f) (f b) (v.map f) F =
      cyclicShuffleSum a u b v (fun w ↦ F (w.map f)) := by
  let g : β × FreeMonoid Bool → α × FreeMonoid Bool := Prod.map f id
  have hg (w : List β) : (w.map f).map unmarked = (w.map unmarked).map g := by simp [g]
  have h : (fun w ↦ filterMark LeftFirst F (w.map g)) =
      filterMark LeftFirst fun w ↦ F (w.map f) := by
    ext w
    have h₁ : (w.map g).map Prod.snd = w.map Prod.snd := by simp [g, Function.comp_def]
    have h₂ : (w.map g).map Prod.fst = (w.map Prod.fst).map f := by simp [g, Function.comp_def]
    by_cases hw : LeftFirst (w.map Prod.snd).prod
    · rw [filterMark_of_pos _ (by rwa [h₁]), filterMark_of_pos _ hw, h₂]
    · rw [filterMark_of_neg _ (by rwa [h₁]), filterMark_of_neg _ hw]
  have ha (x : β) (m : FreeMonoid Bool) : (f x, m) = g (x, m) := by simp [g]
  rw [cyclicShuffleSum, cyclicShuffleSum, hg, hg, ha, ha, cyclicSum_map]
  simp only [cyclicSum_map, shuffleSum_map, h]

/-- The signed sum over cyclic shuffles is additive in the function. -/
theorem cyclicShuffleSum_add (a : α) (u : List α) (b : α) (v : List α) (F G : List α → M) :
    cyclicShuffleSum a u b v (fun w ↦ F w + G w) =
      cyclicShuffleSum a u b v F + cyclicShuffleSum a u b v G := by
  have h : filterMark LeftFirst (fun w ↦ F w + G w) =
      fun w ↦ filterMark LeftFirst F w + filterMark LeftFirst G w := by
    ext w
    by_cases hw : LeftFirst (w.map Prod.snd).prod
    · rw [filterMark_of_pos _ hw, filterMark_of_pos _ hw, filterMark_of_pos _ hw]
    · rw [filterMark_of_neg _ hw, filterMark_of_neg _ hw, filterMark_of_neg _ hw, add_zero]
  simp only [cyclicShuffleSum, h, shuffleSum_add, cyclicSum_add]

/-- The signed sum over cyclic shuffles, as an additive map of the function. -/
noncomputable def cyclicShuffleSumHom (a : α) (u : List α) (b : α) (v : List α) :
    (List α → M) →+ M :=
  AddMonoidHom.mk' (cyclicShuffleSum a u b v) (cyclicShuffleSum_add a u b v)

/-- The additive map `cyclicShuffleSumHom` is the signed sum over cyclic shuffles. -/
@[simp]
theorem cyclicShuffleSumHom_apply (a : α) (u : List α) (b : α) (v : List α) (F : List α → M) :
    cyclicShuffleSumHom a u b v F = cyclicShuffleSum a u b v F :=
  (rfl)

/-- The signed sum over cyclic shuffles commutes with subtraction of functions. -/
theorem cyclicShuffleSum_sub (a : α) (u : List α) (b : α) (v : List α) (F G : List α → M) :
    cyclicShuffleSum a u b v (fun w ↦ F w - G w) =
      cyclicShuffleSum a u b v F - cyclicShuffleSum a u b v G :=
  map_sub (cyclicShuffleSumHom a u b v) F G

/-- The signed sum over cyclic shuffles commutes with integer multiples of functions. -/
theorem cyclicShuffleSum_zsmul (a : α) (u : List α) (b : α) (v : List α) (n : ℤ)
    (F : List α → M) :
    cyclicShuffleSum a u b v (fun w ↦ n • F w) = n • cyclicShuffleSum a u b v F :=
  map_zsmul (cyclicShuffleSumHom a u b v) n F

/-- The signed sum over cyclic shuffles of the zero function vanishes. -/
@[simp]
theorem cyclicShuffleSum_zero (a : α) (u : List α) (b : α) (v : List α) :
    cyclicShuffleSum a u b v (fun _ ↦ (0 : M)) = 0 :=
  map_zero (cyclicShuffleSumHom a u b v)

/-- The shuffles of the rotations of two words, separated by their first letters for a function
`elimHead K`, and by their last letters for a function `elimLast L`. -/
private theorem cyclicSum_cyclicSum_elimHead_add_elimLast (c d : β) (X₀ Y₀ : List β)
    (K L : β → List β → M) :
    cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ fun Y ↦ shuffleSum X Y (elimHead K)) +
      (-1 : ℤ) ^ (X₀.length + Y₀.length) •
        cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ fun Y ↦ shuffleSum X Y (elimLast L)) =
    cyclicSum d Y₀ (fun Y ↦ cyclicSum c X₀ (elimHead fun x X ↦ shuffleSum X Y (K x))) -
      (-1 : ℤ) ^ X₀.length •
        cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ (elimHead fun y Y ↦ shuffleSum X Y (K y))) +
    (-1 : ℤ) ^ X₀.length •
        cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ (elimHead fun y Y ↦ shuffleSum X Y (L y))) -
      cyclicSum d Y₀ (fun Y ↦ cyclicSum c X₀ (elimHead fun x X ↦ shuffleSum X Y (L x))) := by
  have hl (e : β) (Z s p : List β) (h : s ++ p = Z) : (p ++ e :: s).length = Z.length + 1 := by
    rw [← h]; simp; omega
  have hK : cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ fun Y ↦ shuffleSum X Y (elimHead K)) =
      cyclicSum d Y₀ (fun Y ↦ cyclicSum c X₀ (elimHead fun x X ↦ shuffleSum X Y (K x))) +
      (-1 : ℤ) ^ (X₀.length + 1) •
        cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ (elimHead fun y Y ↦ shuffleSum X Y (K y))) := by
    rw [cyclicSum_comm d c, ← cyclicSum_zsmul, ← cyclicSum_add]
    refine cyclicSum_congr fun s p h ↦ ?_
    simp only [shuffleSum_elimHead, hl c X₀ s p h, cyclicSum_add, cyclicSum_zsmul]
  have hL : cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ fun Y ↦ shuffleSum X Y (elimLast L)) =
      (-1 : ℤ) ^ (Y₀.length + 1) •
        cyclicSum d Y₀ (fun Y ↦ cyclicSum c X₀ (elimLast fun x X ↦ shuffleSum X Y (L x))) +
      cyclicSum c X₀ (fun X ↦ cyclicSum d Y₀ (elimLast fun y Y ↦ shuffleSum X Y (L y))) := by
    rw [cyclicSum_comm d c, ← cyclicSum_zsmul, ← cyclicSum_add]
    refine cyclicSum_congr fun s p _ ↦ ?_
    rw [← cyclicSum_zsmul, ← cyclicSum_add]
    refine cyclicSum_congr fun s' p' h' ↦ ?_
    rw [shuffleSum_elimLast, hl d Y₀ s' p' h']
  rw [hK, hL]
  simp only [cyclicSum_elimLast, cyclicSum_zsmul, pow_add]
  rcases neg_one_pow_eq_or ℤ X₀.length with hX | hX <;>
    rcases neg_one_pow_eq_or ℤ Y₀.length with hY | hY <;> rw [hX, hY] <;> module

/-- The restriction of `F` to the words with `a` before `b`, as a function of the first letter and
the remaining letters. -/
private noncomputable def markHead (F : List α → M) (x : α × FreeMonoid Bool)
    (w : List (α × FreeMonoid Bool)) : M :=
  filterMark LeftFirst F (x :: w)

/-- The restriction to the words with `a` before `b` of the function which applies `F` to the word
with its last letter moved to the front, as a function of the last letter and the remaining
letters. -/
private noncomputable def markLast (F : List α → M) (x : α × FreeMonoid Bool)
    (w : List (α × FreeMonoid Bool)) : M :=
  filterMark LeftFirst (elimLast fun d w ↦ F (d :: w)) (w ++ [x])

private theorem markHead_mk (F : List α → M) (d : α) (m : FreeMonoid Bool) : markHead F (d, m) =
    filterMark (fun t ↦ LeftFirst (m * t)) fun w ↦ F (d :: w) :=
  filterMark_cons _ F d m

private theorem markLast_mk (F : List α → M) (d : α) (m : FreeMonoid Bool) : markLast F (d, m) =
    filterMark (fun t ↦ LeftFirst (t * m)) fun w ↦ F (d :: w) :=
  filterMark_concat _ F d m

private theorem filterMark_eq_elimHead (F : List α → M) :
    filterMark LeftFirst F = elimHead (markHead F) := by
  ext w
  cases w with
  | nil =>
    rw [elimHead_nil]
    exact filterMark_of_neg (p := LeftFirst) (w := []) F not_leftFirst_one
  | cons x w => rw [elimHead_cons, markHead]

private theorem filterMark_eq_elimLast (F : List α → M) :
    filterMark LeftFirst (elimLast fun d w ↦ F (d :: w)) = elimLast (markLast F) := by
  ext w
  rcases eq_nil_or_concat' w with rfl | ⟨w, x, rfl⟩
  · rw [elimLast_nil]
    exact filterMark_of_neg (p := LeftFirst) (w := []) (elimLast fun d w ↦ F (d :: w))
      not_leftFirst_one
  · rw [elimLast_concat, markLast]

/-- The rotations starting with an unmarked letter contribute equally to the two sums. -/
private theorem cyclicSum_markHead_sub_cyclicSum_markLast (F : List α → M) (c : α)
    (m : FreeMonoid Bool) (w : List α)
    (S : List (α × FreeMonoid Bool) → (List (α × FreeMonoid Bool) → M) →+ M) :
    cyclicSum (c, m) (w.map unmarked) (elimHead fun x X ↦ S X (markHead F x)) -
      cyclicSum (c, m) (w.map unmarked) (elimHead fun x X ↦ S X (markLast F x)) =
        S (w.map unmarked) (filterMark (fun t ↦ LeftFirst (m * t)) fun w ↦ F (c :: w)) -
          S (w.map unmarked) (filterMark (fun t ↦ LeftFirst (t * m)) fun w ↦ F (c :: w)) := by
  have h₁ : elimHead (fun x X ↦ S X (markHead F x) - S X (markLast F x)) = fun w ↦
      elimHead (fun x X ↦ S X (markHead F x)) w - elimHead (fun x X ↦ S X (markLast F x)) w :=
    funext fun w ↦ elimHead_sub _ _ _
  rw [← cyclicSum_sub, ← h₁, cyclicSum_elimHead_of_forall_eq_zero fun d hd t ↦ ?_,
    markHead_mk, markLast_mk]
  obtain ⟨d, _, rfl⟩ := mem_map.1 hd
  simp [markHead_mk, markLast_mk]

/-- **The cyclic shuffles starting with `a` or ending with `b`.** Compare the signed sum of `F` over
the cyclic shuffles of `a :: u` and `b :: v` with that of the function of the rotated word, in which
the last letter is moved to the front. The terms cancel, except for the cyclic shuffles starting
with `a` and the rotations of the cyclic shuffles ending with `b`. These are `a` followed by a
shuffle of `u` and a rotation of `b :: v`, and `b` followed by a shuffle of a rotation of `a :: u`
and `v`. -/
theorem cyclicShuffleSum_add_elimLast (a : α) (u : List α) (b : α) (v : List α)
    (F : List α → M) :
    cyclicShuffleSum a u b v F + (-1 : ℤ) ^ (u.length + v.length) •
        cyclicShuffleSum a u b v (elimLast fun d w ↦ F (d :: w)) =
      cyclicSum b v (fun t ↦ shuffleSum u t (fun w ↦ F (a :: w))) +
        (-1 : ℤ) ^ u.length • cyclicSum a u (fun t ↦ shuffleSum t v (fun w ↦ F (b :: w))) := by
  have ha : cyclicSum (b, markR) (v.map unmarked) (fun Y ↦ cyclicSum (a, markL) (u.map unmarked)
        (elimHead fun x X ↦ shuffleSum X Y (markHead F x))) -
      cyclicSum (b, markR) (v.map unmarked) (fun Y ↦ cyclicSum (a, markL) (u.map unmarked)
        (elimHead fun x X ↦ shuffleSum X Y (markLast F x))) =
      cyclicSum b v (fun t ↦ shuffleSum u t (fun w ↦ F (a :: w))) := by
    rw [← cyclicSum_sub]
    refine cyclicSum_marked fun s p _ ↦ ?_
    have h := cyclicSum_markHead_sub_cyclicSum_markLast F a markL u fun X ↦
      shuffleSumHom X (p.map unmarked ++ (b, markR) :: s.map unmarked)
    have hm : (u.map unmarked ++ (p.map unmarked ++ (b, markR) :: s.map unmarked)).map Prod.snd =
        replicate (u.length + p.length) 1 ++ markR :: replicate s.length 1 := by
      simp only [map_append, map_cons, map_snd_map_unmarked, replicate_add, append_assoc]
    simp only [shuffleSumHom_apply] at h
    rw [h, shuffleSum_filterMark_of_pos (p := fun t ↦ LeftFirst (markL * t)) _ rfl hm,
      shuffleSum_filterMark_of_neg (p := fun t ↦ LeftFirst (t * markL)) _
        not_leftFirst_markR_mul_markL hm, sub_zero]
    simp only [map_append, map_cons, map_fst_map_unmarked]
  have hb : cyclicSum (a, markL) (u.map unmarked) (fun X ↦ cyclicSum (b, markR) (v.map unmarked)
        (elimHead fun y Y ↦ shuffleSum X Y (markHead F y))) -
      cyclicSum (a, markL) (u.map unmarked) (fun X ↦ cyclicSum (b, markR) (v.map unmarked)
        (elimHead fun y Y ↦ shuffleSum X Y (markLast F y))) =
      -cyclicSum a u (fun t ↦ shuffleSum t v (fun w ↦ F (b :: w))) := by
    rw [← cyclicSum_sub, ← neg_one_zsmul, ← cyclicSum_zsmul]
    refine cyclicSum_marked fun s p _ ↦ ?_
    have h := cyclicSum_markHead_sub_cyclicSum_markLast F b markR v fun Y ↦
      shuffleSumHom (p.map unmarked ++ (a, markL) :: s.map unmarked) Y
    have hm : ((p.map unmarked ++ (a, markL) :: s.map unmarked) ++ v.map unmarked).map Prod.snd =
        replicate p.length 1 ++ markL :: replicate (s.length + v.length) 1 := by
      simp only [map_append, map_cons, map_snd_map_unmarked, replicate_add, append_assoc,
        cons_append]
    simp only [shuffleSumHom_apply] at h
    rw [h, shuffleSum_filterMark_of_neg (p := fun t ↦ LeftFirst (markR * t)) _
        not_leftFirst_markR_mul_markL hm,
      shuffleSum_filterMark_of_pos (p := fun t ↦ LeftFirst (t * markR)) _ rfl hm, zero_sub,
      neg_one_zsmul]
    simp only [map_append, map_cons, map_fst_map_unmarked]
  have h := cyclicSum_cyclicSum_elimHead_add_elimLast (a, markL) (b, markR) (u.map unmarked)
    (v.map unmarked) (markHead F) (markLast F)
  rw [length_map, length_map] at h
  rw [cyclicShuffleSum, cyclicShuffleSum, filterMark_eq_elimHead, filterMark_eq_elimLast, h]
  linear_combination (norm := module) ha - (-1 : ℤ) ^ u.length • hb

private theorem filterMark_unmarked_cons (F : List α → M) (x : α) :
    (fun w ↦ filterMark LeftFirst F (unmarked x :: w)) =
      filterMark LeftFirst fun w ↦ F (x :: w) := by
  simp [filterMark_cons]

/-- There is no contribution of mixed products if only the second word has a marked letter. -/
private theorem commutatorSum_map_unmarked_left [Mul α] {u v₂ v₁ : List α} {b : α}
    (h : ∀ x ∈ u, ∀ y ∈ v₂ ++ b :: v₁, Commute x y) (m : FreeMonoid Bool)
    (F : List (α × FreeMonoid Bool) → M) :
    commutatorSum (u.map unmarked) (v₂.map unmarked ++ (b, m) :: v₁.map unmarked) F = 0 :=
  commutatorSum_eq_zero_of_commute (fun x hx y hy ↦ by
    obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
    refine Prod.ext (h x hx' y.1 ?_) (by simp)
    simpa only [map_append, map_cons, map_fst_map_unmarked] using mem_map_of_mem (f := Prod.fst) hy)
    F

/-- There is no contribution of mixed products if only the first word has a marked letter. -/
private theorem commutatorSum_map_unmarked_right [Mul α] {u₂ u₁ v : List α} {a : α}
    (h : ∀ x ∈ u₂ ++ a :: u₁, ∀ y ∈ v, Commute x y) (m : FreeMonoid Bool)
    (F : List (α × FreeMonoid Bool) → M) :
    commutatorSum (u₂.map unmarked ++ (a, m) :: u₁.map unmarked) (v.map unmarked) F = 0 :=
  commutatorSum_eq_zero_of_commute (fun x hx y hy ↦ by
    obtain ⟨y, hy', rfl⟩ := mem_map.1 hy
    refine Prod.ext (h x.1 ?_ y hy') (by simp)
    simpa only [map_append, map_cons, map_fst_map_unmarked] using mem_map_of_mem (f := Prod.fst) hx)
    F

/-- The products of the two marked letters in the shuffles of two words with commuting letters. Only
the product with `a` before `b` has the required mark, and it contributes the shuffles of the
letters before and after it. -/
private theorem commutatorSum_marked [Mul α] (F : List α → M) (a b : α) (u₁ u₂ v₁ v₂ : List α)
    (hu : ∀ x ∈ u₂ ++ u₁, ∀ y ∈ v₂ ++ b :: v₁, Commute x y) (hv : ∀ y ∈ v₂ ++ v₁, Commute a y) :
    commutatorSum (u₂.map unmarked ++ (a, markL) :: u₁.map unmarked)
      (v₂.map unmarked ++ (b, markR) :: v₁.map unmarked) (filterMark LeftFirst F) =
    (-1 : ℤ) ^ (u₁.length + u₂.length + v₂.length * u₁.length) •
      shuffleSum u₂ v₂ (fun w₂ ↦ shuffleSum u₁ v₁ (fun w₁ ↦ F (w₂ ++ (a * b) :: w₁))) := by
  have hc (x y : α) (hxy : Commute x y) (m m' : FreeMonoid Bool) (hm : m * m' = m' * m) :
      (x, m) * (y, m') = (y, m') * (x, m) := Prod.ext hxy hm
  induction u₂ generalizing F v₂ with
  | nil =>
    induction v₂ generalizing F with
    | nil =>
      have h₁ := commutatorSum_map_unmarked_left (u := u₁) (v₂ := []) (b := b) (v₁ := v₁)
        (by grind) markR (M := M)
      have h₂ := commutatorSum_map_unmarked_right (u₂ := []) (a := a) (u₁ := u₁) (v := v₁)
        (by grind) markL (M := M)
      simp only [map_nil, nil_append] at h₁ h₂ ⊢
      rw [commutatorSum_cons_cons, h₁, h₂]
      simp only [Prod.mk_mul_mk, filterMark_cons]
      rw [shuffleSum_filterMark_unmarked_of_pos (by simp),
        shuffleSum_filterMark_unmarked_of_neg (by simpa using not_leftFirst_markR_mul_markL)]
      simp
    | cons y v₂ ih =>
      have h₁ := commutatorSum_map_unmarked_left (u := u₁) (v₂ := y :: v₂) (b := b) (v₁ := v₁)
        (by grind) markR (M := M)
      have h₂ := ih (fun w ↦ F (y :: w)) (by grind) (by grind)
      simp only [map_cons, map_nil, nil_append, cons_append] at h₁ h₂ ⊢
      rw [commutatorSum_cons_cons, h₁, filterMark_unmarked_cons, h₂,
        hc a y (hv y (by simp)) _ _ (by simp)]
      simp only [shuffleSum_nil_left, length_nil, length_cons, length_map, cons_append]
      module
  | cons x u₂ ih =>
    have hx (y : α) (hy : y ∈ v₂ ++ b :: v₁) (m : FreeMonoid Bool) :=
      hc x y (hu x (by simp) y hy) 1 m (by simp)
    have h₁ (F : List α → M) := ih F v₂ (by grind) hv
    induction v₂ generalizing F with
    | nil =>
      have h₂ := commutatorSum_map_unmarked_right (u₂ := x :: u₂) (a := a) (u₁ := u₁) (v := v₁)
        (by grind) markL (M := M)
      simp only [map_cons, map_nil, nil_append, cons_append] at h₁ h₂ ⊢
      rw [commutatorSum_cons_cons, h₂, filterMark_unmarked_cons, h₁, hx b (by simp)]
      simp only [shuffleSum_nil_right, length_nil, length_cons, cons_append]
      module
    | cons y v₂ ih₂ =>
      have h₂ := ih₂ (fun w ↦ F (y :: w)) (by grind) (by grind)
        (fun z hz ↦ hx z (by grind))
        fun F ↦ ih F v₂ (by grind) (by grind)
      simp only [map_cons, cons_append] at h₁ h₂ ⊢
      rw [commutatorSum_cons_cons, filterMark_unmarked_cons, filterMark_unmarked_cons, h₂,
        hx y (by simp), h₁ fun w ↦ F (x :: w)]
      simp only [shuffleSum_cons_cons, length_cons, cons_append, length_append, length_map]
      module

/-- The sum of the products of the two initial letters over the cyclic shuffles of `a :: u` and
`b :: v` is the signed sum over the rotations of the shuffle product. -/
private theorem cyclicSum_commutatorSum_marked [Mul α] {a b : α} {u v : List α}
    (hu : ∀ x ∈ u, ∀ y ∈ b :: v, Commute x y) (hv : ∀ y ∈ v, Commute a y) (F : List α → M) :
    cyclicSum (a, markL) (u.map unmarked) (fun X ↦ cyclicSum (b, markR) (v.map unmarked)
      (fun Y ↦ commutatorSum X Y (filterMark LeftFirst F))) =
        (-1 : ℤ) ^ u.length • shuffleSum u v (fun w ↦ cyclicSum (a * b) w F) := by
  have hK : (fun w ↦ cyclicSum (a * b) w F) = splitSum fun w₁ w₂ ↦
      (-1 : ℤ) ^ ((w₁.length + w₂.length) * w₂.length) • F (w₂ ++ (a * b) :: w₁) :=
    funext fun w ↦ cyclicSum_eq_splitSum_length_add _ _ _
  rw [hK, shuffleSum_splitSum, cyclicSum_eq_splitSum, splitSum_map, ← splitSum_zsmul]
  refine splitSum_congr fun u₁ u₂ hu' ↦ ?_
  rw [cyclicSum_eq_splitSum, splitSum_map, ← splitSum_zsmul, ← splitSum_zsmul]
  refine splitSum_congr fun v₁ v₂ hv' ↦ ?_
  have hl : shuffleSum u₁ v₁ (fun w₁ ↦ shuffleSum u₂ v₂ fun w₂ ↦
      (-1 : ℤ) ^ ((w₁.length + w₂.length) * w₂.length) • F (w₂ ++ (a * b) :: w₁)) =
      (-1 : ℤ) ^ ((u.length + v.length) * (u₂.length + v₂.length)) •
        shuffleSum u₁ v₁ (fun w₁ ↦ shuffleSum u₂ v₂ fun w₂ ↦ F (w₂ ++ (a * b) :: w₁)) := by
    rw [← shuffleSum_zsmul]
    refine shuffleSum_congr fun w₁ hw₁ ↦ ?_
    rw [← shuffleSum_zsmul]
    refine shuffleSum_congr fun w₂ hw₂ ↦ congrArg (· • _) ?_
    rw [hw₁.length_eq, hw₂.length_eq, ← hu', ← hv']
    simp only [length_append]
    ring
  rw [commutatorSum_marked F a b u₁ u₂ v₁ v₂, hl, shuffleSum_comm]
  · simp only [smul_smul, length_map, ← pow_add]
    refine congrArg (· • _) ?_
    rw [← hu', ← hv', length_append, length_append]
    exact neg_one_pow_congr (by grind)
  · exact fun x hx y hy ↦ hu x (by grind) y (by grind)
  · exact fun y hy ↦ hv y (by grind)

/-- **The bar boundary of a cyclic shuffle product.** If the letters of the two words commute, the
bar boundary of the cyclic shuffles of `a :: u` and `b :: v` consists of the cyclic shuffle products
with the Hochschild boundaries of the two words, and the rotations of the shuffle product of the
two words, which has the initial letter `a * b`. The letters `a` and `b` need not commute with each
other. -/
theorem cyclicShuffleSum_barSum [Mul α] {a b : α} {u v : List α}
    (hu : ∀ x ∈ u, ∀ y ∈ b :: v, Commute x y) (hv : ∀ y ∈ v, Commute a y) (F : List α → M) :
    cyclicShuffleSum a u b v (fun w ↦ barSum w F) =
      hochschildSum a u (fun a' u' ↦ cyclicShuffleSum a' u' b v F) -
      (-1 : ℤ) ^ u.length • hochschildSum b v (fun b' v' ↦ cyclicShuffleSum a u b' v' F) +
      (-1 : ℤ) ^ u.length • shuffleSum u v (fun w ↦ cyclicSum (a * b) w F) := by
  have hF : filterMark LeftFirst (fun w ↦ barSum w F) =
      fun w : List (α × FreeMonoid Bool) ↦ barSum w (filterMark LeftFirst F) :=
    funext fun w ↦ (barSum_filterMark _ _ _).symm
  have h₁ : cyclicSum (a, markL) (u.map unmarked) (fun X ↦ cyclicSum (b, markR) (v.map unmarked)
      (fun Y ↦ barSum X fun X' ↦ shuffleSum X' Y (filterMark LeftFirst F))) =
        hochschildSum a u (fun a' u' ↦ cyclicShuffleSum a' u' b v F) := by
    simp_rw [← barSum_cyclicSum_comm]
    rw [cyclicSum_barSum]
    exact hochschildSum_map unmarked (·, markL) (by simp) (by simp) (by simp) a u _
  have h₂ : cyclicSum (a, markL) (u.map unmarked) (fun X ↦ cyclicSum (b, markR) (v.map unmarked)
      (fun Y ↦ barSum Y fun Y' ↦ shuffleSum X Y' (filterMark LeftFirst F))) =
        hochschildSum b v (fun b' v' ↦ cyclicShuffleSum a u b' v' F) := by
    rw [cyclicSum_comm]
    simp_rw [← barSum_cyclicSum_comm]
    rw [cyclicSum_barSum]
    refine (hochschildSum_map unmarked (·, markR) (by simp) (by simp) (by simp) b v _).trans ?_
    exact congrArg _ (funext fun b' ↦ funext fun v' ↦ cyclicSum_comm _ _ _ _ _)
  rw [← h₁, ← h₂, ← cyclicSum_commutatorSum_marked hu hv, cyclicShuffleSum, hF, ← cyclicSum_zsmul,
    ← cyclicSum_sub, ← cyclicSum_add]
  refine cyclicSum_congr fun s p hs ↦ ?_
  rw [← cyclicSum_zsmul, ← cyclicSum_sub, ← cyclicSum_add]
  refine cyclicSum_congr fun s' p' _ ↦ ?_
  have hl : (p ++ (a, markL) :: s).length = u.length + 1 := by
    have := congrArg length hs; simp at this ⊢; omega
  rw [shuffleSum_barSum, hl]
  module

end List
