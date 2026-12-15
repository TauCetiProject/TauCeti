/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Basic
import TauCeti.Combinatorics.Tucker.Flag
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Abs

/-!
# Tucker's lemma on the lattice cross-polytope

This file proves `TauCeti.lattice_tucker`: if every integer point `x` of the `ℓ¹`-ball
`∑ i, |x i| ≤ m` in `ℤⁿ` carries a nonzero integer label of absolute value at most `n`, and the
labelling is antipodal on the boundary sphere `∑ i, |x i| = m`, then two points of the ball which
differ by at most one in every coordinate carry opposite labels. This is the discrete form of
Tucker's lemma from which the Borsuk–Ulam theorem follows by a compactness argument, since the
ball of radius `m`, scaled by `1 / m`, has mesh `1 / m` in every coordinate.

The proof applies `TauCeti.flag_tucker` to an explicit centrally symmetric triangulation. The
ball of radius `m` in `ℤⁿ` is identified with the upper half `x n ≥ 0` of the lattice sphere
`∑ i, |x i| = m` in `ℤⁿ⁺¹`. A point `x` of this sphere is recorded by the partial sums
`z j = |x 0| + ⋯ + |x (j - 1)|` of the absolute values of its coordinates; on each closed orthant
this is a bijection onto an order simplex, and the simplices of the triangulation are the sets of
points in a common closed orthant whose vectors `z` are pairwise comparable and differ by at most
one in every coordinate: the Freudenthal (Kuhn) triangulation of the order simplex, copied into
every orthant. For `d ≤ n` the `d`-th hemisphere of the flag consists of the simplices whose
points vanish beyond the coordinate `d` and are nonnegative at it.

The hypotheses of the flag lemma are checked by counting chains of integer vectors. A set of
pairwise near vectors whose distinct comparable members always differ in a coordinate of a set
`J'` has at most `#J' + 1` members; this bounds the simplices which stay in a lower-dimensional
part of the sphere. A chain of `#J` vectors varying in the coordinates of `J` extends to a chain
of `#J + 1` vectors in exactly two ways, with the two new vectors adding up to the sum of two
members of the chain. Counting the points over these two vectors gives the incidence count: a
`d`-simplex of the `(d + 1)`-th hemisphere lies in one `(d + 1)`-simplex there when it lies on the
boundary of the hemisphere, and in two otherwise.

## Main results

* `TauCeti.lattice_tucker`: Tucker's lemma on the lattice cross-polytope.

## References

* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004),
  163–170: Lemma 2.1 (Tucker's lemma for special triangulations of the cross-polytope).
* T. Prescott and F. E. Su, *A constructive proof of Ky Fan's generalization of Tucker's lemma*,
  J. Combin. Theory Ser. A 111 (2005), 257–265, arXiv:math/0310444: the flag of hemispheres
  (p. 2) and Theorem 2 (p. 6).
* H. Freudenthal, *Simplizialzerlegungen von beschränkter Flachheit*, Ann. of Math. 43 (1942),
  580–582, and H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Develop. 4
  (1960), 518–524: the triangulation used on each orthant.
-/

public section

open Finset

namespace TauCeti

namespace LatticeTucker

/-! ### Chains of integer vectors with steps of at most one -/

/-- `b` lies above `a` by at most one in every coordinate. -/
private def StepLE (a b : ℕ → ℤ) : Prop := ∀ j, a j ≤ b j ∧ b j ≤ a j + 1

/-- `a` and `b` are comparable, and differ by at most one in every coordinate. -/
private def Near (a b : ℕ → ℤ) : Prop := StepLE a b ∨ StepLE b a

private lemma StepLE.refl (a : ℕ → ℤ) : StepLE a a := fun _ => ⟨le_rfl, by omega⟩

private lemma Near.refl (a : ℕ → ℤ) : Near a a := .inl (StepLE.refl a)

private lemma Near.symm {a b : ℕ → ℤ} (h : Near a b) : Near b a := Or.symm h

private lemma StepLE.sum_le {a b : ℕ → ℤ} (h : StepLE a b) (J : Finset ℕ) :
    ∑ j ∈ J, a j ≤ ∑ j ∈ J, b j ∧ ∑ j ∈ J, b j ≤ ∑ j ∈ J, a j + #J := by
  refine ⟨sum_le_sum fun j _ => (h j).1, ?_⟩
  calc ∑ j ∈ J, b j ≤ ∑ j ∈ J, (a j + 1) := sum_le_sum fun j _ => (h j).2
    _ = ∑ j ∈ J, a j + #J := by rw [sum_add_distrib]; simp

/-- Two vectors that agree off `J`, one above the other, with equal sums over `J`, are equal. -/
private lemma StepLE.eq_of_sum_eq {a b : ℕ → ℤ} {J : Finset ℕ} (h : StepLE a b)
    (hJ : ∀ j ∉ J, a j = b j) (hs : ∑ j ∈ J, a j = ∑ j ∈ J, b j) : a = b := by
  funext j
  by_cases hj : j ∈ J
  · exact (sum_eq_sum_iff_of_le fun j _ => (h j).1).1 hs j hj
  · exact hJ j hj

private lemma StepLE.of_near_of_sum_lt {a b : ℕ → ℤ} {J : Finset ℕ} (h : Near a b)
    (hs : ∑ j ∈ J, a j < ∑ j ∈ J, b j) : StepLE a b :=
  h.resolve_right fun h' => absurd (h'.sum_le J).1 (not_le.2 hs)

private lemma Near.eq_of_sum_eq {a b : ℕ → ℤ} {J : Finset ℕ} (h : Near a b)
    (hJ : ∀ j ∉ J, a j = b j) (hs : ∑ j ∈ J, a j = ∑ j ∈ J, b j) : a = b := by
  rcases h with h | h
  · exact h.eq_of_sum_eq hJ hs
  · exact (h.eq_of_sum_eq (fun j hj => (hJ j hj).symm) hs.symm).symm

/-- On a set of pairwise near vectors, the sum over `J` orders the elements. -/
private lemma StepLE.of_near_of_sum_le {a b : ℕ → ℤ} {J : Finset ℕ} (h : Near a b)
    (hJ : ∀ j ∉ J, a j = b j) (hs : ∑ j ∈ J, a j ≤ ∑ j ∈ J, b j) : StepLE a b := by
  rcases hs.lt_or_eq with hs | hs
  · exact .of_near_of_sum_lt h hs
  · exact h.eq_of_sum_eq hJ hs ▸ StepLE.refl a

/-- A step of total size `#J` over `J` raises every coordinate of `J`. -/
private lemma StepLE.eq_add_of_sum_eq {a b : ℕ → ℤ} {J : Finset ℕ} (h : StepLE a b)
    (hJ : ∀ j ∉ J, a j = b j) (hs : ∑ j ∈ J, b j = ∑ j ∈ J, a j + #J) :
    b = fun j => a j + if j ∈ J then 1 else 0 := by
  have key : ∑ j ∈ J, b j = ∑ j ∈ J, (a j + 1) := by rw [hs, sum_add_distrib]; simp
  funext j
  by_cases hj : j ∈ J
  · simp only [hj, ↓reduceIte]
    exact (sum_eq_sum_iff_of_le fun j _ => (h j).2).1 key j hj
  · simp only [hj, ↓reduceIte, add_zero]
    exact (hJ j hj).symm

/-- A step of total size one over `J` raises a single coordinate of `J`. -/
private lemma StepLE.exists_eq_add_single {a b : ℕ → ℤ} {J : Finset ℕ} (h : StepLE a b)
    (hJ : ∀ j ∉ J, a j = b j) (hs : ∑ j ∈ J, b j = ∑ j ∈ J, a j + 1) :
    ∃ j ∈ J, ∀ i, b i = a i + if i = j then 1 else 0 := by
  have hs' : ∑ j ∈ J, (b j - a j) = 1 := by rw [sum_sub_distrib]; omega
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ J, b j - a j ≠ 0 := by
    by_contra! h0
    rw [sum_eq_zero h0] at hs'
    exact zero_ne_one hs'
  have hrest : ∑ i ∈ J.erase j, (b i - a i) = 0 := by
    rw [← add_sum_erase J _ hj] at hs'
    have := (h j).2
    have := (h j).1
    have : 0 ≤ ∑ i ∈ J.erase j, (b i - a i) := sum_nonneg fun i _ => sub_nonneg.2 (h i).1
    omega
  have hrest' := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (h i).1).1 hrest
  refine ⟨j, hj, fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    have := (h i).2
    have := (h i).1
    simp only [↓reduceIte]
    omega
  · simp only [hij, ↓reduceIte, add_zero]
    by_cases hi : i ∈ J
    · have := hrest' i (mem_erase.2 ⟨hij, hi⟩)
      omega
    · exact (hJ i hi).symm

/-- The sum over `J` of a step counts the coordinates of `J` that it raises. -/
private lemma StepLE.sum_sub_eq_card {a b : ℕ → ℤ} (h : StepLE a b) (J : Finset ℕ) :
    ∑ j ∈ J, b j - ∑ j ∈ J, a j = #{j ∈ J | b j = a j + 1} := by
  rw [← sum_sub_distrib, natCast_card_filter]
  refine sum_congr rfl fun j _ => ?_
  have := h j
  split_ifs <;> omega

/-- **A counting bound for chains.** A finite set of pairwise near vectors, any two distinct
comparable members of which differ in a coordinate of `J'`, has at most `#J' + 1` elements. -/
private lemma card_le_of_near {S : Finset (ℕ → ℤ)} {J' : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, Near a b)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → StepLE a b → ∃ j ∈ J', a j ≠ b j) :
    #S ≤ #J' + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set f : (ℕ → ℤ) → ℤ := fun a => ∑ j ∈ J', a j
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image S f hne
  -- `f` strictly increases along distinct comparable members
  have hlt : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → StepLE a b → f a < f b := by
    intro a ha b hb hab h
    obtain ⟨j, hj, hne⟩ := hsep a ha b hb hab h
    exact sum_lt_sum (fun i _ => (h i).1) ⟨j, hj, lt_of_le_of_ne (h j).1 hne⟩
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    by_contra hne
    rcases hS a ha b hb with h | h
    · exact (hlt a ha b hb hne h).ne hab
    · exact (hlt b hb a ha (Ne.symm hne) h).ne hab.symm
  have hmaps : Set.MapsTo f S (Icc (f a₀) (f a₀ + #J')) := by
    intro b hb
    refine mem_Icc.2 ⟨hmin b hb, ?_⟩
    rcases hS a₀ ha₀ b hb with h | h
    · exact (h.sum_le J').2
    · exact (h.sum_le J').1.trans (le_add_of_nonneg_right (by omega))
  have := card_le_card_of_injOn f hmaps hinj
  rw [Int.card_Icc] at this
  omega

/-- `w` extends the set `C` of pairwise near vectors by one point: it agrees with the members of
`C` off `J`, is not a member, and is near every member. -/
private def IsExtension (J : Finset ℕ) (C : Finset (ℕ → ℤ)) (w : ℕ → ℤ) : Prop :=
  (∀ c ∈ C, ∀ j ∉ J, w j = c j) ∧ w ∉ C ∧ ∀ c ∈ C, Near w c

private lemma IsExtension.sum_ne {J : Finset ℕ} {C : Finset (ℕ → ℤ)} {w : ℕ → ℤ}
    (hw : IsExtension J C w) {c : ℕ → ℤ} (hc : c ∈ C) : ∑ j ∈ J, w j ≠ ∑ j ∈ J, c j :=
  fun h => hw.2.1 ((hw.2.2 c hc).eq_of_sum_eq (hw.1 c hc) h ▸ hc)

private lemma IsExtension.sum_bounds {J : Finset ℕ} {C : Finset (ℕ → ℤ)} {w : ℕ → ℤ}
    (hw : IsExtension J C w) {lo hi : ℕ → ℤ} (hlo : lo ∈ C) (hhi : hi ∈ C) :
    ∑ j ∈ J, hi j ≤ ∑ j ∈ J, w j + #J ∧ ∑ j ∈ J, w j ≤ ∑ j ∈ J, lo j + #J := by
  have h0 : (0 : ℤ) ≤ #J := by omega
  constructor
  · rcases hw.2.2 hi hhi with h | h
    · exact (h.sum_le J).2
    · exact (h.sum_le J).1.trans (le_add_of_nonneg_right h0)
  · rcases hw.2.2 lo hlo with h | h
    · exact (h.sum_le J).1.trans (le_add_of_nonneg_right h0)
    · exact (h.sum_le J).2

private lemma sum_add_indicator (a : ℕ → ℤ) (J : Finset ℕ) :
    ∑ j ∈ J, (a j + if j ∈ J then 1 else 0) = ∑ j ∈ J, a j + #J := by
  rw [sum_add_distrib, sum_ite_mem, inter_self]
  simp

private lemma sum_add_single (a : ℕ → ℤ) {J : Finset ℕ} {i : ℕ} (hi : i ∈ J) :
    ∑ j ∈ J, (a j + if j = i then 1 else 0) = ∑ j ∈ J, a j + 1 := by
  rw [sum_add_distrib, sum_ite_eq' J i]
  simp [hi]

/-- The extensions of a chain whose sums over `J` fill an interval: the vectors one step above
its top and one step below its bottom. -/
private lemma isExtension_iff_of_sum_eq_card_sub_one {J : Finset ℕ} {C : Finset (ℕ → ℤ)}
    {lo hi : ℕ → ℤ} (hJ : J.Nonempty) (hagree : ∀ a ∈ C, ∀ b ∈ C, ∀ j ∉ J, a j = b j)
    (hlomem : lo ∈ C) (hhimem : hi ∈ C) (hlo : ∀ c ∈ C, StepLE lo c)
    (hhi : ∀ c ∈ C, StepLE c hi) (hs : ∑ j ∈ J, hi j + 1 = ∑ j ∈ J, lo j + #J)
    (hfull : ∀ v, ∑ j ∈ J, lo j ≤ v → v ≤ ∑ j ∈ J, hi j → ∃ c ∈ C, ∑ j ∈ J, c j = v)
    (w : ℕ → ℤ) :
    IsExtension J C w ↔ w = (fun j => lo j + if j ∈ J then 1 else 0) ∨
      w = (fun j => hi j - if j ∈ J then 1 else 0) := by
  have hJ1 : (1 : ℤ) ≤ #J := by have := hJ.card_pos; omega
  constructor
  · intro hw
    have hb := hw.sum_bounds hlomem hhimem
    have hout : ∑ j ∈ J, w j < ∑ j ∈ J, lo j ∨ ∑ j ∈ J, hi j < ∑ j ∈ J, w j := by
      by_contra! h
      obtain ⟨c, hc, hcw⟩ := hfull _ h.1 h.2
      exact hw.sum_ne hc hcw.symm
    rcases hout with h | h
    · -- `w` lies one step below the bottom
      right
      have hstep : StepLE w hi := .of_near_of_sum_lt (J := J) (hw.2.2 hi hhimem) (by omega)
      have := hstep.eq_add_of_sum_eq (fun j hj => hw.1 hi hhimem j hj) (by omega)
      funext j
      rw [this]
      ring
    · -- `w` lies one step above the top
      left
      exact (StepLE.of_near_of_sum_lt (J := J) (hw.2.2 lo hlomem).symm (by omega)).eq_add_of_sum_eq
        (fun j hj => (hw.1 lo hlomem j hj).symm) (by omega)
  · rintro (rfl | rfl)
    · refine ⟨fun c hc j hj => ?_, fun hmem => ?_, fun c hc => .inr fun j => ?_⟩
      · simp [hj, hagree lo hlomem c hc j hj]
      · have := ((hhi _ hmem).sum_le J).1
        rw [sum_add_indicator] at this
        omega
      · have := hlo c hc j
        by_cases hj : j ∈ J
        · simp only [hj, ↓reduceIte]; omega
        · simp only [hj, ↓reduceIte, add_zero, hagree lo hlomem c hc j hj]; omega
    · refine ⟨fun c hc j hj => ?_, fun hmem => ?_, fun c hc => .inl fun j => ?_⟩
      · simp [hj, hagree hi hhimem c hc j hj]
      · have := ((hlo _ hmem).sum_le J).1
        have h2 := sum_add_indicator (fun j => hi j - if j ∈ J then 1 else 0) J
        simp only [sub_add_cancel] at h2
        omega
      · have := hhi c hc j
        by_cases hj : j ∈ J
        · simp only [hj, ↓reduceIte]; omega
        · simp only [hj, ↓reduceIte, sub_zero, hagree hi hhimem c hc j hj]; omega

/-- The two extensions of a chain whose sums over `J` fill an interval, and their sum. -/
private lemma exists_isExtension_iff_of_sum_eq_card_sub_one {J : Finset ℕ}
    {C : Finset (ℕ → ℤ)} {lo hi : ℕ → ℤ} (hJ : J.Nonempty)
    (hagree : ∀ a ∈ C, ∀ b ∈ C, ∀ j ∉ J, a j = b j) (hlomem : lo ∈ C) (hhimem : hi ∈ C)
    (hlo : ∀ c ∈ C, StepLE lo c) (hhi : ∀ c ∈ C, StepLE c hi)
    (hs : ∑ j ∈ J, hi j + 1 = ∑ j ∈ J, lo j + #J)
    (hfull : ∀ v, ∑ j ∈ J, lo j ≤ v → v ≤ ∑ j ∈ J, hi j → ∃ c ∈ C, ∑ j ∈ J, c j = v) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ (∀ w, IsExtension J C w ↔ w = w₁ ∨ w = w₂) ∧ w₁ + w₂ = lo + hi := by
  refine ⟨_, _, fun h => ?_, isExtension_iff_of_sum_eq_card_sub_one hJ hagree hlomem hhimem
    hlo hhi hs hfull, ?_⟩
  · obtain ⟨j, hj⟩ := hJ
    have h1 := congrFun h j
    have h2 := (hlo hi hhimem j).2
    simp only [hj, ↓reduceIte] at h1
    omega
  · funext j
    simp only [Pi.add_apply]
    ring

/-- A step of total size two over `J` raises two coordinates of `J`. -/
private lemma StepLE.exists_eq_add_two {a b : ℕ → ℤ} {J : Finset ℕ} (h : StepLE a b)
    (hJ : ∀ j ∉ J, a j = b j) (hs : ∑ j ∈ J, b j = ∑ j ∈ J, a j + 2) :
    ∃ j₁ ∈ J, ∃ j₂ ∈ J, j₁ ≠ j₂ ∧
      ∀ i, b i = a i + (if i = j₁ then 1 else 0) + (if i = j₂ then 1 else 0) := by
  have hD : #{j ∈ J | b j = a j + 1} = 2 := by
    have := h.sum_sub_eq_card J
    omega
  obtain ⟨j₁, j₂, hj₁₂, hD'⟩ := card_eq_two.1 hD
  have hmemD (i : ℕ) : (i ∈ J ∧ b i = a i + 1) ↔ i = j₁ ∨ i = j₂ := by
    have h := congrArg (fun t : Finset ℕ => i ∈ t) hD'
    simp only [mem_filter, mem_insert, mem_singleton, eq_iff_iff] at h
    exact h
  have hj₁ := (hmemD j₁).2 (.inl rfl)
  have hj₂ := (hmemD j₂).2 (.inr rfl)
  refine ⟨j₁, hj₁.1, j₂, hj₂.1, hj₁₂, fun i => ?_⟩
  have := h i
  by_cases hi : i = j₁ ∨ i = j₂
  · rcases hi with rfl | rfl
    · simp [hj₁₂, hj₁.2]
    · simp [hj₁₂.symm, hj₂.2]
  · have hi' := (hmemD i).not.2 hi
    push Not at hi
    simp only [hi.1, hi.2, ↓reduceIte, add_zero]
    by_cases hiJ : i ∈ J
    · have : b i ≠ a i + 1 := fun h => hi' ⟨hiJ, h⟩
      omega
    · exact (hJ i hiJ).symm

/-- In a chain whose sums over `J` miss the value `v`, raising the member `a` of sum `v - 1` at a
coordinate where the member `b` of sum `v + 1` exceeds it gives an extension. -/
private lemma isExtension_add_single {J : Finset ℕ} {C : Finset (ℕ → ℤ)} {lo hi a b : ℕ → ℤ}
    {v : ℤ} (hagree : ∀ a ∈ C, ∀ b ∈ C, ∀ j ∉ J, a j = b j)
    (hnear : ∀ a ∈ C, ∀ b ∈ C, Near a b) (hlo : ∀ c ∈ C, StepLE lo c)
    (hhi : ∀ c ∈ C, StepLE c hi) (hlohi : ∀ i, hi i ≤ lo i + 1)
    (hv : ∀ c ∈ C, ∑ j ∈ J, c j ≠ v) (ha : a ∈ C) (hsa : ∑ j ∈ J, a j = v - 1) (hb : b ∈ C)
    (hsb : ∑ j ∈ J, b j = v + 1) {j : ℕ} (hj : j ∈ J) (hjb : a j + 1 ≤ b j) :
    IsExtension J C fun i => a i + if i = j then 1 else 0 := by
  have hab : StepLE a b := .of_near_of_sum_lt (J := J) (hnear a ha b hb) (by omega)
  set e : ℕ → ℤ := fun i => a i + if i = j then 1 else 0 with he
  have hle (i : ℕ) : a i ≤ e i ∧ e i ≤ b i := by
    have := hab i
    simp only [he]
    split_ifs with hij
    · subst hij
      omega
    · omega
  have hsum : ∑ i ∈ J, e i = v := by rw [he, sum_add_single a hj]; omega
  refine ⟨fun c hc i hi => ?_, fun hmem => hv _ hmem hsum, fun c hc => ?_⟩
  · have : i ≠ j := fun h => hi (h ▸ hj)
    simp [he, this, hagree a ha c hc i hi]
  · rcases lt_or_gt_of_ne (hv c hc) with h | h
    · have hca : StepLE c a := .of_near_of_sum_le (hnear c hc a ha)
        (fun i hi => hagree c hc a ha i hi) (by omega)
      refine .inr fun i => ⟨(hca i).1.trans (hle i).1, ?_⟩
      have := (hle i).2.trans (hhi b hb i).1
      have := (hlo c hc i).1
      have := hlohi i
      omega
    · have hbc : StepLE b c := .of_near_of_sum_le (hnear b hb c hc)
        (fun i hi => hagree b hb c hc i hi) (by omega)
      refine .inl fun i => ⟨(hle i).2.trans (hbc i).1, ?_⟩
      have := (hhi c hc i).1
      have := hlohi i
      have := (hle i).1
      have := (hlo a ha i).1
      omega

/-- The extensions of a chain whose sums over `J` miss one value `v` strictly inside their range:
the two vectors between the members with sums `v - 1` and `v + 1`. -/
private lemma exists_isExtension_iff_of_sum_eq_card {J : Finset ℕ} {C : Finset (ℕ → ℤ)}
    {lo hi a b : ℕ → ℤ} {v : ℤ} (hagree : ∀ a ∈ C, ∀ b ∈ C, ∀ j ∉ J, a j = b j)
    (hnear : ∀ a ∈ C, ∀ b ∈ C, Near a b)
    (hlomem : lo ∈ C) (hhimem : hi ∈ C) (hlo : ∀ c ∈ C, StepLE lo c)
    (hhi : ∀ c ∈ C, StepLE c hi) (hs : ∑ j ∈ J, hi j = ∑ j ∈ J, lo j + #J)
    (hv : ∀ c ∈ C, ∑ j ∈ J, c j ≠ v)
    (hrest : ∀ u, ∑ j ∈ J, lo j ≤ u → u ≤ ∑ j ∈ J, hi j → u ≠ v → ∃ c ∈ C, ∑ j ∈ J, c j = u)
    (ha : a ∈ C) (hsa : ∑ j ∈ J, a j = v - 1) (hb : b ∈ C) (hsb : ∑ j ∈ J, b j = v + 1) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ (∀ w, IsExtension J C w ↔ w = w₁ ∨ w = w₂) ∧ w₁ + w₂ = a + b := by
  have hab : StepLE a b := .of_near_of_sum_lt (J := J) (hnear a ha b hb) (by omega)
  obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂, hbi⟩ :=
    hab.exists_eq_add_two (fun i hi => hagree a ha b hb i hi) (by omega)
  have hext (j : ℕ) (hj : j ∈ J) (hjb : a j + 1 ≤ b j) :=
    isExtension_add_single hagree hnear hlo hhi (fun i => (hlo hi hhimem i).2) hv ha hsa hb hsb
      hj hjb
  refine ⟨fun i => a i + if i = j₁ then 1 else 0, fun i => a i + if i = j₂ then 1 else 0,
    fun h => ?_, fun w => ⟨fun hw => ?_, ?_⟩, ?_⟩
  · have := congrFun h j₁
    simp [hj₁₂] at this
  · -- an extension has sum `v`, so it lies one step above `a` and below `b`
    have hbd := hw.sum_bounds hlomem hhimem
    have hwv : ∑ i ∈ J, w i = v := by
      by_contra hne
      obtain ⟨c, hc, hcw⟩ := hrest _ (by omega) (by omega) hne
      exact hw.sum_ne hc hcw.symm
    have haw : StepLE a w := .of_near_of_sum_lt (J := J) (hw.2.2 a ha).symm (by omega)
    have hwb : StepLE w b := .of_near_of_sum_lt (J := J) (hw.2.2 b hb) (by omega)
    obtain ⟨j, -, hwj⟩ := haw.exists_eq_add_single (fun i hi => (hw.1 a ha i hi).symm)
      (by omega)
    have h1 := (hwb j).1
    rw [hwj j, hbi j] at h1
    by_cases h₁ : j = j₁
    · subst h₁
      exact .inl (funext hwj)
    · by_cases h₂ : j = j₂
      · subst h₂
        exact .inr (funext hwj)
      · simp [h₁, h₂] at h1
  · rintro (rfl | rfl)
    · exact hext j₁ hj₁ (by rw [hbi]; simp [hj₁₂])
    · exact hext j₂ hj₂ (by rw [hbi]; simp [hj₁₂.symm])
  · funext i
    simp only [Pi.add_apply, hbi i]
    ring

/-- **Extensions of a chain.** Let `C` be a set of `#J` pairwise near vectors which agree off a
nonempty finite set `J`. Exactly two vectors extend `C` by one point, and their sum is the sum
of two members of `C`. -/
private lemma exists_isExtension_iff {J : Finset ℕ} {C : Finset (ℕ → ℤ)} (hJ : J.Nonempty)
    (hC : #C = #J) (hagree : ∀ a ∈ C, ∀ b ∈ C, ∀ j ∉ J, a j = b j)
    (hnear : ∀ a ∈ C, ∀ b ∈ C, Near a b) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ (∀ w, IsExtension J C w ↔ w = w₁ ∨ w = w₂) ∧
      ∃ c₁ ∈ C, ∃ c₂ ∈ C, w₁ + w₂ = c₁ + c₂ := by
  have hCne : C.Nonempty := card_pos.1 (hC ▸ hJ.card_pos)
  set s : (ℕ → ℤ) → ℤ := fun a => ∑ j ∈ J, a j
  obtain ⟨lo, hlomem, hlomin⟩ := exists_min_image C s hCne
  obtain ⟨hi, hhimem, hhimax⟩ := exists_max_image C s hCne
  have hlo : ∀ c ∈ C, StepLE lo c := fun c hc =>
    .of_near_of_sum_le (hnear lo hlomem c hc) (hagree lo hlomem c hc) (hlomin c hc)
  have hhi : ∀ c ∈ C, StepLE c hi := fun c hc =>
    .of_near_of_sum_le (hnear c hc hi hhimem) (hagree c hc hi hhimem) (hhimax c hc)
  -- the sums of the members are distinct values in `[s lo, s hi]`
  have hinj : Set.InjOn s C := fun a ha b hb h =>
    (hnear a ha b hb).eq_of_sum_eq (hagree a ha b hb) h
  have hsub : C.image s ⊆ Icc (s lo) (s hi) := fun u hu => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
    exact mem_Icc.2 ⟨hlomin c hc, hhimax c hc⟩
  have hcardT : #(C.image s) = #J := (card_image_of_injOn hinj).trans hC
  have hcardI : #(Icc (s lo) (s hi)) = (s hi + 1 - s lo).toNat := Int.card_Icc _ _
  have hlohi : s hi ≤ s lo + #J := ((hlo hi hhimem).sum_le J).2
  have hle := card_le_card hsub
  have hlohi' : s lo ≤ s hi := hlomin hi hhimem
  have hmemT (u : ℤ) (hu : u ∈ C.image s) : ∃ c ∈ C, ∑ j ∈ J, c j = u := by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
    exact ⟨c, hc, rfl⟩
  rcases (show s hi + 1 = s lo + #J ∨ s hi = s lo + #J by omega) with hcase | hcase
  · -- the sums fill `[s lo, s hi]`: the extensions lie above the top and below the bottom
    have hT : C.image s = Icc (s lo) (s hi) := eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨w₁, w₂, hne, hiff, hsum⟩ := exists_isExtension_iff_of_sum_eq_card_sub_one hJ hagree
      hlomem hhimem hlo hhi hcase fun v h1 h2 => hmemT v (hT ▸ mem_Icc.2 ⟨h1, h2⟩)
    exact ⟨w₁, w₂, hne, hiff, lo, hlomem, hi, hhimem, hsum⟩
  · -- the sums miss one value `v` strictly between `s lo` and `s hi`
    obtain ⟨v, hvI, hvT⟩ := exists_mem_notMem_of_card_lt_card
      (s := C.image s) (t := Icc (s lo) (s hi)) (by omega)
    have hT : C.image s = (Icc (s lo) (s hi)).erase v :=
      eq_of_subset_of_card_le (fun u hu => mem_erase.2 ⟨fun h => hvT (h ▸ hu), hsub hu⟩)
        (by rw [card_erase_of_mem hvI]; omega)
    have hv : ∀ c ∈ C, ∑ j ∈ J, c j ≠ v := fun c hc h => hvT (h ▸ mem_image_of_mem s hc)
    have hrest (u : ℤ) (h1 : s lo ≤ u) (h2 : u ≤ s hi) (h3 : u ≠ v) :
        ∃ c ∈ C, ∑ j ∈ J, c j = u :=
      hmemT u (hT ▸ mem_erase.2 ⟨h3, mem_Icc.2 ⟨h1, h2⟩⟩)
    have hvI' := mem_Icc.1 hvI
    have hvlo : s lo ≠ v := hv lo hlomem
    have hvhi : s hi ≠ v := hv hi hhimem
    obtain ⟨a, ha, hsa⟩ := hrest (v - 1) (by omega) (by omega) (by omega)
    obtain ⟨b, hb, hsb⟩ := hrest (v + 1) (by omega) (by omega) (by omega)
    obtain ⟨w₁, w₂, hne, hiff, hsum⟩ := exists_isExtension_iff_of_sum_eq_card hagree hnear
      hlomem hhimem hlo hhi hcase hv hrest ha hsa hb hsb
    exact ⟨w₁, w₂, hne, hiff, a, ha, b, hb, hsum⟩

/-! ### Points of the lattice sphere and their partial sums -/

variable {n : ℕ}

/-- The partial sums of the absolute values of the coordinates: `absPrefix x j` is the sum of
`|x i|` over `i < j`. -/
private def absPrefix (x : Fin (n + 1) → ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin (n + 1), if (i : ℕ) < j then |x i| else 0

/-- The increments of `w`, the inverse of taking partial sums. -/
private def incr (w : ℕ → ℤ) (i : ℕ) : ℤ := w (i + 1) - w i

private lemma absPrefix_zero (x : Fin (n + 1) → ℤ) : absPrefix x 0 = 0 := by
  simp [absPrefix]

private lemma absPrefix_neg (x : Fin (n + 1) → ℤ) : absPrefix (-x) = absPrefix x := by
  funext j
  simp [absPrefix]

private lemma incr_absPrefix (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    incr (absPrefix x) i = |x i| := by
  rw [incr, absPrefix, absPrefix, ← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j _ hji
    have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
    split_ifs <;> first | rfl | omega
  · simp

/-- Past the support of `x`, the partial sums are the full sum. -/
private lemma absPrefix_of_le {x : Fin (n + 1) → ℤ} {k j : ℕ}
    (hx : ∀ i : Fin (n + 1), k ≤ i → x i = 0) (hj : k ≤ j) : absPrefix x j = ∑ i, |x i| := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [hx i (by omega), abs_zero]

private lemma incr_add (a b : ℕ → ℤ) (i : ℕ) : incr (a + b) i = incr a i + incr b i := by
  simp only [incr, Pi.add_apply]
  ring

private lemma Near.incr_le {a b : ℕ → ℤ} (h : Near a b) (i : ℕ) :
    incr a i ≤ incr b i + 1 ∧ incr b i ≤ incr a i + 1 := by
  simp only [incr]
  rcases h with h | h <;> have := h i <;> have := h (i + 1) <;> omega

/-- A vector with partial sums of the right shape is the vector of partial sums of `x` exactly
when its increments are the absolute values of the coordinates of `x`. -/
private lemma absPrefix_eq_iff {x : Fin (n + 1) → ℤ} {w : ℕ → ℤ} (h0 : w 0 = 0)
    (hlast : ∀ j, n + 1 ≤ j → w j = w (n + 1)) :
    absPrefix x = w ↔ ∀ i : Fin (n + 1), |x i| = incr w i := by
  refine ⟨fun h i => h ▸ (incr_absPrefix x i).symm, fun h => ?_⟩
  have hle : ∀ j ≤ n + 1, absPrefix x j = w j := by
    intro j hj
    induction j with
    | zero => rw [absPrefix_zero, h0]
    | succ j ih =>
      have := incr_absPrefix x ⟨j, by omega⟩
      have := h ⟨j, by omega⟩
      simp only [incr] at *
      have := ih (by omega)
      omega
  funext j
  by_cases hj : j ≤ n + 1
  · exact hle j hj
  · rw [hlast j (by omega), ← hle (n + 1) le_rfl,
      absPrefix_of_le (k := n + 1) (fun i hi => by omega) (by omega),
      absPrefix_of_le (k := n + 1) (fun i hi => by omega) le_rfl]

/-- Two points are adjacent when they lie in a common closed orthant and their vectors of
partial sums are near. -/
private def Adj (x y : Fin (n + 1) → ℤ) : Prop :=
  (∀ i, 0 ≤ x i * y i) ∧ Near (absPrefix x) (absPrefix y)

private lemma Adj.refl (x : Fin (n + 1) → ℤ) : Adj x x :=
  ⟨fun i => mul_self_nonneg (x i), .refl _⟩

private lemma Adj.symm {x y : Fin (n + 1) → ℤ} (h : Adj x y) : Adj y x :=
  ⟨fun i => mul_comm (x i) (y i) ▸ h.1 i, h.2.symm⟩

private lemma Adj.neg {x y : Fin (n + 1) → ℤ} (h : Adj x y) : Adj (-x) (-y) :=
  ⟨fun i => by simpa using h.1 i, by simpa [absPrefix_neg] using h.2⟩

private lemma eq_of_mul_nonneg_of_abs_eq {a b : ℤ} (h : 0 ≤ a * b) (habs : |a| = |b|) : a = b := by
  rcases abs_eq_abs.1 habs with h' | h'
  · exact h'
  · subst h'
    have : b = 0 := by nlinarith
    rw [this, neg_zero]

/-- Adjacent points with the same partial sums are equal. -/
private lemma Adj.eq_of_absPrefix_eq {x y : Fin (n + 1) → ℤ} (h : Adj x y)
    (hxy : absPrefix x = absPrefix y) : x = y := by
  funext i
  refine eq_of_mul_nonneg_of_abs_eq (h.1 i) ?_
  rw [← incr_absPrefix, ← incr_absPrefix, hxy]

/-- Adjacent points differ by at most one in every coordinate. -/
private lemma Adj.abs_sub_le {x y : Fin (n + 1) → ℤ} (h : Adj x y) (i : Fin (n + 1)) :
    |x i - y i| ≤ 1 := by
  have hb := h.2.incr_le i
  rw [incr_absPrefix, incr_absPrefix] at hb
  have hxy := h.1 i
  rw [abs_le]
  rcases le_total 0 (x i) with hx | hx <;> rcases le_total 0 (y i) with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hb; omega
  · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) hxy) with h0 | h0
    · rw [h0, abs_zero, abs_of_nonpos hy] at hb; omega
    · rw [h0, abs_zero, abs_of_nonneg hx] at hb; omega
  · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) hxy) with h0 | h0
    · rw [h0, abs_zero, abs_of_nonneg hy] at hb; omega
    · rw [h0, abs_zero, abs_of_nonpos hx] at hb; omega
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hb; omega

/-! ### The hemispheres of the flag -/

/-- The points of the `k`-th hemisphere of the lattice sphere of radius `m` in `ℤⁿ⁺¹`: the sum
of the absolute values is `m`, the coordinates beyond `k` vanish and the coordinate `k` is
nonnegative. -/
private def InHemi (m k : ℕ) (x : Fin (n + 1) → ℤ) : Prop :=
  ∑ i, |x i| = m ∧ (∀ i : Fin (n + 1), k < i → x i = 0) ∧ ∀ i : Fin (n + 1), (i : ℕ) = k → 0 ≤ x i

private lemma InHemi.absPrefix_of_lt {m k : ℕ} {x : Fin (n + 1) → ℤ} (hx : InHemi m k x)
    {j : ℕ} (hj : k < j) : absPrefix x j = m := by
  rw [absPrefix_of_le (k := k + 1) (fun i hi => hx.2.1 i (by omega)) hj, hx.1]

/-- The partial sums of two points of the `k`-th hemisphere agree off the coordinates
`1, …, k`. -/
private lemma InHemi.absPrefix_eq {m k : ℕ} {x y : Fin (n + 1) → ℤ} (hx : InHemi m k x)
    (hy : InHemi m k y) {j : ℕ} (hj : j ∉ Icc 1 k) : absPrefix x j = absPrefix y j := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with hj | hj
  · obtain rfl : j = 0 := by omega
    rw [absPrefix_zero, absPrefix_zero]
  · rw [hx.absPrefix_of_lt hj, hy.absPrefix_of_lt hj]

private lemma InHemi.abs_apply_le {m k : ℕ} {x : Fin (n + 1) → ℤ} (hx : InHemi m k x)
    (i : Fin (n + 1)) : |x i| ≤ m :=
  hx.1 ▸ single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)

private lemma InHemi.succ {m k : ℕ} {x : Fin (n + 1) → ℤ} (hx : InHemi m k x) :
    InHemi m (k + 1) x ∧ InHemi m (k + 1) (-x) := by
  have h0 (i : Fin (n + 1)) (hi : k < i) : x i = 0 := hx.2.1 i hi
  refine ⟨⟨hx.1, fun i hi => h0 i (by omega), fun i hi => (h0 i (by omega)).symm ▸ le_rfl⟩,
    ⟨by simpa using hx.1, fun i hi => by simp [h0 i (by omega)],
      fun i hi => by simp [h0 i (by omega)]⟩⟩

/-- The box of integer points with coordinates in `[-m, m]`, which contains the lattice sphere
of radius `m`. -/
private def box (n m : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(m : ℤ)) m

private lemma InHemi.mem_box {m k : ℕ} {x : Fin (n + 1) → ℤ} (hx : InHemi m k x) :
    x ∈ box n m :=
  Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (hx.abs_apply_le i))

/-- The `k`-th hemisphere of the flag: the sets of pairwise adjacent points of `InHemi m k`. -/
private noncomputable def hemi (n m k : ℕ) : Finset (Finset (Fin (n + 1) → ℤ)) :=
  haveI := Classical.decPred fun s : Finset (Fin (n + 1) → ℤ) =>
    (∀ x ∈ s, InHemi m k x) ∧ ∀ x ∈ s, ∀ y ∈ s, Adj x y
  {s ∈ (box n m).powerset | (∀ x ∈ s, InHemi m k x) ∧ ∀ x ∈ s, ∀ y ∈ s, Adj x y}

private lemma mem_hemi {m k : ℕ} {s : Finset (Fin (n + 1) → ℤ)} :
    s ∈ hemi n m k ↔ (∀ x ∈ s, InHemi m k x) ∧ ∀ x ∈ s, ∀ y ∈ s, Adj x y := by
  simp only [hemi, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨fun x hx => (h.1 x hx).mem_box, h⟩⟩

private lemma erase_mem_hemi {m k : ℕ} {s : Finset (Fin (n + 1) → ℤ)} (hs : s ∈ hemi n m k)
    (v : Fin (n + 1) → ℤ) : s.erase v ∈ hemi n m k := by
  rw [mem_hemi] at hs ⊢
  exact ⟨fun x hx => hs.1 x (mem_of_mem_erase hx),
    fun x hx y hy => hs.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩

private lemma mem_hemi_succ {m k : ℕ} {s : Finset (Fin (n + 1) → ℤ)} (hs : s ∈ hemi n m k) :
    s ∈ hemi n m (k + 1) ∧ s.image (-·) ∈ hemi n m (k + 1) := by
  rw [mem_hemi] at hs
  refine ⟨mem_hemi.2 ⟨fun x hx => (hs.1 x hx).succ.1, hs.2⟩, mem_hemi.2 ⟨?_, ?_⟩⟩
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ x hx rfl
    exact (hs.1 x hx).succ.2
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ x hx rfl _ y hy rfl
    exact (hs.2 x hx y hy).neg

/-- The `0`-th hemisphere has a single point, `m • e₀`. -/
private lemma card_hemi_zero {m : ℕ} : #{s ∈ hemi n m 0 | #s = 1} = 1 := by
  set p : Fin (n + 1) → ℤ := Pi.single 0 (m : ℤ)
  have hp : ∀ x, InHemi m 0 x ↔ x = p := by
    intro x
    constructor
    · rintro ⟨hsum, hx, hx0⟩
      have h0 : x 0 = m := by
        rw [Fin.sum_univ_succ, sum_eq_zero fun i _ => by rw [hx i.succ (by simp), abs_zero],
          add_zero] at hsum
        rw [← hsum, abs_of_nonneg (hx0 0 rfl)]
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp [p, h0]
      · simp [p, hx j.succ (by simp)]
    · rintro rfl
      refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
      · rw [Fin.sum_univ_succ]
        simp [p]
      · simp [p, Fin.ext_iff, show (i : ℕ) ≠ 0 by omega]
      · rw [show i = 0 from Fin.ext hi]
        simp [p]
  rw [card_eq_one]
  refine ⟨{p}, eq_singleton_iff_unique_mem.2 ⟨?_, fun s hs => ?_⟩⟩
  · rw [mem_filter, mem_hemi]
    simp only [mem_singleton, forall_eq, card_singleton, and_true]
    exact ⟨(hp p).2 rfl, Adj.refl p⟩
  · rw [mem_filter, mem_hemi] at hs
    obtain ⟨x, rfl⟩ := card_eq_one.1 hs.2
    rw [(hp x).1 (hs.1.1 x (mem_singleton_self x))]

/-- No `d`-simplex of the `d`-th hemisphere has its antipode in the `d`-th hemisphere: it would
lie in the coordinates below `d`, where a chain has at most `d` points. -/
private lemma image_neg_notMem_hemi {m d : ℕ} (hm : 0 < m) {s : Finset (Fin (n + 1) → ℤ)}
    (hs : s ∈ hemi n m d) (hcard : #s = d + 1) : s.image (-·) ∉ hemi n m d := by
  classical
  intro hneg
  rw [mem_hemi] at hs hneg
  -- every point of `s` vanishes at the coordinates `i ≥ d`
  have hzero (x : Fin (n + 1) → ℤ) (hx : x ∈ s) (i : Fin (n + 1)) (hi : d ≤ i) : x i = 0 := by
    rcases hi.lt_or_eq with hi | hi
    · exact (hs.1 x hx).2.1 i hi
    · have h1 := (hs.1 x hx).2.2 i hi.symm
      have h2 := (hneg.1 (-x) (mem_image_of_mem _ hx)).2.2 i hi.symm
      simp only [Pi.neg_apply, Left.nonneg_neg_iff] at h2
      omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- for `d = 0` the only candidate is the origin, which is not on the sphere
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #s)
    have := (hs.1 x hx).1
    rw [sum_eq_zero fun i _ => by rw [hzero x hx i (Nat.zero_le _), abs_zero]] at this
    omega
  · have hS : #(s.image absPrefix) = d + 1 := by
      rw [card_image_of_injOn fun x hx y hy h => (hs.2 x hx y hy).eq_of_absPrefix_eq h, hcard]
    have := card_le_of_near (S := s.image absPrefix) (J' := Icc 1 (d - 1)) ?_ ?_
    · rw [hS, Nat.card_Icc] at this
      omega
    · simp only [mem_image, forall_exists_index, and_imp]
      rintro _ x hx rfl _ y hy rfl
      exact (hs.2 x hx y hy).2
    · simp only [mem_image, forall_exists_index, and_imp]
      rintro _ x hx rfl _ y hy rfl hne -
      by_contra! h
      refine hne (funext fun j => ?_)
      by_cases hj : j ∈ Icc 1 (d - 1)
      · exact h j hj
      · rw [mem_Icc, not_and_or, not_le, not_le] at hj
        rcases hj with hj | hj
        · obtain rfl : j = 0 := by omega
          rw [absPrefix_zero, absPrefix_zero]
        · rw [absPrefix_of_le (k := d) (hzero x hx) (by omega),
            absPrefix_of_le (k := d) (hzero y hy) (by omega), (hs.1 x hx).1, (hs.1 y hy).1]

/-! ### The incidence count -/

/-- The simplices of the `k`-th hemisphere with one more point than `ρ` and containing it are
the sets `insert p ρ`, for the points `p` of the hemisphere outside `ρ` adjacent to all of `ρ`. -/
private lemma card_supset_eq {m k : ℕ} {ρ : Finset (Fin (n + 1) → ℤ)} (hρ : ρ ∈ hemi n m k)
    {P : Finset (Fin (n + 1) → ℤ)}
    (hP : ∀ p, p ∈ P ↔ InHemi m k p ∧ p ∉ ρ ∧ ∀ q ∈ ρ, Adj p q) :
    #{τ ∈ hemi n m k | #τ = #ρ + 1 ∧ ρ ⊆ τ} = #P := by
  rw [mem_hemi] at hρ
  have himage : {τ ∈ hemi n m k | #τ = #ρ + 1 ∧ ρ ⊆ τ} = P.image (insert · ρ) := by
    ext τ
    rw [mem_filter, mem_image, mem_hemi]
    constructor
    · rintro ⟨hτ, hcard, hsub⟩
      obtain ⟨p, hpρ, rfl⟩ := exists_eq_insert_iff.2 ⟨hsub, hcard.symm⟩
      exact ⟨p, (hP p).2 ⟨hτ.1 p (mem_insert_self p ρ), hpρ,
        fun q hq => hτ.2 p (mem_insert_self p ρ) q (mem_insert_of_mem hq)⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hpk, hpρ, hadj⟩ := (hP p).1 hp
      refine ⟨⟨fun x hx => ?_, fun x hx y hy => ?_⟩, card_insert_of_notMem hpρ,
        subset_insert p ρ⟩
      · rcases mem_insert.1 hx with rfl | hx
        · exact hpk
        · exact hρ.1 x hx
      · rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
        · exact .refl _
        · exact hadj y hy'
        · exact (hadj x hx').symm
        · exact hρ.2 x hx' y hy'
  rw [himage, card_image_of_injOn]
  intro p hp p' _ h
  have hpρ := ((hP p).1 hp).2.1
  have h' : insert p ρ = insert p' ρ := h
  have : p ∈ insert p' ρ := h' ▸ mem_insert_self p ρ
  exact (mem_insert.1 this).resolve_right hpρ

/-- The possible values at the coordinate `i` of a point with `|x i| = h` which lies in a common
closed orthant with every point of `ρ` and is nonnegative at the coordinate `k`. -/
private def choices (ρ : Finset (Fin (n + 1) → ℤ)) (k : ℕ) (h : ℤ) (i : Fin (n + 1)) :
    Finset ℤ :=
  ({h, -h} : Finset ℤ).filter fun t => |t| = h ∧ (∀ q ∈ ρ, 0 ≤ t * q i) ∧ ((i : ℕ) = k → 0 ≤ t)

private lemma card_choices_zero (ρ : Finset (Fin (n + 1) → ℤ)) (k : ℕ) (i : Fin (n + 1)) :
    #(choices ρ k 0 i) = 1 := by
  simp [choices, filter_singleton]

private lemma card_choices_of_neg (ρ : Finset (Fin (n + 1) → ℤ)) (k : ℕ) {h : ℤ} (hh : h < 0)
    (i : Fin (n + 1)) : #(choices ρ k h i) = 0 := by
  rw [card_eq_zero, choices, filter_eq_empty_iff]
  intro t _ ht
  have := abs_nonneg t
  omega

/-- If some point of `ρ` is nonzero at `i`, the sign at `i` is forced. -/
private lemma card_choices_of_pos {m k : ℕ} {ρ : Finset (Fin (n + 1) → ℤ)} (hρ : ρ ∈ hemi n m k)
    {h : ℤ} (hh : 0 < h) {i : Fin (n + 1)} {q : Fin (n + 1) → ℤ} (hq : q ∈ ρ) (hqi : q i ≠ 0) :
    #(choices ρ k h i) = 1 := by
  rw [mem_hemi] at hρ
  have hsign (q' : Fin (n + 1) → ℤ) (hq' : q' ∈ ρ) : 0 ≤ q i * q' i := (hρ.2 q hq q' hq').1 i
  rcases lt_or_gt_of_ne hqi with hneg | hpos
  · refine card_eq_one.2 ⟨-h, eq_singleton_iff_unique_mem.2 ⟨?_, fun t ht => ?_⟩⟩
    · refine mem_filter.2 ⟨by simp, by rw [abs_neg, abs_of_pos hh], fun q' hq' => ?_,
        fun hik => ?_⟩
      · have := hsign q' hq'
        nlinarith
      · have := (hρ.1 q hq).2.2 i hik
        omega
    · obtain ⟨ht, -, ht', -⟩ := mem_filter.1 ht
      have := ht' q hq
      rcases mem_insert.1 ht with rfl | ht
      · nlinarith
      · exact mem_singleton.1 ht
  · refine card_eq_one.2 ⟨h, eq_singleton_iff_unique_mem.2 ⟨?_, fun t ht => ?_⟩⟩
    · refine mem_filter.2 ⟨by simp, abs_of_pos hh, fun q' hq' => ?_, fun _ => hh.le⟩
      have := hsign q' hq'
      nlinarith
    · obtain ⟨ht, -, ht', -⟩ := mem_filter.1 ht
      have := ht' q hq
      rcases mem_insert.1 ht with rfl | ht
      · rfl
      · rw [mem_singleton.1 ht] at this
        nlinarith

/-- If every point of `ρ` vanishes at `i`, both signs are allowed, except at the coordinate
`k`. -/
private lemma card_choices_one {ρ : Finset (Fin (n + 1) → ℤ)} {k : ℕ} {i : Fin (n + 1)}
    (hZ : ∀ q ∈ ρ, q i = 0) : #(choices ρ k 1 i) = if (i : ℕ) = k then 1 else 2 := by
  have hρ : ∀ t : ℤ, ∀ q ∈ ρ, 0 ≤ t * q i := fun t q hq => by rw [hZ q hq, mul_zero]
  have hfilt : choices ρ k 1 i = ({1, -1} : Finset ℤ).filter fun t => (i : ℕ) = k → 0 ≤ t := by
    refine filter_congr fun t ht => ⟨fun h => h.2.2, fun h => ⟨?_, hρ t, h⟩⟩
    rcases mem_insert.1 ht with rfl | ht
    · rfl
    · rw [mem_singleton.1 ht]
      rfl
  rw [hfilt]
  by_cases hik : (i : ℕ) = k <;> simp [hik, filter_insert, filter_singleton]

section Extension

variable [DecidableEq (ℕ → ℤ)] {m k : ℕ} {ρ : Finset (Fin (n + 1) → ℤ)} {w : ℕ → ℤ}

private lemma card_image_absPrefix (hρ : ρ ∈ hemi n m k) : #(ρ.image absPrefix) = #ρ :=
  card_image_of_injOn fun x hx y hy h => ((mem_hemi.1 hρ).2 x hx y hy).eq_of_absPrefix_eq h

private lemma absPrefix_agree (hρ : ρ ∈ hemi n m k) :
    ∀ a ∈ ρ.image absPrefix, ∀ b ∈ ρ.image absPrefix, ∀ j ∉ Icc 1 k, a j = b j := by
  simp only [mem_image, forall_exists_index, and_imp]
  rintro _ x hx rfl _ y hy rfl j hj
  exact ((mem_hemi.1 hρ).1 x hx).absPrefix_eq ((mem_hemi.1 hρ).1 y hy) hj

private lemma absPrefix_near (hρ : ρ ∈ hemi n m k) :
    ∀ a ∈ ρ.image absPrefix, ∀ b ∈ ρ.image absPrefix, Near a b := by
  simp only [mem_image, forall_exists_index, and_imp]
  rintro _ x hx rfl _ y hy rfl
  exact ((mem_hemi.1 hρ).2 x hx y hy).2

private lemma IsExtension.apply_zero (hw : IsExtension (Icc 1 k) (ρ.image absPrefix) w)
    (hne : ρ.Nonempty) : w 0 = 0 := by
  obtain ⟨q, hq⟩ := hne
  rw [hw.1 _ (mem_image_of_mem _ hq) 0 (by simp), absPrefix_zero]

private lemma IsExtension.apply_of_lt (hw : IsExtension (Icc 1 k) (ρ.image absPrefix) w)
    (hρ : ρ ∈ hemi n m k) (hne : ρ.Nonempty) {j : ℕ} (hj : k < j) : w j = m := by
  obtain ⟨q, hq⟩ := hne
  rw [hw.1 _ (mem_image_of_mem _ hq) j (by simp; omega),
    ((mem_hemi.1 hρ).1 q hq).absPrefix_of_lt hj]

/-- An extension has a negative increment at `i` only where every point of `ρ` vanishes. -/
private lemma IsExtension.eq_zero_of_incr_neg
    (hw : IsExtension (Icc 1 k) (ρ.image absPrefix) w) {i : Fin (n + 1)} (hi : incr w i < 0)
    {q : Fin (n + 1) → ℤ} (hq : q ∈ ρ) : q i = 0 := by
  have := ((hw.2.2 _ (mem_image_of_mem _ hq)).incr_le i).2
  rw [incr_absPrefix] at this
  exact abs_nonpos_iff.1 (by omega)

/-- If every point of `ρ` vanishes at a coordinate `i ≤ k`, an extension does not have
increment zero at `i`: the `k + 1` vectors would then all have increment zero at `i`, which
leaves room for only `k` of them. -/
private lemma IsExtension.incr_ne_zero (hw : IsExtension (Icc 1 k) (ρ.image absPrefix) w)
    (hρ : ρ ∈ hemi n m k) (hcard : #ρ = k) (hk : 0 < k) {i : ℕ} (hik : i ≤ k)
    (hZ : ∀ q ∈ ρ, incr (absPrefix q) i = 0) : incr w i ≠ 0 := by
  intro hwi
  have hr : max i 1 ∈ Icc 1 k := mem_Icc.2 ⟨le_max_right _ _, max_le hik hk⟩
  have hzero : ∀ c ∈ insert w (ρ.image absPrefix), incr c i = 0 := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact hwi
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hc
      exact hZ q hq
  have hagree : ∀ a ∈ insert w (ρ.image absPrefix), ∀ b ∈ insert w (ρ.image absPrefix),
      ∀ j ∉ Icc 1 k, a j = b j := by
    intro a ha b hb j hj
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · rfl
    · exact hw.1 b hb' j hj
    · exact (hw.1 a ha' j hj).symm
    · exact absPrefix_agree hρ a ha' b hb' j hj
  have hnear : ∀ a ∈ insert w (ρ.image absPrefix), ∀ b ∈ insert w (ρ.image absPrefix),
      Near a b := by
    intro a ha b hb
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact .refl _
    · exact hw.2.2 b hb'
    · exact (hw.2.2 a ha').symm
    · exact absPrefix_near hρ a ha' b hb'
  have := card_le_of_near (J' := (Icc 1 k).erase (max i 1)) hnear ?_
  · rw [card_insert_of_notMem hw.2.1, card_image_absPrefix hρ, hcard, card_erase_of_mem hr,
      Nat.card_Icc] at this
    omega
  · intro a ha b hb hab hstep
    by_contra! h
    have hoff (j : ℕ) (hj : j ≠ max i 1) : a j = b j := by
      by_cases hjJ : j ∈ Icc 1 k
      · exact h j (mem_erase.2 ⟨hj, hjJ⟩)
      · exact hagree a ha b hb j hjJ
    have hr' : a (max i 1) ≠ b (max i 1) := fun h' =>
      hab (funext fun j => if hj : j = max i 1 then hj ▸ h' else hoff j hj)
    have ha0 := hzero a ha
    have hb0 := hzero b hb
    simp only [incr] at ha0 hb0
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h0 := hoff 0 (by omega)
      have := hstep 1
      rw [show max 0 1 = 1 from rfl] at hr'
      simp only [zero_add] at ha0 hb0
      omega
    · rw [max_eq_left hi] at hr'
      have h1 := hoff (i + 1) (by omega)
      have := hstep i
      omega

/-- At a coordinate `i ≤ k` where every point of `ρ` vanishes, an extension has increment
`1` or `-1`. -/
private lemma IsExtension.incr_eq_one_or (hw : IsExtension (Icc 1 k) (ρ.image absPrefix) w)
    (hρ : ρ ∈ hemi n m k) (hcard : #ρ = k) (hk : 0 < k) (hne : ρ.Nonempty)
    {i : Fin (n + 1)} (hik : (i : ℕ) ≤ k) (hZ : ∀ q ∈ ρ, q i = 0) :
    incr w i = 1 ∨ incr w i = -1 := by
  have hZ' : ∀ q ∈ ρ, incr (absPrefix q) i = 0 := fun q hq => by
    rw [incr_absPrefix, hZ q hq, abs_zero]
  have hne0 := hw.incr_ne_zero hρ hcard hk hik hZ'
  obtain ⟨q, hq⟩ := hne
  have := (hw.2.2 _ (mem_image_of_mem _ hq)).incr_le i
  rw [hZ' q hq] at this
  omega

/-- The partial sums of a point of the `k`-th hemisphere outside `ρ` and adjacent to all of `ρ`
extend the partial sums of `ρ`. -/
private lemma isExtension_absPrefix (hρ : ρ ∈ hemi n m k) {p : Fin (n + 1) → ℤ}
    (hpk : InHemi m k p) (hpρ : p ∉ ρ) (hadj : ∀ q ∈ ρ, Adj p q) :
    IsExtension (Icc 1 k) (ρ.image absPrefix) (absPrefix p) := by
  have hρ' := mem_hemi.1 hρ
  refine ⟨fun c hc j hj => ?_, fun hmem => ?_, fun c hc => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hc
    exact hpk.absPrefix_eq (hρ'.1 q hq) hj
  · obtain ⟨q, hq, hqp⟩ := mem_image.1 hmem
    exact hpρ ((hadj q hq).symm.eq_of_absPrefix_eq hqp ▸ hq)
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hc
    exact (hadj q hq).2

/-- At a coordinate beyond `k`, or at which some point of `ρ` is nonzero, an extension leaves a
single choice. -/
private lemma IsExtension.card_choices_eq_one
    (hw : IsExtension (Icc 1 k) (ρ.image absPrefix) w) (hρ : ρ ∈ hemi n m k)
    (hne : ρ.Nonempty) (i : Fin (n + 1))
    (hi : ¬((i : ℕ) ≤ k ∧ ∀ q ∈ ρ, incr (absPrefix q) i = 0)) :
    #(choices ρ k (incr w i) i) = 1 := by
  by_cases hik : (i : ℕ) ≤ k
  · push Not at hi
    obtain ⟨q, hq, hqi⟩ := hi hik
    rw [incr_absPrefix, abs_ne_zero] at hqi
    rcases lt_trichotomy (incr w i) 0 with hneg | hzero | hpos
    · exact absurd (hw.eq_zero_of_incr_neg hneg hq) hqi
    · rw [hzero, card_choices_zero]
    · exact card_choices_of_pos hρ hpos hq hqi
  · rw [incr, hw.apply_of_lt hρ hne (by omega), hw.apply_of_lt hρ hne (by omega), sub_self,
      card_choices_zero]

/-- At a coordinate `i₀ ≤ k` where all of `ρ` vanishes, an extension `w₁` and a vector `w₂`
with `w₁ + w₂` the sum of two members of the chain leave together one choice if `i₀ = k`, and
two otherwise: their increments at `i₀` are `1` and `-1`. -/
private lemma card_choices_add_card_choices {w₁ w₂ c₁ c₂ : ℕ → ℤ}
    (hext₁ : IsExtension (Icc 1 k) (ρ.image absPrefix) w₁) (hρ : ρ ∈ hemi n m k)
    (hcard : #ρ = k) (hk : 0 < k) (hne : ρ.Nonempty) {i₀ : Fin (n + 1)} (hi₀ : (i₀ : ℕ) ≤ k)
    (hZ₀ : ∀ q ∈ ρ, incr (absPrefix q) i₀ = 0) (hc₁ : c₁ ∈ ρ.image absPrefix)
    (hc₂ : c₂ ∈ ρ.image absPrefix) (hsum : w₁ + w₂ = c₁ + c₂) :
    #(choices ρ k (incr w₁ i₀) i₀) + #(choices ρ k (incr w₂ i₀) i₀) =
      if (i₀ : ℕ) = k then 1 else 2 := by
  have hZ₀' : ∀ q ∈ ρ, q i₀ = 0 := fun q hq => by
    have := hZ₀ q hq
    rwa [incr_absPrefix, abs_eq_zero] at this
  have hopp : incr w₁ i₀ + incr w₂ i₀ = 0 := by
    rw [← incr_add, hsum, incr_add]
    obtain ⟨q₁, hq₁, rfl⟩ := mem_image.1 hc₁
    obtain ⟨q₂, hq₂, rfl⟩ := mem_image.1 hc₂
    rw [hZ₀ q₁ hq₁, hZ₀ q₂ hq₂, add_zero]
  rcases hext₁.incr_eq_one_or hρ hcard hk hne hi₀ hZ₀' with h₁ | h₁
  · rw [show incr w₂ i₀ = -1 by omega, h₁, card_choices_one hZ₀',
      card_choices_of_neg _ _ (by norm_num)]
    split_ifs <;> rfl
  · rw [show incr w₂ i₀ = 1 by omega, h₁, card_choices_one hZ₀',
      card_choices_of_neg _ _ (by norm_num)]
    split_ifs <;> rfl

end Extension

/-- Two vectors which agree off the coordinates `r` and `r'`, chosen from `i < i'` as below,
and have equal increments at `i` and at `i'`, are equal. -/
private lemma eq_of_incr_eq {a b : ℕ → ℤ} {i i' r r' : ℕ} (hlt : i < i')
    (hcase : (i = 0 ∧ i' = 1 ∧ r = 1 ∧ r' = 2) ∨ (i = 0 ∧ 2 ≤ i' ∧ r = 1 ∧ r' = i') ∨
      (1 ≤ i ∧ r = i ∧ r' = i'))
    (hoff : ∀ j, j ≠ r → j ≠ r' → a j = b j) (h : incr a i = incr b i)
    (h' : incr a i' = incr b i') : a = b := by
  simp only [incr] at h h'
  funext j
  by_cases hj : j = r ∨ j = r'
  · rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hi2, rfl, rfl⟩ | ⟨hi1, rfl, rfl⟩
    · have := hoff 0 (by omega) (by omega)
      simp only [zero_add, Nat.reduceAdd] at h h'
      rcases hj with rfl | rfl <;> omega
    · have := hoff 0 (by omega) (by omega)
      have := hoff (r' + 1) (by omega) (by omega)
      simp only [zero_add] at h
      rcases hj with rfl | rfl <;> omega
    · have := hoff (r' + 1) (by omega) (by omega)
      by_cases hrr : r + 1 = r'
      · subst hrr
        rcases hj with rfl | rfl <;> omega
      · have := hoff (r + 1) (by omega) hrr
        rcases hj with rfl | rfl <;> omega
  · push Not at hj
    exact hoff j hj.1 hj.2

/-- Two coordinates of `ρ`'s hemisphere at which all of `ρ` vanishes coincide, when `ρ` has
`k` points: two such coordinates would leave room for only `k - 1` points. -/
private lemma eq_of_incr_eq_zero {m k : ℕ} (hm : 0 < m) {ρ : Finset (Fin (n + 1) → ℤ)}
    (hρ : ρ ∈ hemi n m k) (hcard : #ρ = k) {i i' : ℕ} (hi : i ≤ k) (hi' : i' ≤ k)
    (hZ : ∀ q ∈ ρ, incr (absPrefix q) i = 0) (hZ' : ∀ q ∈ ρ, incr (absPrefix q) i' = 0) :
    i = i' := by
  classical
  by_contra hne
  wlog hlt : i < i' generalizing i i'
  · exact this hi' hi hZ' hZ (Ne.symm hne) (by omega)
  have hρ' := mem_hemi.1 hρ
  obtain ⟨q₀, hq₀⟩ : ρ.Nonempty := card_pos.1 (by omega)
  by_cases hk1 : k = 1
  · -- then `i = 0` and `i' = 1`, and the point `q₀` of `ρ` would be zero
    subst hk1
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
    have h0 := hZ q₀ hq₀
    have h1 := hZ' q₀ hq₀
    have h2 := (hρ'.1 q₀ hq₀).absPrefix_of_lt (show 1 < 2 by norm_num)
    simp only [incr, absPrefix_zero, zero_add, Nat.reduceAdd] at h0 h1
    omega
  -- two coordinates `r ≠ r'` of `[1, k]` off which the partial sums of `ρ` agree
  obtain ⟨r, r', hcase⟩ : ∃ r r', (i = 0 ∧ i' = 1 ∧ r = 1 ∧ r' = 2) ∨
      (i = 0 ∧ 2 ≤ i' ∧ r = 1 ∧ r' = i') ∨ (1 ≤ i ∧ r = i ∧ r' = i') := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · by_cases h1 : i' = 1
      · exact ⟨1, 2, .inl ⟨rfl, h1, rfl, rfl⟩⟩
      · exact ⟨1, i', .inr (.inl ⟨rfl, by omega, rfl, rfl⟩)⟩
    · exact ⟨i, i', .inr (.inr ⟨h, rfl, rfl⟩)⟩
  have hrJ : r ∈ Icc 1 k := mem_Icc.2 (by omega)
  have hr'J : r' ∈ (Icc 1 k).erase r := mem_erase.2 ⟨by omega, mem_Icc.2 (by omega)⟩
  have := card_le_of_near (J' := ((Icc 1 k).erase r).erase r') (absPrefix_near hρ) ?_
  · rw [card_image_absPrefix hρ, hcard, card_erase_of_mem hr'J, card_erase_of_mem hrJ,
      Nat.card_Icc] at this
    omega
  · intro a ha b hb hab _
    by_contra! h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    refine hab (eq_of_incr_eq hlt hcase (fun j hj hj' => ?_) ((hZ x hx).trans (hZ y hy).symm)
      ((hZ' x hx).trans (hZ' y hy).symm))
    by_cases hjJ : j ∈ Icc 1 k
    · exact h j (mem_erase.2 ⟨hj', mem_erase.2 ⟨hj, hjJ⟩⟩)
    · exact (hρ'.1 x hx).absPrefix_eq (hρ'.1 y hy) hjJ

/-- A simplex `ρ` of the `(d + 1)`-th hemisphere lies in the `d`-th hemisphere or in its
antipode exactly when all its points vanish at the coordinate `d + 1`. -/
private lemma mem_hemi_or_image_neg_mem_hemi_iff {m d : ℕ} (hd : d < n)
    {ρ : Finset (Fin (n + 1) → ℤ)} (hρ : ρ ∈ hemi n m (d + 1)) :
    (ρ ∈ hemi n m d ∨ ρ.image (-·) ∈ hemi n m d) ↔ ∀ q ∈ ρ, incr (absPrefix q) (d + 1) = 0 := by
  set i₀ : Fin (n + 1) := ⟨d + 1, by omega⟩
  have hinc (q : Fin (n + 1) → ℤ) : incr (absPrefix q) (d + 1) = |q i₀| := incr_absPrefix q i₀
  simp only [hinc, abs_eq_zero]
  rw [mem_hemi] at hρ
  constructor
  · rintro (h | h) q hq
    · exact ((mem_hemi.1 h).1 q hq).2.1 i₀ (by simp [i₀])
    · have := ((mem_hemi.1 h).1 (-q) (mem_image_of_mem _ hq)).2.1 i₀ (by simp [i₀])
      simpa using this
  · intro h
    set j₀ : Fin (n + 1) := ⟨d, by omega⟩
    have hbeyond (q : Fin (n + 1) → ℤ) (hq : q ∈ ρ) (i : Fin (n + 1)) (hi : d < i) :
        q i = 0 := by
      rcases (show (i : ℕ) = d + 1 ∨ d + 1 < i by omega) with hi' | hi'
      · rw [show i = i₀ from Fin.ext hi']
        exact h q hq
      · exact (hρ.1 q hq).2.1 i hi'
    by_cases hpos : ∀ q ∈ ρ, 0 ≤ q j₀
    · left
      refine mem_hemi.2 ⟨fun q hq => ⟨(hρ.1 q hq).1, hbeyond q hq, fun i hi => ?_⟩, hρ.2⟩
      rw [show i = j₀ from Fin.ext hi]
      exact hpos q hq
    · right
      push Not at hpos
      obtain ⟨q₀, hq₀, hneg⟩ := hpos
      refine mem_hemi.2 ⟨?_, ?_⟩
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ q hq rfl
        refine ⟨by simpa using (hρ.1 q hq).1, fun i hi => by simp [hbeyond q hq i hi],
          fun i hi => ?_⟩
        rw [show i = j₀ from Fin.ext hi]
        have := (hρ.2 q₀ hq₀ q hq).1 j₀
        simp only [Pi.neg_apply, Left.nonneg_neg_iff]
        nlinarith
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ x hx rfl _ y hy rfl
        exact (hρ.2 x hx y hy).neg

/-- The points of the `k`-th hemisphere outside `ρ`, adjacent to all of `ρ`, with a given
extension `w` as their partial sums: they are chosen coordinatewise. -/
private lemma card_fiber_eq_prod [DecidableEq (ℕ → ℤ)] {m k : ℕ} (hkn : k ≤ n)
    {ρ : Finset (Fin (n + 1) → ℤ)} (hρ : ρ ∈ hemi n m k) (hne : ρ.Nonempty) {w : ℕ → ℤ}
    (hw : IsExtension (Icc 1 k) (ρ.image absPrefix) w) {F : Finset (Fin (n + 1) → ℤ)}
    (hF : ∀ p, p ∈ F ↔ (InHemi m k p ∧ p ∉ ρ ∧ ∀ q ∈ ρ, Adj p q) ∧ absPrefix p = w) :
    #F = ∏ i : Fin (n + 1), #(choices ρ k (incr w i) i) := by
  have hw0 : w 0 = 0 := hw.apply_zero hne
  have hwm (j : ℕ) (hj : k < j) : w j = m := hw.apply_of_lt hρ hne hj
  rw [mem_hemi] at hρ
  have hlast (j : ℕ) (hj : n + 1 ≤ j) : w j = w (n + 1) := by
    rw [hwm j (by omega), hwm (n + 1) (by omega)]
  rw [← Fintype.card_piFinset]
  congr 1
  ext p
  rw [hF, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨hp, -, hadj⟩, hpw⟩ i
    have habs : |p i| = incr w i := (absPrefix_eq_iff hw0 hlast).1 hpw i
    refine mem_filter.2 ⟨?_, habs, fun q hq => (hadj q hq).1 i, hp.2.2 i⟩
    rcases abs_choice (p i) with h | h <;> rw [h] at habs <;> simp [← habs]
  · intro hp
    have habs (i : Fin (n + 1)) : |p i| = incr w i := (mem_filter.1 (hp i)).2.1
    have hpw : absPrefix p = w := (absPrefix_eq_iff hw0 hlast).2 habs
    have hpk : InHemi m k p := by
      refine ⟨?_, fun i hi => ?_, fun i hi => (mem_filter.1 (hp i)).2.2.2 hi⟩
      · rw [← absPrefix_of_le (k := n + 1) (fun i hi => by omega) le_rfl, hpw,
          hwm (n + 1) (by omega)]
      · have := habs i
        rw [incr, hwm _ (by omega), hwm _ hi, sub_self, abs_eq_zero] at this
        exact this
    refine ⟨⟨hpk, fun hpρ => hw.2.1 (hpw ▸ mem_image_of_mem _ hpρ), fun q hq =>
      ⟨fun i => (mem_filter.1 (hp i)).2.2.1 q hq, ?_⟩⟩, hpw⟩
    rw [hpw]
    exact hw.2.2 _ (mem_image_of_mem _ hq)

/-- **The incidence count of the flag.** A `d`-simplex `ρ` of the `(d + 1)`-th hemisphere lies in
one `(d + 1)`-simplex of the `(d + 1)`-th hemisphere when `ρ` or its antipode lies in the `d`-th
hemisphere, and in two otherwise. -/
private lemma card_hemi_supset_eq {m d : ℕ} (hm : 0 < m) (hd : d < n)
    {ρ : Finset (Fin (n + 1) → ℤ)} (hρ : ρ ∈ hemi n m (d + 1)) (hcard : #ρ = d + 1) :
    #{τ ∈ hemi n m (d + 1) | #τ = d + 2 ∧ ρ ⊆ τ} =
      if ρ ∈ hemi n m d ∨ ρ.image (-·) ∈ hemi n m d then 1 else 2 := by
  classical
  have hne : ρ.Nonempty := card_pos.1 (by omega)
  -- the simplices containing `ρ` correspond to the points `p` extending it
  set P := {p ∈ box n m | InHemi m (d + 1) p ∧ p ∉ ρ ∧ ∀ q ∈ ρ, Adj p q}
  have hP : ∀ p, p ∈ P ↔ InHemi m (d + 1) p ∧ p ∉ ρ ∧ ∀ q ∈ ρ, Adj p q := fun p => by
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1.mem_box, h⟩⟩
  rw [show d + 2 = #ρ + 1 by omega, card_supset_eq hρ hP]
  -- the partial sums of such a `p` are one of the two extensions of those of `ρ`
  obtain ⟨w₁, w₂, hw₁₂, hiff, c₁, hc₁, c₂, hc₂, hsum⟩ :=
    exists_isExtension_iff (J := Icc 1 (d + 1)) (C := ρ.image absPrefix) (by simp)
      (by rw [card_image_absPrefix hρ, hcard, Nat.card_Icc]; omega) (absPrefix_agree hρ)
      (absPrefix_near hρ)
  have hmaps : Set.MapsTo absPrefix (P : Set (Fin (n + 1) → ℤ)) ({w₁, w₂} : Finset _) := by
    intro p hp
    obtain ⟨hpk, hpρ, hadj⟩ := (hP p).1 hp
    rw [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (hiff _).1 (isExtension_absPrefix hρ hpk hpρ hadj)
  have hext₁ := (hiff w₁).2 (.inl rfl)
  have hext₂ := (hiff w₂).2 (.inr rfl)
  rw [card_eq_sum_card_fiberwise hmaps, sum_pair hw₁₂,
    card_fiber_eq_prod (by omega) hρ hne hext₁ fun p => by rw [mem_filter, hP],
    card_fiber_eq_prod (by omega) hρ hne hext₂ fun p => by rw [mem_filter, hP]]
  simp only [mem_hemi_or_image_neg_mem_hemi_iff hd hρ]
  by_cases hZ : ∃ i : Fin (n + 1), (i : ℕ) ≤ d + 1 ∧ ∀ q ∈ ρ, incr (absPrefix q) i = 0
  · -- a coordinate `i₀` at which all of `ρ` vanishes; it is the only one
    obtain ⟨i₀, hi₀, hZ₀⟩ := hZ
    have huniq (i : Fin (n + 1)) (hi : i ≠ i₀) :
        ¬((i : ℕ) ≤ d + 1 ∧ ∀ q ∈ ρ, incr (absPrefix q) i = 0) := fun h =>
      hi (Fin.ext (eq_of_incr_eq_zero hm hρ hcard h.1 hi₀ h.2 hZ₀))
    rw [prod_eq_single i₀ (fun i _ hi => hext₁.card_choices_eq_one hρ hne i (huniq i hi)) (by simp),
      prod_eq_single i₀ (fun i _ hi => hext₂.card_choices_eq_one hρ hne i (huniq i hi)) (by simp)]
    have hlast : (∀ q ∈ ρ, incr (absPrefix q) (d + 1) = 0) ↔ (i₀ : ℕ) = d + 1 :=
      ⟨fun h => eq_of_incr_eq_zero hm hρ hcard hi₀ le_rfl hZ₀ h, fun h => h ▸ hZ₀⟩
    simp only [hlast]
    exact card_choices_add_card_choices hext₁ hρ hcard (by omega) hne hi₀ hZ₀ hc₁ hc₂ hsum
  · -- no coordinate at which all of `ρ` vanishes: one choice everywhere, for both extensions
    push Not at hZ
    rw [prod_eq_one fun i _ => hext₁.card_choices_eq_one hρ hne i (by push Not; exact hZ i),
      prod_eq_one fun i _ => hext₂.card_choices_eq_one hρ hne i (by push Not; exact hZ i)]
    have : ¬∀ q ∈ ρ, incr (absPrefix q) (d + 1) = 0 := by
      obtain ⟨q, hq, h⟩ := hZ ⟨d + 1, by omega⟩ le_rfl
      exact fun h' => h (h' q hq)
    simp only [this, ↓reduceIte, Nat.reduceAdd]

end LatticeTucker

/-! ### Tucker's lemma on the lattice cross-polytope -/

open LatticeTucker in
/-- **Tucker's lemma on the lattice cross-polytope.** Let `lab` label every integer point `x`
of the `ℓ¹`-ball `∑ i, |x i| ≤ m` in `ℤⁿ` by a nonzero integer of absolute value at most `n`,
antipodally on the boundary sphere: `lab (-x) = -lab x` when `∑ i, |x i| = m`. Then two points
of the ball which differ by at most one in every coordinate carry opposite labels.

For `n = 0` or `m = 0` no such labelling exists: for `m = 0` the origin lies on the boundary
sphere, so its label would be `0`. -/
theorem lattice_tucker {n : ℕ} (m : ℕ) (lab : (Fin n → ℤ) → ℤ)
    (hlab : ∀ x : Fin n → ℤ, ∑ i, |x i| ≤ m → lab x ≠ 0 ∧ |lab x| ≤ n)
    (hodd : ∀ x : Fin n → ℤ, ∑ i, |x i| = m → lab (-x) = -lab x) :
    ∃ x y : Fin n → ℤ, ∑ i, |x i| ≤ m ∧ ∑ i, |y i| ≤ m ∧ (∀ i, |x i - y i| ≤ 1) ∧
      lab x = -lab y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- the origin is on the sphere of radius `0`, so its label is `0`
    have h0 := hodd 0 (by simp)
    have := (hlab 0 (by simp)).1
    rw [neg_zero] at h0
    exact absurd (by omega) this
  -- the ball of radius `m` in `ℤⁿ` is the upper hemisphere of the sphere of radius `m` in `ℤⁿ⁺¹`
  set π : (Fin (n + 1) → ℤ) → Fin n → ℤ := fun x i => x i.castSucc
  have hπ (x : Fin (n + 1) → ℤ) : ∑ i, |π x i| + |x (Fin.last n)| = ∑ i, |x i| :=
    (Fin.sum_univ_castSucc fun i => |x i|).symm
  obtain ⟨s, hs, u, hu, w, hw, -, huw⟩ := flag_tucker (ι := (-·)) neg_involutive (n := n)
    (H := hemi n m) (lab := lab ∘ π) (fun d _ s hs v _ => erase_mem_hemi hs v)
    (fun d _ s hs => mem_hemi_succ hs) (fun d _ s hs hcard => image_neg_notMem_hemi hm hs hcard)
    (fun d hd ρ hρ hcard => card_hemi_supset_eq hm hd hρ hcard) card_hemi_zero
    (fun s hs v hv => hlab _ (by
      have := hπ v
      have := abs_nonneg (v (Fin.last n))
      rw [(mem_hemi.1 hs).1 v hv |>.1] at *
      omega))
    (fun d hd s hs v hv => by
      have hv' := (mem_hemi.1 hs).1 v hv
      have hlast : v (Fin.last n) = 0 := hv'.2.1 _ (by simp; omega)
      have := hπ v
      rw [hlast, abs_zero, add_zero, hv'.1] at this
      exact hodd (π v) this)
  have hs' := mem_hemi.1 hs
  have hball (x : Fin (n + 1) → ℤ) (hx : x ∈ s) : ∑ i, |π x i| ≤ m := by
    have := hπ x
    have := abs_nonneg (x (Fin.last n))
    rw [(hs'.1 x hx).1] at *
    omega
  exact ⟨π u, π w, hball u hu, hball w hw, fun i => (hs'.2 u hu w hw).abs_sub_le i.castSucc, huw⟩

end TauCeti
