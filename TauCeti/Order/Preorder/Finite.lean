/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Cover
import Mathlib.Order.Preorder.Finite

/-!
# The strict rank of an element of a finite preorder

The strict rank `strictRank x i = #{j | x j < x i}` of the entry `x i` of a finite tuple
`x : ι → α` in a preorder counts the entries strictly below `x i` (`TauCeti.strictRank`). It
strictly increases along `<` (`TauCeti.strictRank_lt_strictRank_of_lt`) and is smaller than the
number of entries (`TauCeti.strictRank_lt_card`). Applied to `x = id` on a finite preorder `I`,
every strictly increasing chain of `I` has fewer than `Fintype.card I` steps, and any map from a
finite type into a preorder admits an injective ranking into `ℕ` strictly increasing along `<`
(`TauCeti.exists_injective_nat_lt_of_apply_lt`). Shifting multiples of the strict ranks gives an
integer-valued function that is strictly antitone on the values of a finite tuple and whose values
at the entries add up to zero (`TauCeti.exists_strictAntiOn_range_sum_eq_zero`).

A nonzero function on a finite preorder has a maximal point of its support: an index `a` with
`v a ≠ 0` past which `v` vanishes (`TauCeti.exists_ne_zero_forall_gt_eq_zero`).

On a finite partial order, a single covering pair `s ⋖ t` can be merged by a monotone map to `ℕ`
that stays strict along every other pair `u < v` (`TauCeti.exists_monotone_eq_of_covBy`).

A nonempty finite set of pairs, whose entries are placed in a partial order by an injective map,
contains a pair that is not nested inside another one (`Function.Injective.exists_maximal_pair`).

For level maps to a finite linear order, all of whose levels are occupied, the maps that preserve
and reflect the quasi-order by level are the maps that preserve the level
(`Function.Surjective.forall_le_iff_le_iff_forall_eq`).
-/

public section

open Finset

namespace TauCeti

section strictRank

variable {ι α : Type*} [Fintype ι] [Preorder α] [DecidableLT α]

/-- The **strict rank** of the entry `x i` of a finite tuple: the number `#{j | x j < x i}` of
entries strictly below `x i`. For entries in a linear order, tied entries all get the least of
their zero-based positions in the sorted tuple. -/
def strictRank (x : ι → α) (i : ι) : ℕ :=
  #{j | x j < x i}

theorem strictRank_def (x : ι → α) (i : ι) : strictRank x i = #{j | x j < x i} := (rfl)

/-- Every strict rank is less than the number of entries, since `x i` is not below itself. -/
@[simp]
theorem strictRank_lt_card (x : ι → α) (i : ι) : strictRank x i < Fintype.card ι :=
  card_lt_univ_of_notMem (x := i) (by simp)

/-- If one entry is at most another, its strict rank is at most the strict rank of the other. -/
theorem strictRank_le_strictRank_of_le {x : ι → α} {i j : ι} (h : x i ≤ x j) :
    strictRank x i ≤ strictRank x j :=
  card_le_card (monotone_filter_right _ fun _ _ hk ↦ hk.trans_le h)

/-- A strictly larger entry has a strictly larger strict rank. -/
theorem strictRank_lt_strictRank_of_lt {x : ι → α} {i j : ι} (h : x i < x j) :
    strictRank x i < strictRank x j :=
  card_lt_card <| (ssubset_iff_of_subset (monotone_filter_right _ fun _ _ hk ↦ hk.trans h)).2
    ⟨i, by simpa using h, by simp⟩

end strictRank

/-- A finite type with a map `f` into a preorder admits an injective ranking into `ℕ` that
strictly increases along `f i < f j`: order by the strict rank `strictRank f i`, breaking ties
via `Fintype.equivFin`. -/
theorem exists_injective_nat_lt_of_apply_lt {ι α : Type*} [Finite ι] [Preorder α] (f : ι → α) :
    ∃ g : ι → ℕ, Function.Injective g ∧ ∀ i j, f i < f j → g i < g j := by
  classical
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let r (i : ι) : Fin (Fintype.card ι) := ⟨strictRank f i, strictRank_lt_card f i⟩
  let g (i : ι) : ℕ := finProdFinEquiv (r i, e i)
  refine ⟨g, fun i j hij ↦ e.injective <| congrArg Prod.snd <|
    finProdFinEquiv.injective <| Fin.val_injective hij, fun i j hij ↦ ?_⟩
  have hmul : Fintype.card ι * (strictRank f i + 1) ≤ Fintype.card ι * strictRank f j :=
    Nat.mul_le_mul_left _ (strictRank_lt_strictRank_of_lt hij)
  rw [Nat.mul_succ] at hmul
  have hi := (e i).isLt
  simp only [g, r, finProdFinEquiv_apply_val]
  omega

/-- For a finite tuple `b` in a preorder there is an integer-valued function that is strictly
antitone on the values of `b` and whose values at the entries of `b` add up to zero. -/
theorem exists_strictAntiOn_range_sum_eq_zero {ι α : Type*} [Fintype ι] [Preorder α] (b : ι → α) :
    ∃ a : α → ℤ, StrictAntiOn a (Set.range b) ∧ ∑ i, a (b i) = 0 := by
  classical
  -- Shift the multiple `n • r` by the sum of the ranks `r`, where `r x` counts the entries of `b`
  -- below `x` and `n` is the number of entries.
  let r : α → ℤ := fun x ↦ #{i | b i < x}
  refine ⟨fun x ↦ ∑ i, r (b i) - Fintype.card ι * r x, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have h := strictRank_lt_strictRank_of_lt hij
    rw [strictRank_def, strictRank_def] at h
    have : Nonempty ι := ⟨i⟩
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Nat.cast_lt.2 h)
      (Nat.cast_pos.2 Fintype.card_pos)) _
  · simp [Finset.sum_sub_distrib, Finset.mul_sum]

/-- A nonzero function on a finite preorder has a maximal point of its support: some `a` with
`v a ≠ 0` and `v b = 0` for every `b > a`. -/
theorem exists_ne_zero_forall_gt_eq_zero {ι S : Type*} [Preorder ι] [Finite ι] [Zero S]
    (v : ι → S) (hv : v ≠ 0) : ∃ a, v a ≠ 0 ∧ ∀ b, a < b → v b = 0 := by
  have hs : {a | v a ≠ 0}.Nonempty := by
    simpa only [Set.nonempty_def, Set.mem_ofPred_eq, ne_eq, funext_iff, Pi.zero_apply,
      not_forall] using hv
  obtain ⟨a, ha, hmax⟩ := (Set.toFinite {a | v a ≠ 0}).exists_maximal hs
  exact ⟨a, ha, fun b hab ↦ by
    by_contra hb
    exact hab.not_ge (hmax hb hab.le)⟩

/-- **Merging a single covering pair**: on a finite partial order, for a covering pair `s ⋖ t`
there is a monotone `f : P → ℕ` with `f s = f t` that increases strictly along every other pair
`u < v`. -/
theorem exists_monotone_eq_of_covBy {P : Type*} [PartialOrder P] [Finite P] {s t : P}
    (hst : s ⋖ t) :
    ∃ f : P → ℕ, Monotone f ∧ f s = f t ∧ ∀ ⦃u v⦄, u < v → (u ≠ s ∨ v ≠ t) → f u < f v := by
  classical
  have := Fintype.ofFinite P
  -- `f u = 2 #(A u) + c u`, where `A u` collects the elements below `u` and, once `s ≤ u`, also
  -- those below `t`; the correction `c u = 1` for `s < u` with `u ≠ t` separates `s` from its
  -- other successors.
  let A : P → Finset P := fun u => {v | v < u ∨ (s ≤ u ∧ v < t)}
  let f : P → ℕ := fun u => 2 * #(A u) + if s < u ∧ u ≠ t then 1 else 0
  have hA {u v : P} (huv : u < v) : A u ⊆ A v := fun x hx => by
    simp only [A, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.imp (fun h => h.trans huv) fun h => ⟨h.1.trans huv.le, h.2⟩
  have heq : f s = f t := by
    have hAst : A s = A t := ext fun v => by
      simp only [A, mem_filter, mem_univ, true_and, le_refl, hst.le, or_self]
      exact or_iff_right_of_imp fun h => h.trans hst.lt
    simp [f, hAst]
  have hlt {u v : P} (huv : u < v) (hne : u ≠ s ∨ v ≠ t) : f u < f v := by
    by_cases hmem : s ≤ u ∧ u < t
    · -- then `u = s`, since `t` covers `s`, and `v ≠ t`
      obtain rfl : u = s := hmem.1.eq_or_lt.elim Eq.symm fun h => absurd hmem.2 (hst.2 h)
      have hv : v ≠ t := hne.resolve_left (not_not.mpr rfl)
      have := card_le_card (hA huv)
      simp only [f, lt_irrefl, false_and, ite_false, huv, hv, ne_eq, not_false_eq_true, and_self,
        ite_true]
      omega
    · -- otherwise `u ∈ A v \ A u`
      have hcard : #(A u) < #(A v) := card_lt_card <|
        ssubset_iff_of_subset (hA huv) |>.mpr ⟨u, by simp [A, huv], by simp [A, hmem]⟩
      simp only [f]
      split_ifs <;> omega
  refine ⟨f, fun u v huv => ?_, heq, fun _ _ => hlt⟩
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  by_cases huvst : u = s ∧ v = t
  · obtain ⟨rfl, rfl⟩ := huvst
    exact heq.le
  · exact (hlt huv (not_and_or.mp huvst)).le

end TauCeti

/-- Let `p` be an injective map to a partial order. A nonempty finite set `E` of pairs contains a
pair `(a, b)` that is not nested inside another one: the only pair `(i, j)` in `E` with
`p i ≤ p a` and `p b ≤ p j` is `(a, b)` itself. -/
theorem Function.Injective.exists_maximal_pair {ι κ : Type*} [PartialOrder κ] {p : ι → κ}
    (hp : Function.Injective p) {E : Finset (ι × ι)} (hne : E.Nonempty) :
    ∃ a b, (a, b) ∈ E ∧ ∀ i j, (i, j) ∈ E → p i ≤ p a → p b ≤ p j → (i, j) = (a, b) := by
  obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
    E.exists_maximalFor (fun e ↦ (OrderDual.toDual (p e.1), p e.2)) hne
  refine ⟨a, b, hab, fun i j hij h₁ h₂ ↦ ?_⟩
  obtain ⟨h₃, h₄⟩ := hmax hij ⟨h₁, h₂⟩
  exact Prod.ext (hp (h₁.antisymm h₃)) (hp (h₄.antisymm h₂))

/-- Let `π` and `ρ` be level maps to the same finite linear order `P`, with `π` surjective. A map
`f` preserves and reflects the quasi-orders by level if and only if it preserves the level. -/
theorem Function.Surjective.forall_le_iff_le_iff_forall_eq {P W U : Type*} [LinearOrder P]
    [Finite P] {π : W → P} (hπ : Function.Surjective π) {ρ : U → P} {f : W → U} :
    (∀ v w, ρ (f v) ≤ ρ (f w) ↔ π v ≤ π w) ↔ ∀ w, ρ (f w) = π w := by
  refine ⟨fun h w ↦ ?_, fun h v w ↦ by rw [h, h]⟩
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  have hmono : StrictMono (ρ ∘ f ∘ s) :=
    strictMono_of_le_iff_le fun p q ↦ by simpa [hs p, hs q] using (h (s p) (s q)).symm
  have hw : ρ (f w) = ρ (f (s (π w))) :=
    le_antisymm ((h _ _).2 (hs _).ge) ((h _ _).2 (hs _).le)
  rw [hw]
  exact congrFun hmono.eq_id (π w)
