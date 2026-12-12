/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Tropical.BigOperators
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Combinatorics.Network.WeightedDistance.Basic

/-!
# Min-plus matrix powers and shortest walks

For a weight `w : TauCeti.Assignment Q R` on a family `Q` of finitely many arrows between any two
vertices, `TauCeti.arcMatrix w` is the matrix over Mathlib's min-plus semiring
`MinTropical (WithTop R)` whose entry at `(u, v)` is the tropical sum, that is the minimum, of the
weights of the arrows from `u` to `v`, and the tropical zero `⊤` when there is none. On finitely
many vertices the matrix `1 + arcMatrix w` has in addition the tropical one, the weight `0`, on
the diagonal.

Tropical matrix multiplication takes the least value of `x + y` over the intermediate vertices, so
the `(s, t)` entry of `(1 + arcMatrix w) ^ k` is the least weight of a walk from `s` to `t` with at
most `k` arrows. Written out entry by entry, the identity
`(1 + arcMatrix w) ^ (k + 1) = (1 + arcMatrix w) ^ k * (1 + arcMatrix w)` is the relaxation
recursion of the method of Bellman and Ford. When no closed walk reachable from `s` has negative
weight, a walk can be shortened to a path, which has fewer arrows than there are vertices, so on
`n` vertices the row of `s` in the power `n - 1` lists the distances from `s`. Comparing the powers
`n - 1` and `n` detects closed walks of negative weight reachable from `s`.

The weights lie in a linearly ordered cancellative commutative monoid, given as
`[AddCancelCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]`, which is what makes
`MinTropical (WithTop R)` a semiring through `WithTop.linearOrderedAddCommMonoidWithTop`.

## Main definitions

* `TauCeti.arcMatrix w`: the min-plus matrix of the arrow weights.

## Main statements

* `TauCeti.isLeast_untrop_arcMatrix`: an entry of `arcMatrix w` is the least element of the set
  made of `⊤` and the weights of the arrows between its indices.
* `TauCeti.isLeast_untrop_one_add_arcMatrix_pow`: the `(s, t)` entry of
  `(1 + arcMatrix w) ^ k` is the least element of the set made of `⊤` and the weights of the
  walks from `s` to `t` with at most `k` arrows.
* `TauCeti.isDist_untrop_one_add_arcMatrix_pow` and
  `TauCeti.IsConservative.isDist_untrop_one_add_arcMatrix_pow`: if every closed walk at a vertex
  reachable from `s` has nonnegative weight, for instance if `w` is conservative, the `(s, t)`
  entry of every power from the number of vertices minus one on is the distance from `s` to `t`.
* `TauCeti.one_add_arcMatrix_pow_card_eq_iff`: on `n` vertices, the rows of `s` in the powers
  `n` and `n - 1` of `1 + arcMatrix w` are equal if and only if every closed walk at a vertex
  reachable from `s` has nonnegative weight.

## References

* [Schrijver2017] A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes,
  CWI/UvA, version of March 23, 2017, Theorem 1.10, p. 13.
* [Erickson2019] J. Erickson, *Algorithms*, first edition, 2019, §9.7, pp. 316–317.
-/

public section

namespace TauCeti

open MinTropical

variable {V : Type*} {Q : V → V → Type*} {R : Type*}

section Defs

variable [LinearOrder R] [∀ x y, Fintype (Q x y)]

/-- The min-plus matrix of an arrow weight: its entry at `(u, v)` is the tropical sum, that is the
minimum, of the weights of the arrows from `u` to `v`, and the tropical zero `⊤` when there is no
such arrow. -/
def arcMatrix (w : Assignment Q R) : Matrix V V (MinTropical (WithTop R)) :=
  fun u v ↦ ∑ e : Q u v, trop ((w e : R) : WithTop R)

theorem arcMatrix_apply (w : Assignment Q R) (u v : V) :
    arcMatrix w u v = ∑ e : Q u v, trop ((w e : R) : WithTop R) :=
  (rfl)

/-- An entry of the min-plus matrix is the least weight of an arrow between its indices, and `⊤`
when there is none. -/
theorem untrop_arcMatrix_apply (w : Assignment Q R) (u v : V) :
    untrop (arcMatrix w u v) = Finset.univ.inf fun e : Q u v ↦ ((w e : R) : WithTop R) := by
  rw [arcMatrix_apply, Finset.untrop_sum']
  rfl

/-- An entry of the min-plus matrix is the least element of the set made of `⊤` and the weights of
the arrows between its indices. -/
theorem isLeast_untrop_arcMatrix (w : Assignment Q R) (u v : V) :
    IsLeast (insert ⊤ (Set.range fun e : Q u v ↦ ((w e : R) : WithTop R)))
      (untrop (arcMatrix w u v)) := by
  rw [untrop_arcMatrix_apply]
  refine ⟨?_, ?_⟩
  · rcases isEmpty_or_nonempty (Q u v) with h | h
    · rw [Finset.univ_eq_empty, Finset.inf_empty]
      exact Set.mem_insert _ _
    · obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_inf _ Finset.univ_nonempty
        fun e : Q u v ↦ ((w e : R) : WithTop R)
      exact he ▸ Set.mem_insert_of_mem _ ⟨e, rfl⟩
  · rintro _ (rfl | ⟨e, rfl⟩)
    · exact le_top
    · exact Finset.inf_le (Finset.mem_univ e)

/-- An entry of the min-plus matrix is at most the weight of every arrow between its indices. -/
theorem untrop_arcMatrix_le (w : Assignment Q R) {u v : V} (e : Q u v) :
    untrop (arcMatrix w u v) ≤ ((w e : R) : WithTop R) :=
  (isLeast_untrop_arcMatrix w u v).2 (Set.mem_insert_of_mem _ ⟨e, rfl⟩)

/-- An entry of the min-plus matrix is `⊤` exactly when there is no arrow between its indices. -/
@[simp]
theorem untrop_arcMatrix_eq_top_iff (w : Assignment Q R) {u v : V} :
    untrop (arcMatrix w u v) = ⊤ ↔ IsEmpty (Q u v) := by
  refine ⟨fun h ↦ ⟨fun e ↦ ?_⟩, fun h ↦ ?_⟩
  · exact WithTop.coe_ne_top (top_le_iff.1 (h ▸ untrop_arcMatrix_le w e))
  · rw [untrop_arcMatrix_apply, Finset.univ_eq_empty, Finset.inf_empty]

end Defs

section One

variable [Zero R] [LinearOrder R] [DecidableEq V] [∀ x y, Fintype (Q x y)]

/-- An entry of `1 + arcMatrix w` is the smaller of the weight `0` on the diagonal, `⊤` off it,
and the least weight of an arrow between its indices. -/
theorem untrop_one_add_arcMatrix_apply (w : Assignment Q R) (u v : V) :
    untrop ((1 + arcMatrix w) u v) = min (if u = v then 0 else ⊤) (untrop (arcMatrix w u v)) := by
  rw [Matrix.add_apply, untrop_add, Matrix.one_apply, apply_ite untrop, untrop_one, untrop_zero]

end One

/-- The `(s, t)` entry of the tropical identity matrix is the least element of the set made of `⊤`
and the weights of the walks from `s` to `t` without arrows. -/
private theorem isLeast_untrop_one_apply [AddMonoid R] [LinearOrder R] [DecidableEq V]
    (w : Assignment Q R) (s t : V) :
    IsLeast (insert ⊤ ((fun p : ArrowWalk Q s t ↦ ((walkWeight w p : R) : WithTop R)) ''
      {p | p.length ≤ 0})) (untrop ((1 : Matrix V V (MinTropical (WithTop R))) s t)) := by
  rw [Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, untrop_one]
    refine ⟨Set.mem_insert_of_mem _ ⟨ArrowWalk.nil s, by simp, by simp⟩, ?_⟩
    rintro _ (rfl | ⟨p, hp, rfl⟩)
    · exact le_top
    · rw [@Quiver.Path.eq_nil_of_length_zero V ⟨Q⟩ _ p (Nat.le_zero.1 hp)]
      simp
  · rw [ite_eq_right hst, untrop_zero]
    refine ⟨Set.mem_insert _ _, ?_⟩
    rintro _ (rfl | ⟨p, hp, -⟩)
    · exact le_top
    · exact absurd (@Quiver.Path.eq_of_length_zero V ⟨Q⟩ _ _ p (Nat.le_zero.1 hp)) hst

variable [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]

/-- **Min-plus matrix powers.** The `(s, t)` entry of `(1 + arcMatrix w) ^ k` is the least element
of the set made of `⊤` and the weights of the walks from `s` to `t` with at most `k` arrows.

[Schrijver2017, Theorem 1.10] states this for real weights; see also [Erickson2019, §9.7]. -/
theorem isLeast_untrop_one_add_arcMatrix_pow (w : Assignment Q R) (k : ℕ) (s t : V) :
    IsLeast (insert ⊤ ((fun p : ArrowWalk Q s t ↦ ((walkWeight w p : R) : WithTop R)) ''
      {p | p.length ≤ k})) (untrop (((1 + arcMatrix w) ^ k) s t)) := by
  induction k generalizing t with
  | zero => rw [pow_zero]; exact isLeast_untrop_one_apply w s t
  | succ k ih =>
    -- A tropical matrix product takes the least value of `x + y` over the intermediate vertices.
    rw [pow_succ, Matrix.mul_apply, Finset.untrop_sum']
    simp only [Function.comp_def, untrop_mul]
    refine ⟨?_, ?_⟩
    · -- The least value over the intermediate vertices is attained at some vertex `u`.
      obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf _ (Finset.univ_nonempty_iff.2 ⟨s⟩)
        fun u ↦ untrop (((1 + arcMatrix w) ^ k) s u) + untrop ((1 + arcMatrix w) u t)
      rw [hu, untrop_one_add_arcMatrix_apply]
      rcases (ih u).1 with h | ⟨q, hq, h⟩
      · rw [h, WithTop.top_add]
        exact Set.mem_insert _ _
      rcases min_choice (if u = t then 0 else ⊤) (untrop (arcMatrix w u t)) with hm | hm
      · rw [hm]
        split_ifs with hut
        · subst hut
          rw [← h, add_zero]
          exact Set.mem_insert_of_mem _ ⟨q, Nat.le_succ_of_le hq, rfl⟩
        · rw [WithTop.add_top]
          exact Set.mem_insert _ _
      · rw [hm]
        rcases (isLeast_untrop_arcMatrix w u t).1 with he | ⟨e, he⟩
        · rw [he, WithTop.add_top]
          exact Set.mem_insert _ _
        · rw [← he, ← h, ← WithTop.coe_add, ← walkWeight_cons]
          exact Set.mem_insert_of_mem _ ⟨q.cons e, Nat.succ_le_succ hq, rfl⟩
    · rintro _ (rfl | ⟨p, hp, rfl⟩)
      · exact le_top
      cases p with
      | nil =>
        -- The empty walk is bounded through the diagonal entry at `t`.
        refine (Finset.inf_le (Finset.mem_univ s)).trans ?_
        rw [untrop_one_add_arcMatrix_apply, ite_eq_left rfl]
        exact (add_le_add ((ih s).2 (Set.mem_insert_of_mem _ ⟨_, Nat.zero_le k, rfl⟩))
          (min_le_left _ _)).trans_eq (add_zero _)
      | @cons u _ q e =>
        -- A nonempty walk is bounded through its last arrow `e`, from `u` to `t`.
        refine (Finset.inf_le (Finset.mem_univ u)).trans ?_
        dsimp only
        rw [untrop_one_add_arcMatrix_apply, walkWeight_cons, WithTop.coe_add]
        exact add_le_add ((ih u).2 (Set.mem_insert_of_mem _ ⟨q, Nat.le_of_succ_le_succ hp, rfl⟩))
          ((min_le_right _ _).trans (untrop_arcMatrix_le w e))

/-- If every closed walk at a vertex reachable from `s` has nonnegative weight, then from the
number of vertices minus one on, the `(s, t)` entry of every power of `1 + arcMatrix w` is the
distance from `s` to `t`. -/
theorem isDist_untrop_one_add_arcMatrix_pow (w : Assignment Q R) {s : V}
    (hw : ∀ v, Nonempty (ArrowWalk Q s v) → ∀ c : ArrowWalk Q v v, 0 ≤ walkWeight w c)
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) (t : V) :
    IsDist w s t (untrop (((1 + arcMatrix w) ^ k) s t)) := by
  have h := isLeast_untrop_one_add_arcMatrix_pow w k s t
  refine isDist_def.2 ⟨Set.insert_subset_insert (Set.image_subset_range _ _) h.1, ?_⟩
  rintro _ (rfl | ⟨p, rfl⟩)
  · exact le_top
  -- Every walk weighs at least as much as a path, which has fewer arrows than there are vertices.
  obtain ⟨p', hp', hle⟩ := @Quiver.Path.exists_nodup_addWeight_le V R ⟨Q⟩ _ _ _ _
    (fun {_ _} e ↦ w e) _ _ p fun v hv c ↦ by
      obtain ⟨p₁, -, -⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p _ hv
      exact hw v ⟨p₁⟩ c
  have hlen : ArrowWalk.length p' ≤ k :=
    (Nat.le_sub_one_of_lt (ArrowWalk.IsPath.length_lt_card ((ArrowWalk.isPath_def p').2 hp'))).trans
      hk
  exact (h.2 (Set.mem_insert_of_mem _ ⟨p', hlen, rfl⟩)).trans (WithTop.coe_le_coe.2 hle)

/-- For a conservative weight on `n` vertices, the `(s, t)` entry of `(1 + arcMatrix w) ^ (n - 1)`
is the distance from `s` to `t`. -/
theorem IsConservative.isDist_untrop_one_add_arcMatrix_pow {w : Assignment Q R}
    (hw : IsConservative w) (s t : V) :
    IsDist w s t (untrop (((1 + arcMatrix w) ^ (Fintype.card V - 1)) s t)) :=
  TauCeti.isDist_untrop_one_add_arcMatrix_pow w (fun _ _ c ↦ isConservative_def.1 hw c) le_rfl t

/-- **Detection of negative closed walks.** On `n` vertices, the rows of `s` in
`(1 + arcMatrix w) ^ n` and in `(1 + arcMatrix w) ^ (n - 1)` are equal if and only if every closed
walk at a vertex reachable from `s` has nonnegative weight. -/
theorem one_add_arcMatrix_pow_card_eq_iff (w : Assignment Q R) (s : V) :
    ((1 + arcMatrix w) ^ Fintype.card V) s = ((1 + arcMatrix w) ^ (Fintype.card V - 1)) s ↔
      ∀ v, Nonempty (ArrowWalk Q s v) → ∀ c : ArrowWalk Q v v, 0 ≤ walkWeight w c := by
  set M := 1 + arcMatrix w
  set n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨s⟩
  refine ⟨fun hrow v ⟨p₀⟩ c ↦ ?_, fun hw ↦ funext fun t ↦ untrop_injective ?_⟩
  · -- The row of `s` is unchanged by every further multiplication by `M`.
    have hstable (j : ℕ) : (M ^ (n - 1 + j)) s = (M ^ (n - 1)) s := by
      induction j with
      | zero => rfl
      | succ j ih =>
        funext t
        rw [← add_assoc, pow_succ, Matrix.mul_apply]
        simp only [congrFun ih]
        rw [← Matrix.mul_apply, ← pow_succ, Nat.sub_add_cancel hn, hrow]
    -- So its entry at `v` is at most the weight of every walk from `s` to `v`.
    have hle (q : ArrowWalk Q s v) :
        untrop ((M ^ (n - 1)) s v) ≤ ((walkWeight w q : R) : WithTop R) := by
      rw [← congrFun (hstable q.length) v]
      exact (isLeast_untrop_one_add_arcMatrix_pow w _ s v).2
        (Set.mem_insert_of_mem _ ⟨q, Nat.le_add_left _ _, rfl⟩)
    rcases (isLeast_untrop_one_add_arcMatrix_pow w (n - 1) s v).1 with h | ⟨q, -, h⟩
    · exact absurd (h ▸ hle p₀) (WithTop.not_top_le_coe _)
    · have hqc := hle (q.comp c)
      rw [← h, walkWeight_comp, WithTop.coe_le_coe] at hqc
      exact le_of_add_le_add_left (a := walkWeight w q) (by rwa [add_zero])
  · exact (isDist_untrop_one_add_arcMatrix_pow w hw (Nat.sub_le n 1) t).unique
      (isDist_untrop_one_add_arcMatrix_pow w hw le_rfl t)

end TauCeti
