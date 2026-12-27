/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.LocallyFinite
import TauCeti.Order.KonigLemma

/-!
# Rays and cutsets of a locally finite plane tree

A *ray* of a locally finite plane tree `T` is a sequence of vertices starting at the root `[]` in
which each term is a child of the previous one; a *cutset* is a set of non-root vertices that meets
every ray. Cutsets are the sets over which the branching number of `T` takes its infimum, and
they are the cuts of the max-flow min-cut theorem for flows from the root to infinity.

The basic fact is compactness of the space of rays, in two forms. König's lemma: a locally finite
tree has a ray exactly when it is infinite. And a cutset cuts off a whole generation: every vertex
at some depth `N` has a non-root prefix of length at most `N` in the cutset, so every cutset
contains a finite one.

## Main definitions

* `TauCeti.LocallyFiniteTree.IsRay T r`: `r` is a ray of `T`.
* `TauCeti.LocallyFiniteTree.IsCutset T C`: `C` is a cutset of `T`.

## Main statements

* `TauCeti.LocallyFiniteTree.exists_isRay_forall_mem`: an infinite prefix-closed set of vertices
  contains a ray.
* `TauCeti.LocallyFiniteTree.exists_isRay_apply_length_eq_iff`: a ray goes through the address `x`
  exactly when the subtree at `x` is infinite.
* `TauCeti.LocallyFiniteTree.subsingleton_setOf_isRay_iff_forall_isFinite`: a tree has at most one
  ray exactly when no two different addresses of the same length have infinite subtrees.
* `TauCeti.LocallyFiniteTree.exists_isRay_iff`: König's lemma.
* `TauCeti.LocallyFiniteTree.subsingleton_setOf_isRay_iff`: a tree has at most one ray exactly when
  it is finite or has exactly one ray.
* `TauCeti.LocallyFiniteTree.IsCutset.child`: a cutset that does not contain a given child of the
  root restricts to a cutset of the subtree at that child.
* `TauCeti.LocallyFiniteTree.IsCutset.exists_level`: a cutset cuts off a whole generation.
* `TauCeti.LocallyFiniteTree.IsCutset.exists_finite_subset`: a cutset contains a finite cutset.
* `TauCeti.LocallyFiniteTree.isCutset_empty_iff`: the empty set is a cutset exactly when the tree
  is finite.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §1.2 and the proof of Theorem 3.1.
-/

public section

namespace TauCeti

namespace LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-! ### Rays -/

/-- A ray of `T`: a sequence of vertices starting at the root `[]`, each term a child of the
previous one. -/
def IsRay (r : ℕ → List ℕ) : Prop :=
  r 0 = [] ∧ ∀ n, T.IsVertex (r (n + 1)) ∧ ∃ j, r (n + 1) = r n ++ [j]

variable {T} {r : ℕ → List ℕ}

/-- Unfolding `TauCeti.LocallyFiniteTree.IsRay`. -/
theorem isRay_iff :
    T.IsRay r ↔ r 0 = [] ∧ ∀ n, T.IsVertex (r (n + 1)) ∧ ∃ j, r (n + 1) = r n ++ [j] := by
  rw [IsRay]

/-- A ray starts at the root. -/
theorem IsRay.apply_zero (hr : T.IsRay r) : r 0 = [] :=
  (isRay_iff.1 hr).1

/-- Each term of a ray is the previous term followed by one letter. -/
theorem IsRay.exists_apply_succ (hr : T.IsRay r) (n : ℕ) : ∃ j, r (n + 1) = r n ++ [j] :=
  ((isRay_iff.1 hr).2 n).2

/-- Every term of a ray is a vertex. -/
theorem IsRay.isVertex (hr : T.IsRay r) (n : ℕ) : T.IsVertex (r n) := by
  cases n with
  | zero => rw [hr.apply_zero]; exact isVertex_nil
  | succ n => exact ((isRay_iff.1 hr).2 n).1

/-- The `n`-th term of a ray has length `n`. -/
theorem IsRay.length_apply (hr : T.IsRay r) (n : ℕ) : (r n).length = n := by
  induction n with
  | zero => simp [hr.apply_zero]
  | succ n ih =>
    obtain ⟨j, hj⟩ := hr.exists_apply_succ n
    simp [hj, ih]

/-- The earlier terms of a ray are the prefixes of the later ones. -/
theorem IsRay.take_apply (hr : T.IsRay r) {m n : ℕ} (hmn : m ≤ n) : (r n).take m = r m := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.take_of_length_le (hr.length_apply m).le
  | succ n hmn ih =>
    obtain ⟨j, hj⟩ := hr.exists_apply_succ n
    rw [hj, List.take_append_of_le_length (by simpa [hr.length_apply] using hmn), ih]

/-- The earlier terms of a ray are prefixes of the later ones. -/
theorem IsRay.prefix_apply (hr : T.IsRay r) {m n : ℕ} (hmn : m ≤ n) : r m <+: r n := by
  rw [← hr.take_apply hmn]
  exact List.take_prefix m (r n)

/-- A ray never returns to a vertex. -/
theorem IsRay.injective (hr : T.IsRay r) : Function.Injective r := fun m n h ↦ by
  rw [← hr.length_apply m, ← hr.length_apply n, h]

variable (T) in
/-- **König's lemma for prefix-closed sets.** An infinite set of vertices that is closed under
prefixes contains a ray. -/
theorem exists_isRay_forall_mem {U : Set (List ℕ)} (hU : ∀ x ∈ U, T.IsVertex x)
    (hpre : ∀ ⦃x y⦄, x <+: y → y ∈ U → x ∈ U) (hinf : U.Infinite) :
    ∃ r, T.IsRay r ∧ ∀ n, r n ∈ U := by
  obtain ⟨g, hmem, hlen, htake⟩ := TauCeti.exists_seq_take_eq_of_prefix_closed hpre
    (fun i ↦ (T.finite_setOf_isVertex_length i).subset fun x hx ↦ ⟨hU x hx.1, hx.2⟩) hinf
  refine ⟨g, isRay_iff.2 ⟨List.length_eq_zero_iff.1 (hlen 0),
    fun n ↦ ⟨hU _ (hmem (n + 1)), ?_⟩⟩, hmem⟩
  -- the term of length `n + 1` is the term of length `n` followed by its last letter
  obtain ⟨j, hj⟩ : ∃ j, (g (n + 1)).drop n = [j] :=
    List.length_eq_one_iff.1 (by simp [hlen (n + 1)])
  exact ⟨j, by rw [← htake (Nat.le_succ n), ← hj, List.take_append_drop]⟩

/-- A ray of the subtree at a child `[j]` of the root gives a ray of the tree through `[j]`: put the
letter `j` in front of every term, and start at the root. -/
theorem IsRay.cons {j : ℕ} (hr : (T.child j).IsRay r) :
    T.IsRay fun n ↦ (j :: r n).take n := by
  have htake (n : ℕ) : (j :: r (n + 1)).take (n + 1) = j :: r n := by
    rw [List.take_succ_cons, hr.take_apply n.le_succ]
  -- The first letter of the ray is a child of the root of the subtree, so `[j]` is a vertex.
  have hj : T.IsVertex [j] := by
    obtain ⟨k, hk⟩ := hr.exists_apply_succ 0
    have h := hr.isVertex (0 + 1)
    rw [hk, hr.apply_zero, List.nil_append, isVertex_singleton, rootDegree_child] at h
    exact isVertex_of_val_ne_zero (by omega)
  obtain ⟨hj1, hj2⟩ := isVertex_singleton.1 hj
  refine isRay_iff.2 ⟨List.take_zero, fun n ↦ ?_⟩
  rw [htake]
  refine ⟨isVertex_cons.2 ⟨hj1, hj2, hr.isVertex n⟩, ?_⟩
  cases n with
  | zero => exact ⟨j, by simp [hr.apply_zero]⟩
  | succ n =>
    obtain ⟨k, hk⟩ := hr.exists_apply_succ n
    exact ⟨k, by rw [htake, hk, List.cons_append]⟩

/-- If only finitely many vertices of `T` do not extend `x`, then every ray of `T` goes through
`x`. -/
theorem IsRay.apply_length_eq (hr : T.IsRay r) {x : List ℕ}
    (hx : {u | T.IsVertex u ∧ ¬x <+: u}.Finite) : r x.length = x := by
  obtain ⟨n, hn⟩ : ∃ n, x <+: r n := by
    by_contra! h
    exact Set.infinite_of_injective_forall_mem (s := {u | T.IsVertex u ∧ ¬x <+: u}) hr.injective
      (fun n ↦ ⟨hr.isVertex n, h n⟩) hx
  rw [← hr.take_apply (hn.length_le.trans_eq (hr.length_apply n))]
  exact (List.prefix_iff_eq_take.1 hn).symm

/-- **König's lemma below an address.** A ray of `T` goes through `x` exactly when the subtree of
`T` at `x` is infinite. -/
theorem exists_isRay_apply_length_eq_iff {x : List ℕ} :
    (∃ r, T.IsRay r ∧ r x.length = x) ↔ ¬(x.foldl child T).IsFinite := by
  constructor
  · rintro ⟨r, hr, hx⟩ hfin
    have hdrop (n : ℕ) : r (x.length + n) = x ++ (r (x.length + n)).drop x.length :=
      List.prefix_append_drop (by simpa [hx] using hr.prefix_apply (Nat.le_add_right x.length n))
    refine Set.infinite_of_injective_forall_mem (s := {v | (x.foldl child T).IsVertex v})
      (f := fun n ↦ (r (x.length + n)).drop x.length)
      (fun m n h ↦ ?_) (fun n ↦ ?_) (isFinite_iff.1 hfin)
    · simpa [hr.length_apply] using congrArg List.length h
    · exact (isVertex_append_iff_foldl_child.1 (hdrop n ▸ hr.isVertex _)).2
  · intro hinf
    have hxT : T.IsVertex x := by
      by_contra hxT
      exact hinf (isFinite_foldl_child_of_not_isVertex hxT)
    -- the vertices comparable with `x` are closed under prefixes
    obtain ⟨r, hr, hmem⟩ := T.exists_isRay_forall_mem
      (U := {u | T.IsVertex u ∧ (u <+: x ∨ x <+: u)}) (fun u hu ↦ hu.1)
      (fun u v huv hv ↦ ⟨hv.1.of_prefix huv, hv.2.elim (fun h ↦ .inl (huv.trans h))
        fun h ↦ List.prefix_or_prefix_of_prefix huv h⟩)
      (fun h ↦ hinf (isFinite_iff.2 ((h.preimage (List.append_right_injective x).injOn).subset
        fun v hv ↦ ⟨isVertex_append_iff_foldl_child.2 ⟨hxT, hv⟩, .inr (List.prefix_append x v)⟩)))
    exact ⟨r, hr, (hmem x.length).2.elim (fun h ↦ h.eq_of_length (hr.length_apply _))
      fun h ↦ (h.eq_of_length (hr.length_apply _).symm).symm⟩

variable (T) in
/-- **König's lemma.** A locally finite tree has a ray exactly when it is infinite. -/
theorem exists_isRay_iff : (∃ r, T.IsRay r) ↔ ¬T.IsFinite :=
  ⟨fun ⟨r, hr⟩ ↦ exists_isRay_apply_length_eq_iff (x := []).1 ⟨r, hr, hr.apply_zero⟩,
    fun h ↦ (exists_isRay_apply_length_eq_iff (x := []).2 h).imp fun _ hr ↦ hr.1⟩

/-- A locally finite tree has at most one ray exactly when it is finite or has exactly one ray. -/
theorem subsingleton_setOf_isRay_iff :
    {r | T.IsRay r}.Subsingleton ↔ T.IsFinite ∨ ∃! r, T.IsRay r := by
  rw [Set.subsingleton_iff_eq_empty_or_singleton, Set.singleton_iff_unique_mem,
    ← Set.not_nonempty_iff_eq_empty, Set.nonempty_def]
  simp only [Set.mem_ofPred_eq, T.exists_isRay_iff, not_not]

/-- A locally finite tree has at most one ray exactly when, of any two different addresses of the
same length, at least one has a finite subtree. -/
theorem subsingleton_setOf_isRay_iff_forall_isFinite :
    {r | T.IsRay r}.Subsingleton ↔ ∀ x y : List ℕ, x.length = y.length → x ≠ y →
      (x.foldl child T).IsFinite ∨ (y.foldl child T).IsFinite := by
  constructor
  · intro h x y hxy hne
    by_contra! hinf
    obtain ⟨r, hr, hrx⟩ := exists_isRay_apply_length_eq_iff.2 hinf.1
    obtain ⟨r', hr', hry⟩ := exists_isRay_apply_length_eq_iff.2 hinf.2
    exact hne (by rw [← hrx, ← hry, hxy, h hr hr'])
  · intro h r hr r' hr'
    funext n
    by_contra hne
    exact (h _ _ ((hr.length_apply n).trans (hr'.length_apply n).symm) hne).elim
      (exists_isRay_apply_length_eq_iff.1 ⟨r, hr, by rw [hr.length_apply]⟩)
      (exists_isRay_apply_length_eq_iff.1 ⟨r', hr', by rw [hr'.length_apply]⟩)

/-- A tree with at most one vertex at each depth has at most one ray. -/
theorem subsingleton_setOf_isRay_of_generationSize_le_one (h : ∀ n, T.generationSize n ≤ 1) :
    {r | T.IsRay r}.Subsingleton := by
  intro r hr r' hr'
  funext n
  have hn := h n
  rw [generationSize_eq_ncard, Set.ncard_le_one (T.finite_setOf_isVertex_length n)] at hn
  exact hn _ ⟨hr.isVertex n, hr.length_apply n⟩ _ ⟨hr'.isVertex n, hr'.length_apply n⟩

/-! ### Cutsets -/

variable (T) in
/-- A cutset of `T`: a set of non-root vertices that every ray meets. On a finite tree, which has
no ray, every set of non-root vertices is a cutset. -/
def IsCutset (C : Set (List ℕ)) : Prop :=
  (∀ x ∈ C, T.IsVertex x ∧ x ≠ []) ∧ ∀ r, T.IsRay r → ∃ n, r n ∈ C

variable {C : Set (List ℕ)}

/-- Unfolding `TauCeti.LocallyFiniteTree.IsCutset`. -/
theorem isCutset_iff :
    T.IsCutset C ↔ (∀ x ∈ C, T.IsVertex x ∧ x ≠ []) ∧ ∀ r, T.IsRay r → ∃ n, r n ∈ C := by
  rw [IsCutset]

/-- The elements of a cutset are vertices. -/
theorem IsCutset.isVertex (hC : T.IsCutset C) {x : List ℕ} (hx : x ∈ C) : T.IsVertex x :=
  ((isCutset_iff.1 hC).1 x hx).1

/-- A cutset does not contain the root. -/
theorem IsCutset.ne_nil (hC : T.IsCutset C) {x : List ℕ} (hx : x ∈ C) : x ≠ [] :=
  ((isCutset_iff.1 hC).1 x hx).2

/-- Every ray meets a cutset. -/
theorem IsCutset.exists_apply_mem (hC : T.IsCutset C) (hr : T.IsRay r) : ∃ n, r n ∈ C :=
  (isCutset_iff.1 hC).2 r hr

/-- A ray meets a cutset at a positive time. -/
theorem IsCutset.exists_pos_apply_mem (hC : T.IsCutset C) (hr : T.IsRay r) :
    ∃ n, 0 < n ∧ r n ∈ C := by
  obtain ⟨n, hn⟩ := hC.exists_apply_mem hr
  refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
  rintro rfl
  exact hC.ne_nil hn hr.apply_zero

variable (T) in
/-- For `n ≥ 1` the vertices of depth `n` form a cutset. -/
theorem isCutset_setOf_isVertex_length {n : ℕ} (hn : n ≠ 0) :
    T.IsCutset {x | T.IsVertex x ∧ x.length = n} := by
  refine isCutset_iff.2 ⟨fun x hx ↦ ⟨hx.1, ?_⟩, fun r hr ↦ ⟨n, hr.isVertex n, hr.length_apply n⟩⟩
  rintro rfl
  exact hn hx.2.symm

variable (T) in
/-- The empty set is a cutset exactly when the tree is finite, that is, when it has no ray. -/
theorem isCutset_empty_iff : T.IsCutset ∅ ↔ T.IsFinite := by
  rw [isCutset_iff, ← not_not (a := T.IsFinite), ← exists_isRay_iff]
  simp

/-- A cutset `C` that does not contain the child `[j]` of the root restricts to a cutset of the
subtree at `[j]`. -/
theorem IsCutset.child (hC : T.IsCutset C) {j : ℕ} (hj : [j] ∉ C) :
    (T.child j).IsCutset {u | j :: u ∈ C} := by
  refine isCutset_iff.2 ⟨fun u hu ↦ ⟨(isVertex_cons.1 (hC.isVertex hu)).2.2, ?_⟩, fun r hr ↦ ?_⟩
  · rintro rfl
    exact hj hu
  · obtain ⟨n, hn0, hn⟩ := hC.exists_pos_apply_mem hr.cons
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0.ne'
    exact ⟨n, by rwa [List.take_succ_cons, hr.take_apply n.le_succ] at hn⟩

/-- **A cutset cuts off a whole generation.** For a cutset `C` there is a depth `N` such that every
vertex of depth `N` has a non-root prefix of length at most `N` in `C`. This is the compactness of
the space of rays: the vertices with no non-root prefix in `C` form a prefix-closed set containing
no ray, so they are finitely many. -/
theorem IsCutset.exists_level (hC : T.IsCutset C) :
    ∃ N, ∀ y, T.IsVertex y → y.length = N → ∃ k, 1 ≤ k ∧ k ≤ N ∧ y.take k ∈ C := by
  -- the vertices with no non-root prefix in `C`
  let U := {x : List ℕ | T.IsVertex x ∧ ∀ k, 1 ≤ k → k ≤ x.length → x.take k ∉ C}
  have hpre : ∀ ⦃x y⦄, x <+: y → y ∈ U → x ∈ U := by
    rintro x y ⟨z, rfl⟩ ⟨hy, hyC⟩
    refine ⟨hy.of_append, fun k hk1 hk2 ↦ ?_⟩
    simpa [List.take_append_of_le_length hk2] using hyC k hk1 (hk2.trans (by simp))
  have hUfin : U.Finite := by
    by_contra hinf
    obtain ⟨r, hr, hrU⟩ := T.exists_isRay_forall_mem (U := U) (fun x hx ↦ hx.1) hpre hinf
    obtain ⟨n, hn0, hn⟩ := hC.exists_pos_apply_mem hr
    refine (hrU n).2 n hn0 (hr.length_apply n).ge ?_
    rwa [List.take_of_length_le (hr.length_apply n).le]
  obtain ⟨B, hB⟩ := (hUfin.image List.length).bddAbove
  refine ⟨B + 1, fun y hy hyl ↦ ?_⟩
  by_contra! hcon
  have := hB ⟨y, ⟨hy, fun k hk1 hk2 ↦ hcon k hk1 (hyl ▸ hk2)⟩, rfl⟩
  omega

/-- Every cutset contains a finite cutset: its elements of length at most the depth given by
`TauCeti.LocallyFiniteTree.IsCutset.exists_level`. -/
theorem IsCutset.exists_finite_subset (hC : T.IsCutset C) :
    ∃ D ⊆ C, D.Finite ∧ T.IsCutset D := by
  obtain ⟨N, hN⟩ := hC.exists_level
  refine ⟨{x | x ∈ C ∧ x.length ≤ N}, fun x hx ↦ hx.1, ?_, isCutset_iff.2
    ⟨fun x hx ↦ (isCutset_iff.1 hC).1 x hx.1, fun r hr ↦ ?_⟩⟩
  · exact (T.finite_setOf_isVertex_length_le N).subset fun x hx ↦ ⟨hC.isVertex hx.1, hx.2⟩
  · obtain ⟨k, -, hkN, hk⟩ := hN (r N) (hr.isVertex N) (hr.length_apply N)
    rw [hr.take_apply hkN] at hk
    exact ⟨k, hk, by rwa [hr.length_apply]⟩

end LocallyFiniteTree

end TauCeti
