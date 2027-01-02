/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Dual
import TauCeti.Combinatorics.CombinatorialMap.Bipartite
import TauCeti.Dynamics.PeriodicPts.FinRotate
import TauCeti.Dynamics.PeriodicPts.Preperiodic
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The two sides of a simple cycle of a combinatorial map

A *simple cycle* of a combinatorial map is a cyclic sequence of darts that start at different
vertices, each ending where the next one starts, and that never goes along an edge in both
directions. Loops and pairs of parallel edges give simple cycles of length `1` and `2`.

The face of a dart is on its left. So a nonempty simple cycle has faces on its left, those of its
darts, and faces on its right, those of the opposite darts. Call two faces *joined* when a path of
the dual map leads from one to the other without crossing an edge of the cycle. This file proves
that in a finite planar map a nonempty simple cycle separates the faces into exactly two classes,
its left side and its right side. This is a combinatorial form of the Jordan curve theorem. The
relation between joined faces is `TauCeti.CombinatorialMap.DualReachableAvoiding`.

* Any two faces on the left of the cycle are joined, by turning around the vertex between two
  consecutive darts. The same holds on the right. This is true in every map, finite or not, if the
  vertices of the cycle have finite degree.
* If moreover the map is connected, every face is joined to the left or to the right of the cycle.
* In a finite planar map, no face on the left is joined to a face on the right. Indeed, the function
  on the darts with value `1` along the cycle, `-1` along the reversed cycle and `0` elsewhere has
  sum zero around each vertex, so it is the difference of a function on the faces. This function is
  constant on each class, and differs by `1` between the left and the right.

The last statement fails on the torus, where a cycle need not separate the faces.

## Main definitions

* `TauCeti.CombinatorialMap.IsSimpleCycle`: the simple cycles of darts.

## Main statements

* `TauCeti.CombinatorialMap.exists_isSimpleCycle_of_forall_exists_vertexOf_eq`: let `S` be a
  nonempty set of darts that start at finitely many vertices, and that does not contain both darts
  of an edge. If every dart of `S` ends where a dart of `S` starts, then `S` contains a nonempty
  simple cycle.
* `TauCeti.CombinatorialMap.IsSimpleCycle.dualReachableAvoiding_faceOf`,
  `TauCeti.CombinatorialMap.IsSimpleCycle.dualReachableAvoiding_faceOf_α`: each side of a simple
  cycle whose vertices have finite degree is connected.
* `TauCeti.CombinatorialMap.IsSimpleCycle.dualReachableAvoiding_faceOf_α_iff_not`: **a nonempty
  simple cycle of a finite planar map separates its faces into two sides.**

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §11,
  Theorems 11.2 and 11.3 (the two sides of a circuit of a planar map).
-/

open Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D}

/-! ### Simple cycles -/

variable (M) in
/-- The darts `c 0, …, c (n - 1)` form a *simple cycle*: they start at different vertices, each of
them ends where the next one starts, in cyclic order, and no edge is traversed in both directions.
Only for `n = 2` does the last condition not follow from the other two. For `n = 1` the cycle is a
loop, and for `n = 0` it is empty. -/
@[mk_iff]
structure IsSimpleCycle {n : ℕ} (c : Fin n → D) : Prop where
  /-- The darts start at different vertices. -/
  injective_vertexOf : Injective (M.vertexOf ∘ c)
  /-- Each dart ends where the next one starts, and the last one ends where the first one starts. -/
  vertexOf_α : ∀ i, M.vertexOf (M.α (c i)) = M.vertexOf (c (finRotate n i))
  /-- No edge is traversed in both directions. -/
  ne_α : ∀ i j, c i ≠ M.α (c j)

/-- One dart is a simple cycle iff it is a loop: it ends at the vertex where it starts. -/
@[simp]
theorem isSimpleCycle_singleton_iff {d : D} :
    M.IsSimpleCycle ![d] ↔ M.vertexOf (M.α d) = M.vertexOf d := by
  simp [isSimpleCycle_iff, injective_of_subsingleton, (M.α_free d).symm]

/-- The darts opposite to those of `c`, in the reverse order, have the same edges as `c`. -/
@[simp]
theorem range_edgeOf_α_rev {n : ℕ} (c : Fin n → D) :
    range (M.edgeOf ∘ fun i : Fin n ↦ M.α (c i.rev)) = range (M.edgeOf ∘ c) := by
  rw [← Fin.rev_surjective.range_comp (M.edgeOf ∘ c)]
  simp [comp_def]

/-- **Existence of a simple cycle.** Let `S` be a nonempty set of darts that start at finitely many
vertices, and that does not contain both darts of an edge. If every dart of `S` ends at a vertex
where a dart of `S` starts, then there is a nonempty simple cycle of darts of `S`. -/
theorem exists_isSimpleCycle_of_forall_exists_vertexOf_eq {S : Set D}
    (hfin : (M.vertexOf '' S).Finite) (hS : S.Nonempty) (hα : ∀ d ∈ S, M.α d ∉ S)
    (hnext : ∀ d ∈ S, ∃ d' ∈ S, M.vertexOf d' = M.vertexOf (M.α d)) :
    ∃ (n : ℕ) (c : Fin n → D), 0 < n ∧ M.IsSimpleCycle c ∧ ∀ i, c i ∈ S := by
  have := hfin.to_subtype
  -- Choose one dart of `S` at each of the vertices where `S` has a dart, and follow these darts.
  choose g hgS hg using fun v : M.vertexOf '' S ↦ v.property
  let next (v : M.vertexOf '' S) : M.vertexOf '' S := ⟨M.vertexOf (M.α (g v)), hnext _ (hgS v)⟩
  obtain ⟨d₀, hd₀⟩ := hS
  obtain ⟨m, hm⟩ := isPreperiodicPt_def.1 <|
    isPreperiodicPt_of_finite next ⟨_, mem_image_of_mem _ hd₀⟩
  set v := next^[m] ⟨_, mem_image_of_mem _ hd₀⟩
  refine ⟨minimalPeriod next v, fun i ↦ g (next^[i] v), minimalPeriod_pos_of_mem_periodicPts hm,
    ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ hα _ (hgS _) (hij ▸ hgS _)⟩, fun i ↦ hgS _⟩
  · simp only [comp_apply, hg] at hij
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (Subtype.ext hij))
  · rw [hg, ← iterate_finRotate next v rfl]

namespace IsSimpleCycle

variable {n : ℕ} {c : Fin n → D}

/-- The darts of a simple cycle are different. -/
theorem injective (hc : M.IsSimpleCycle c) : Injective c :=
  hc.injective_vertexOf.of_comp

/-- The edges of a simple cycle are different. -/
theorem injective_edgeOf (hc : M.IsSimpleCycle c) : Injective (M.edgeOf ∘ c) := fun i j hij ↦
  (M.edgeOf_eq_edgeOf_iff.1 hij).elim (fun h ↦ hc.injective h.symm) fun h ↦ absurd h (hc.ne_α j i)

/-- A simple cycle stays a simple cycle when it starts at another of its darts. -/
theorem comp_finRotate_pow (hc : M.IsSimpleCycle c) (k : ℕ) :
    M.IsSimpleCycle (c ∘ (finRotate n ^ k)) where
  injective_vertexOf := hc.injective_vertexOf.comp (finRotate n ^ k).injective
  vertexOf_α i := by
    rw [comp_apply, comp_apply, hc.vertexOf_α, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← pow_succ, ← pow_succ']
  ne_α _ _ := hc.ne_α _ _

/-- The darts opposite to those of a simple cycle form a simple cycle, in the reverse order. -/
theorem reverse (hc : M.IsSimpleCycle c) : M.IsSimpleCycle fun i ↦ M.α (c i.rev) where
  injective_vertexOf := by
    have h : M.vertexOf ∘ (fun i : Fin n ↦ M.α (c i.rev)) =
        (M.vertexOf ∘ c) ∘ finRotate n ∘ Fin.rev := funext fun i ↦ hc.vertexOf_α i.rev
    rw [h]
    exact hc.injective_vertexOf.comp ((finRotate n).injective.comp Fin.rev_injective)
  vertexOf_α i := by
    have hi : finRotate n (finRotate n i).rev = i.rev := by
      simpa using Fin.finRotate_rev_finRotate_rev i.rev
    rw [α_α, hc.vertexOf_α, hi]
  ne_α i j h := hc.ne_α j.rev i.rev (by rw [h, α_α])

/-- The faces on the left of two consecutive darts of a simple cycle are joined, if the vertex
between them has finite degree. -/
private theorem dualReachableAvoiding_faceOf_finRotate (hc : M.IsSimpleCycle c) {i : Fin n}
    (hσ : c (finRotate n i) ∈ periodicPts M.σ) :
    M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i))
      (M.faceOf (c (finRotate n i))) := by
  -- Turn around the common vertex, from `a = α (c i)` to the next dart `c (i + 1)`, which is
  -- reached after `k` steps.
  set a := M.α (c i) with ha
  have hcyc : M.σ.SameCycle a (c (finRotate n i)) := M.vertexOf_eq_vertexOf_iff.1 (hc.vertexOf_α i)
  have hpos : 0 < minimalPeriod M.σ a := by
    rw [hcyc.minimalPeriod_eq]
    exact minimalPeriod_pos_of_mem_periodicPts hσ
  let x : {x // M.σ.SameCycle a x} := ⟨_, hcyc⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = (M.σ.cycleIterateEquiv a hpos).symm x := ⟨_, rfl⟩
  have hk1 : (M.σ ^ k) a = c (finRotate n i) :=
    hkdef ▸ M.σ.pow_cycleIterateEquiv_symm_apply a hpos x
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦
    hc.ne_α _ _ ((M.σ.cycleIterateEquiv_symm_eq_zero_iff a hpos x).1 (hkdef ▸ h))
  have hkn : k < minimalPeriod M.σ a := hkdef ▸ Fin.isLt _
  have hv (j : ℕ) : M.vertexOf ((M.σ ^ j) a) = M.vertexOf (c (finRotate n i)) := by
    rw [← hc.vertexOf_α]
    exact M.vertexOf_eq_vertexOf_iff.2 (Equiv.Perm.SameCycle.refl _ _).pow_left
  -- The darts strictly between these two do not belong to edges of the cycle.
  have hedge {j : ℕ} (hj0 : 0 < j) (hj : j < k) :
      M.edgeOf ((M.σ ^ j) a) ∉ range (M.edgeOf ∘ c) := by
    rintro ⟨l, hl⟩
    rcases M.edgeOf_eq_edgeOf_iff.1 hl with h | h
    · have := hc.injective_vertexOf ((congrArg M.vertexOf h).symm.trans (hv j))
      have hle := M.σ.cycleIterateEquiv_symm_le_of_pow_apply_eq a hpos x
        (h.trans (congrArg c this))
      omega
    · have := (finRotate n).injective <| hc.injective_vertexOf <|
        (hc.vertexOf_α l).symm.trans ((congrArg M.vertexOf h).symm.trans (hv j))
      subst this
      exact Equiv.Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod hj0.ne' (hj.trans hkn) h
  have hreach (j : ℕ) (hj : j < k) : M.DualReachableAvoiding (range (M.edgeOf ∘ c))
      (M.faceOf (c i)) (M.faceOf ((M.σ ^ (j + 1)) a)) := by
    induction j with
    | zero => simp [ha]
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, faceOf_σ]
      exact (ih (by omega)).trans (dualReachableAvoiding_of_edgeOf_notMem (hedge (by omega) hj))
  simpa [Nat.sub_add_cancel (Nat.one_le_of_lt hk0), hk1] using hreach (k - 1) (by omega)

/-- **The left side of a simple cycle is connected.** If the vertices of a simple cycle have finite
degree, then the faces of any two of its darts are joined by a path that does not cross the
cycle. -/
theorem dualReachableAvoiding_faceOf (hc : M.IsSimpleCycle c) (hσ : ∀ i, c i ∈ periodicPts M.σ)
    (i j : Fin n) :
    M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) (M.faceOf (c j)) := by
  have h := Fin.apply_eq_apply_of_forall_apply_finRotate_eq
    (x := fun j ↦ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) (M.faceOf (c j)))
    (fun j ↦ propext (hc.dualReachableAvoiding_faceOf_finRotate (hσ _)).congr_right.symm) i j
  exact h.mp (.refl _ _)

/-- **The right side of a simple cycle is connected.** If the vertices of a simple cycle have finite
degree, then the faces of the darts opposite to any two of its darts are joined by a path that does
not cross the cycle. -/
theorem dualReachableAvoiding_faceOf_α (hc : M.IsSimpleCycle c) (hσ : ∀ i, c i ∈ periodicPts M.σ)
    (i j : Fin n) :
    M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (M.α (c i)))
      (M.faceOf (M.α (c j))) := by
  have h := hc.reverse.dualReachableAvoiding_faceOf (fun i ↦ ?_) i.rev j.rev
  · simpa using h
  · rw [← minimalPeriod_pos_iff_mem_periodicPts,
      (M.vertexOf_eq_vertexOf_iff.1 (hc.vertexOf_α i.rev)).minimalPeriod_eq]
    exact minimalPeriod_pos_of_mem_periodicPts (hσ _)

/-- **A simple cycle has at most two sides.** In a connected map, if the vertices of a nonempty
simple cycle have finite degree, then every face is joined to the left side or to the right side of
the cycle by a path that does not cross it. -/
theorem dualReachableAvoiding_faceOf_or_faceOf_α (hM : M.IsConnected) (hc : M.IsSimpleCycle c)
    (hσ : ∀ i, c i ∈ periodicPts M.σ) (i : Fin n) (f : M.Face) :
    M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) f ∨
      M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (M.α (c i))) f := by
  rw [hM.apply_eq_apply_of_forall_apply_faceOf_α_eq
    (h := fun f ↦ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) f ∨
      M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (M.α (c i))) f)
    (fun d ↦ propext ?_) f (M.faceOf (c i))]
  · exact .inl (.refl _ _)
  by_cases hd : M.edgeOf d ∈ range (M.edgeOf ∘ c)
  · obtain ⟨j, hj⟩ := hd
    have h₁ := hc.dualReachableAvoiding_faceOf hσ i j
    have h₂ := hc.dualReachableAvoiding_faceOf_α hσ i j
    rcases M.edgeOf_eq_edgeOf_iff.1 hj with rfl | rfl
    · exact iff_of_true (.inr h₂) (.inl h₁)
    · rw [α_α]
      exact iff_of_true (.inl h₁) (.inr h₂)
  · have h := dualReachableAvoiding_of_edgeOf_notMem hd
    exact or_congr h.congr_right.symm h.congr_right.symm

/-- **The two sides of a simple cycle of a finite planar map are different.** No path of the dual
map leads from a face on the left of the cycle to a face on its right without crossing the
cycle. -/
theorem not_dualReachableAvoiding_faceOf_α [Finite D] (hM : M.IsPlanar) (hc : M.IsSimpleCycle c)
    (i j : Fin n) :
    ¬ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c i)) (M.faceOf (M.α (c j))) := by
  classical
  have := Fintype.ofFinite D
  -- Let `w x` be `1` if `x` belongs to the cycle, `-1` if `α x` does, and `0` otherwise. It is the
  -- difference of a function `h` on the faces.
  let w (x : D) : ℚ := ∑ i, ((if c i = x then 1 else 0) - if M.α (c i) = x then 1 else 0)
  have hw : (∀ x, w (M.α x) = -w x) ∧ ∀ x, birkhoffSum M.σ w (M.vertexDegree x) x = 0 := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [w, ← Finset.sum_neg_distrib, neg_sub, M.α.injective.eq_iff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [← M.α.injective.eq_iff, α_α]
    · rw [birkhoffSum_σ_vertexDegree, Finset.sum_comm]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, hc.vertexOf_α]
      rw [sub_eq_zero]
      exact (Equiv.sum_comp (finRotate n) fun i ↦
        if M.vertexOf (c i) = M.vertexOf x then (1 : ℚ) else 0).symm
  obtain ⟨h, hh⟩ := hM.exists_face_potential_iff.2 hw
  -- This function is constant along the paths that do not cross the cycle.
  intro hreach
  have hcj : w (c j) = 1 := by
    simp [w, hc.injective.eq_iff, (hc.ne_α _ _).symm, Finset.filter_eq']
  have hleft := hc.dualReachableAvoiding_faceOf (fun _ ↦ M.σ.injective.mem_periodicPts _) j i
  have hconst := (hleft.trans hreach).apply_eq (h := h)
    fun d hd ↦ by
      have hwd : w d = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [ite_eq_right, ite_eq_right, sub_zero]
        · rintro rfl
          exact hd ⟨i, by simp⟩
        · rintro rfl
          exact hd ⟨i, rfl⟩
      linarith [hh d]
  linarith [hh (c j)]

/-- **A nonempty simple cycle of a finite planar map separates its faces into two sides.** Every
face is joined either to the left side or to the right side of the cycle by a path that does not
cross the cycle, and not to both. -/
theorem dualReachableAvoiding_faceOf_α_iff_not [Finite D] (hM : M.IsPlanar)
    (hc : M.IsSimpleCycle c) (i j : Fin n) (f : M.Face) :
    M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (M.α (c i))) f ↔
      ¬ M.DualReachableAvoiding (range (M.edgeOf ∘ c)) (M.faceOf (c j)) f := by
  have hσ (i : Fin n) : c i ∈ periodicPts M.σ := M.σ.injective.mem_periodicPts _
  refine ⟨fun h h' ↦ hc.not_dualReachableAvoiding_faceOf_α hM j i (h'.trans h.symm), fun h ↦ ?_⟩
  exact (hc.dualReachableAvoiding_faceOf_α hσ i j).trans
    ((hc.dualReachableAvoiding_faceOf_or_faceOf_α hM.isConnected hσ j f).resolve_left h)

end IsSimpleCycle

end CombinatorialMap

end TauCeti
