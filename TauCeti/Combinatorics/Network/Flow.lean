/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Order.Filter.Extr
public import TauCeti.Algebra.Order.Group.ZMultiples
public import TauCeti.Combinatorics.Network.Residual
import TauCeti.Combinatorics.Network.Shift

/-!
# Bounded terminal assignments, flows, and weak duality

Let `Q` be an arrow family on a finite vertex type `V` with lower and upper bounds
`lo hi : Assignment Q K`. A *bounded `s`–`t` assignment* is an arrow assignment between the bounds
that is conserved at every vertex other than the terminals `s` and `t`; its *value* is its excess
at `t`, of either sign. An *ordinary `s`–`t` flow* for capacities `cap` is the special case with
zero lower bounds and nonnegative value. Both share the arrow assignments, excess calculus and
residual updates of `TauCeti.Combinatorics.Network.Excess` and
`TauCeti.Combinatorics.Network.Residual`.

The value of a bounded `s`–`t` assignment is the net value across every vertex set `S` containing
`s` but not `t`. This gives **weak duality**: the value is at most the cut bound
`hi(δ⁺ S) - lo(δ⁻ S)`, and for an ordinary flow at most the capacity `cap(δ⁺ S)` of the cut. A
residual `s`–`t` assignment within the residual capacities updates a bounded `s`–`t` assignment
to another one, adding the two values, and every bounded `s`–`t` assignment arises from any other
in this way. These are the steps from which the augmenting-path characterization of maximum
flows is assembled.

## Main definitions

* `TauCeti.BoundedFlow lo hi s t`: bounded `s`–`t` assignments, with value `BoundedFlow.val` and
  reindexing equivalence `BoundedFlow.congr`.
* `TauCeti.cutBound lo hi S`: the total upper bound leaving `S` minus the total lower bound
  entering `S`.
* `TauCeti.BoundedFlow.swap`: the same assignment as a bounded `t`–`s` assignment.
* `TauCeti.BoundedFlow.update`: the residual update by a residual `s`–`t` assignment.
* `TauCeti.BoundedFlow.IsMaximum` and `TauCeti.BoundedFlow.IsMinimum`: bounded assignments of
  largest and smallest value, exchanged by terminal swap.
* `TauCeti.Flow cap s t`: ordinary `s`–`t` flows for the capacities `cap`, with reindexing
  equivalence `Flow.congr`.
* `TauCeti.Flow.IsMaximum`: an ordinary `s`–`t` flow of largest value.
* `TauCeti.Flow.zero`: the zero flow for nonnegative capacities.
* `TauCeti.BoundedFlow.swapFlow`: terminal exchange, turning a capacity-feasible assignment of
  nonpositive value into an ordinary flow in the opposite direction, with value computed by
  `TauCeti.BoundedFlow.val_swapFlow`.
* `TauCeti.Flow.augment`: augmentation of a flow by a flow of its residual network.

## Main results

* `TauCeti.BoundedFlow.val_eq_arrowSum_sub`: the value is the net value across any
  terminal-separating vertex set.
* `TauCeti.BoundedFlow.val_le_cutBound` and `TauCeti.BoundedFlow.neg_cutBound_compl_le_val`:
  weak duality for bounded `s`–`t` assignments, from above and from below.
* `TauCeti.Flow.val_le_arrowSum`: weak duality for ordinary flows.
* `TauCeti.Flow.arrowSum_le_arrowSum_univ`: a flow carries at most the total capacity across any
  pair of vertex sets.
* `TauCeti.map_cutBound`: cut bounds commute with additive coefficient maps.
* `TauCeti.neg_cutBound_le_sum_excessAt` and `TauCeti.sum_excessAt_le_cutBound_compl`: cut bounds
  bound the total excess of an assignment between `lo` and `hi` on any vertex set.
* `TauCeti.BoundedFlow.cutBound_sub_val` and `TauCeti.BoundedFlow.val_eq_cutBound_iff`: the gap
  between a cut bound and the value is the residual capacity leaving the cut, so the value attains
  the cut bound exactly when no residual arrow of positive capacity leaves the cut.
* `TauCeti.BoundedFlow.val_update` and `TauCeti.BoundedFlow.exists_update_eq`: residual updates
  add values, and connect any two bounded `s`–`t` assignments.
* `TauCeti.BoundedFlow.isMaximum_update_iff` and
  `TauCeti.BoundedFlow.isMinimum_update_swap_iff`: residual updates are extremal exactly when the
  corresponding bounded residual assignments are extremal.
* `TauCeti.BoundedFlow.exists_update_eq_of_le` and
  `TauCeti.BoundedFlow.exists_update_swap_eq_of_le`: assignments above or below a given feasible
  assignment arise from ordinary flows in the two directions of its residual network.
* `TauCeti.Flow.exists_augment_eq`: every flow of at least the value of `f` is an augmentation of
  `f` by a flow of its residual network.
* `TauCeti.Flow.exists_nsmul_eq_val`: a flow with arrow values in `zmultiples d` has value
  `n • d` for a natural number `n`.
* `TauCeti.Flow.exists_nsmul_eq_val_and_nsmul_eq_arrowSum_and_le`: a compatible flow value and
  the capacity of any source--sink cut have natural multipliers `n ≤ m`.
* `TauCeti.Network.cutBound`, `TauCeti.Network.BoundedFlow`, and `TauCeti.Network.UpperFlow`: the
  signed cut function and terminal assignment types specialized to a bundled network.

## References

* R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and
  Applications*, Prentice Hall, 1993.
* J. Bang-Jensen, G. Gutin, *Digraphs: Theory, Algorithms and Applications*, second edition,
  Theorem 3.4.2 and the proof of Theorem 3.9.1.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
-/

public section

namespace TauCeti

open Finset

universe u v w

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

section BoundedFlow

variable [Fintype V] [∀ v w, Fintype (Q v w)] [AddCommGroup K]

/-- A *bounded `s`–`t` assignment* for lower and upper bounds `lo` and `hi`: an arrow assignment
between the bounds, conserved at every vertex other than `s` and `t`. There is no sign condition
on the arrow values or on the value. -/
@[ext]
structure BoundedFlow [Preorder K] (lo hi : Assignment Q K) (s t : V) where
  /-- The value on each arrow. -/
  toFun : Assignment Q K
  /-- The assignment lies between the lower and upper bounds. -/
  mem_Icc : toFun ∈ Set.Icc lo hi
  /-- The assignment is conserved at every vertex other than the terminals. -/
  conserve : ∀ v, v ≠ s → v ≠ t → excessAt toFun v = 0

/-- The *cut bound* of a vertex set `S` for lower and upper bounds `lo` and `hi`: the total upper
bound on arrows leaving `S` minus the total lower bound on arrows entering `S`. For zero lower
bounds it is the capacity of the arrows leaving `S`. -/
def cutBound [DecidableEq V] (lo hi : Assignment Q K) (S : Finset V) : K :=
  arrowSum hi S Sᶜ - arrowSum lo Sᶜ S

theorem cutBound_def [DecidableEq V] (lo hi : Assignment Q K) (S : Finset V) :
    cutBound lo hi S = arrowSum hi S Sᶜ - arrowSum lo Sᶜ S :=
  (rfl)

@[simp]
theorem cutBound_zero_left [DecidableEq V] (hi : Assignment Q K) (S : Finset V) :
    cutBound 0 hi S = arrowSum hi S Sᶜ := by
  rw [cutBound_def, arrowSum_zero, sub_zero]

/-- Cut bounds commute with additive coefficient maps. -/
theorem map_cutBound [DecidableEq V] {L F : Type*} [AddCommGroup L] [FunLike F K L]
    [AddMonoidHomClass F K L] (φ : F) (lo hi : Assignment Q K) (S : Finset V) :
    φ (cutBound lo hi S) = cutBound (lo.map φ) (hi.map φ) S := by
  rw [cutBound_def, cutBound_def, map_sub, map_arrowSum, map_arrowSum]

section Ordered

variable [Preorder K] [AddLeftMono K] [DecidableEq V] {lo hi f : Assignment Q K}

/-- An assignment between `lo` and `hi` has total excess on `S` at least minus the cut bound
of `S`. -/
theorem neg_cutBound_le_sum_excessAt (hf : f ∈ Set.Icc lo hi) (S : Finset V) :
    -cutBound lo hi S ≤ ∑ v ∈ S, excessAt f v := by
  rw [sum_excessAt_eq_arrowSum_sub, cutBound_def, neg_sub]
  exact sub_le_sub (arrowSum_mono hf.1 _ _) (arrowSum_mono hf.2 _ _)

/-- An assignment between `lo` and `hi` has total excess on `S` at most the cut bound of the
complement of `S`. -/
theorem sum_excessAt_le_cutBound_compl (hf : f ∈ Set.Icc lo hi) (S : Finset V) :
    ∑ v ∈ S, excessAt f v ≤ cutBound lo hi Sᶜ := by
  rw [sum_excessAt_eq_arrowSum_sub, cutBound_def, compl_compl]
  exact sub_le_sub (arrowSum_mono hf.2 _ _) (arrowSum_mono hf.1 _ _)

end Ordered

namespace BoundedFlow

section Preorder

variable [Preorder K] {lo hi : Assignment Q K} {s t : V}

theorem lower_le (f : BoundedFlow lo hi s t) {x y : V} (e : Q x y) : lo e ≤ f.toFun e :=
  f.mem_Icc.1 x y e

theorem le_upper (f : BoundedFlow lo hi s t) {x y : V} (e : Q x y) : f.toFun e ≤ hi e :=
  f.mem_Icc.2 x y e

/-- The *value* of a bounded `s`–`t` assignment: its excess at the sink `t`. -/
def val (f : BoundedFlow lo hi s t) : K :=
  excessAt f.toFun t

theorem val_def (f : BoundedFlow lo hi s t) : f.val = excessAt f.toFun t :=
  (rfl)

/-- The excess at the source is minus the value. -/
theorem excessAt_source (f : BoundedFlow lo hi s t) : excessAt f.toFun s = -f.val :=
  excessAt_source_eq_neg_sink f.toFun f.conserve

/-- The value of a bounded `s`–`t` assignment is the value on arrows leaving `S` minus the value
on arrows entering `S`, for every vertex set `S` containing `s` but not `t`. -/
theorem val_eq_arrowSum_sub [DecidableEq V] (f : BoundedFlow lo hi s t) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) : f.val = arrowSum f.toFun S Sᶜ - arrowSum f.toFun Sᶜ S :=
  excessAt_sink_eq_arrowSum_sub f.toFun f.conserve hs ht

/-- **Residual cut gap.** For every vertex set `S` containing `s` but not `t`, the cut bound of `S`
exceeds the value of a bounded `s`–`t` assignment by its total residual capacity on the residual
arrows leaving `S`: the room left on the arrows leaving `S` plus the room left to decrease the
arrows entering `S`. -/
theorem cutBound_sub_val [DecidableEq V] (f : BoundedFlow lo hi s t) {S : Finset V} (hs : s ∈ S)
    (ht : t ∉ S) :
    cutBound lo hi S - f.val = arrowSum (residualCapacity lo hi f.toFun) S Sᶜ := by
  rw [arrowSum_residualCapacity, arrowSum_sub, arrowSum_sub, f.val_eq_arrowSum_sub hs ht,
    cutBound_def]
  abel

/-- A bounded `s`–`t` assignment, viewed as a bounded `t`–`s` assignment. -/
def swap (f : BoundedFlow lo hi s t) : BoundedFlow lo hi t s where
  toFun := f.toFun
  mem_Icc := f.mem_Icc
  conserve v hvt hvs := f.conserve v hvs hvt

@[simp]
theorem swap_toFun (f : BoundedFlow lo hi s t) : f.swap.toFun = f.toFun :=
  (rfl)

@[simp]
theorem swap_swap (f : BoundedFlow lo hi s t) : f.swap.swap = f :=
  (rfl)

/-- Exchanging the terminals negates the value. -/
@[simp]
theorem val_swap (f : BoundedFlow lo hi s t) : f.swap.val = -f.val := by
  rw [val_def, swap_toFun, excessAt_source]

/-- A bounded assignment whose terminals coincide has value zero. -/
theorem val_eq_zero_of_eq (hst : s = t) (f : BoundedFlow lo hi s t) : f.val = 0 := by
  subst hst
  rw [val_def, ← sum_excessAt f.toFun, Fintype.sum_eq_single s fun v hv ↦ f.conserve v hv hv]

/-- The excess of a bounded terminal assignment is concentrated at its terminals, with demand
`f.val` at the sink and supply `f.val` at the source. This also holds for coinciding terminals. -/
theorem excessAt_eq_single_sub_single [DecidableEq V] (f : BoundedFlow lo hi s t) :
    excessAt f.toFun = Pi.single t f.val - Pi.single s f.val := by
  ext v
  by_cases hst : s = t
  · subst t
    by_cases hv : v = s
    · subst v
      simp [← val_def, val_eq_zero_of_eq rfl]
    · simp [f.conserve v hv hv]
  · by_cases hvs : v = s
    · subst v
      simp [f.excessAt_source, hst]
    · by_cases hvt : v = t
      · subst v
        simp [← val_def, hvs]
      · simp [f.conserve v hvs hvt, hvs, hvt]

/-- Reindex a bounded terminal assignment along equalities of bounds and terminals. -/
def congr {lo' hi' : Assignment Q K} {s' t' : V} (hlo : lo = lo') (hhi : hi = hi')
    (hs : s = s') (ht : t = t') : BoundedFlow lo hi s t ≃ BoundedFlow lo' hi' s' t' where
  toFun f :=
    { toFun := f.toFun
      mem_Icc := hlo ▸ hhi ▸ f.mem_Icc
      conserve v hvs hvt := f.conserve v (hs ▸ hvs) (ht ▸ hvt) }
  invFun f :=
    { toFun := f.toFun
      mem_Icc := hlo.symm ▸ hhi.symm ▸ f.mem_Icc
      conserve v hvs hvt := f.conserve v (hs.symm ▸ hvs) (ht.symm ▸ hvt) }
  left_inv _ := BoundedFlow.ext rfl
  right_inv _ := BoundedFlow.ext rfl

@[simp]
theorem congr_apply_toFun {lo' hi' : Assignment Q K} {s' t' : V} (hlo : lo = lo') (hhi : hi = hi')
    (hs : s = s') (ht : t = t') (f : BoundedFlow lo hi s t) :
    (BoundedFlow.congr hlo hhi hs ht f).toFun = f.toFun :=
  (rfl)

@[simp]
theorem congr_symm {lo' hi' : Assignment Q K} {s' t' : V} (hlo : lo = lo') (hhi : hi = hi')
    (hs : s = s') (ht : t = t') :
    (BoundedFlow.congr hlo hhi hs ht).symm =
      BoundedFlow.congr hlo.symm hhi.symm hs.symm ht.symm :=
  (rfl)

@[simp]
theorem congr_refl :
    BoundedFlow.congr (rfl : lo = lo) (rfl : hi = hi) (rfl : s = s) (rfl : t = t) =
      Equiv.refl _ :=
  (rfl)

@[simp]
theorem val_congr {lo' hi' : Assignment Q K} {s' t' : V} (hlo : lo = lo') (hhi : hi = hi')
    (hs : s = s') (ht : t = t') (f : BoundedFlow lo hi s t) :
    (BoundedFlow.congr hlo hhi hs ht f).val = f.val := by
  subst ht
  rw [val_def, val_def, congr_apply_toFun]

end Preorder

section Ordered

variable [Preorder K] [AddLeftMono K] {lo hi : Assignment Q K} {s t : V}

/-- **Weak duality.** The value of a bounded `s`–`t` assignment is at most the cut bound of every
vertex set containing `s` but not `t`. -/
theorem val_le_cutBound [DecidableEq V] (f : BoundedFlow lo hi s t) {S : Finset V} (hs : s ∈ S)
    (ht : t ∉ S) : f.val ≤ cutBound lo hi S := by
  rw [f.val_eq_arrowSum_sub hs ht, cutBound_def]
  exact sub_le_sub (arrowSum_mono f.mem_Icc.2 _ _) (arrowSum_mono f.mem_Icc.1 _ _)

/-- **Weak duality from below.** The value of a bounded `s`–`t` assignment is at least minus the
cut bound of the complement of every vertex set containing `s` but not `t`, that is, at least the
total lower bound leaving the set minus the total upper bound entering it. -/
theorem neg_cutBound_compl_le_val [DecidableEq V] (f : BoundedFlow lo hi s t) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) : -cutBound lo hi Sᶜ ≤ f.val := by
  rw [f.val_eq_arrowSum_sub hs ht, cutBound_def, compl_compl, neg_sub]
  exact sub_le_sub (arrowSum_mono f.mem_Icc.1 _ _) (arrowSum_mono f.mem_Icc.2 _ _)

/-- The terminal excess of a bounded assignment satisfies the incoming cut inequality on every
vertex set, whether or not it separates the terminals. -/
theorem terminal_excess_add_arrowSum_le [DecidableEq V] (f : BoundedFlow lo hi s t)
    (S : Finset V) :
    ((if t ∈ S then f.val else 0) - (if s ∈ S then f.val else 0)) +
      arrowSum lo S Sᶜ ≤ arrowSum hi Sᶜ S := by
  have h := ExcessFlow.sum_add_arrowSum_le
    (⟨f.toFun, f.mem_Icc, rfl⟩ : ExcessFlow lo hi (excessAt f.toFun)) S
  simpa only [f.excessAt_eq_single_sub_single, Pi.sub_apply, sum_sub_distrib,
    sum_pi_single'] using h

/-- A value between two feasible terminal values satisfies every incoming cut inequality for
its terminal demand. -/
theorem sum_single_sub_single_add_arrowSum_le [DecidableEq V]
    (f g : BoundedFlow lo hi s t) {q : K} (hfq : f.val ≤ q) (hqg : q ≤ g.val)
    (S : Finset V) :
    (∑ v ∈ S, (Pi.single t q - Pi.single s q : V → K) v) + arrowSum lo S Sᶜ ≤
      arrowSum hi Sᶜ S := by
  have hf := f.terminal_excess_add_arrowSum_le S
  have hg := g.terminal_excess_add_arrowSum_le S
  simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single']
  by_cases hs : s ∈ S <;> by_cases ht : t ∈ S <;>
    simp only [hs, ht, ↓reduceIte, sub_self, zero_sub, sub_zero, zero_add] at *
  · exact hf
  · exact (add_le_add (neg_le_neg_iff.mpr hfq) le_rfl).trans hf
  · exact (add_le_add hqg le_rfl).trans hg
  · exact hf

/-- The *residual update* of a bounded `s`–`t` assignment `f` by a residual `s`–`t` assignment `r`
between zero and the residual capacities of `f`: the value on an arrow `e` becomes
`f e + r e⁺ - r e⁻`. -/
def update (f : BoundedFlow lo hi s t)
    (r : BoundedFlow 0 (residualCapacity lo hi f.toFun) s t) : BoundedFlow lo hi s t where
  toFun := residualUpdate f.toFun r.toFun
  mem_Icc := residualUpdate_mem_Icc r.mem_Icc
  conserve v hvs hvt := by
    rw [excessAt_residualUpdate, f.conserve v hvs hvt, r.conserve v hvs hvt, add_zero]

@[simp]
theorem update_toFun (f : BoundedFlow lo hi s t)
    (r : BoundedFlow 0 (residualCapacity lo hi f.toFun) s t) :
    (f.update r).toFun = residualUpdate f.toFun r.toFun :=
  (rfl)

/-- A residual update adds the value of the residual assignment. -/
@[simp]
theorem val_update (f : BoundedFlow lo hi s t)
    (r : BoundedFlow 0 (residualCapacity lo hi f.toFun) s t) :
    (f.update r).val = f.val + r.val := by
  rw [val_def, update_toFun, excessAt_residualUpdate, val_def, val_def]

/-- Swapping the terminals before and after a residual update gives the update by the residual
assignment with its terminals swapped. -/
theorem update_swap_eq_swap_update (f : BoundedFlow lo hi s t)
    (r : BoundedFlow 0 (residualCapacity lo hi f.toFun) t s) :
    f.update r.swap =
      (f.swap.update (r.congr rfl
        (congrArg (residualCapacity lo hi) (swap_toFun f).symm) rfl rfl)).swap := by
  apply BoundedFlow.ext
  simp only [update_toFun, swap_toFun, congr_apply_toFun]

end Ordered

/-- A bounded `s`–`t` assignment attains the cut bound of a vertex set `S` containing `s` but not
`t` exactly when every residual arrow leaving `S` has zero residual capacity. -/
theorem val_eq_cutBound_iff [PartialOrder K] [IsOrderedAddMonoid K] [DecidableEq V]
    {lo hi : Assignment Q K} {s t : V} (f : BoundedFlow lo hi s t) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) :
    f.val = cutBound lo hi S ↔
      ∀ v ∈ S, ∀ w ∉ S, ∀ e : ResidualHom Q v w, residualCapacity lo hi f.toFun e = 0 := by
  rw [eq_comm, ← sub_eq_zero, f.cutBound_sub_val hs ht,
    arrowSum_eq_zero_iff_of_nonneg (residualCapacity_nonneg f.mem_Icc)]
  simp only [mem_compl]

/-- Every bounded `s`–`t` assignment `g` is a residual update of any other one `f`, by a residual
`s`–`t` assignment, necessarily of value `g.val - f.val`. -/
theorem exists_update_eq [Lattice K] [IsOrderedAddMonoid K] {lo hi : Assignment Q K} {s t : V}
    (f g : BoundedFlow lo hi s t) :
    ∃ r : BoundedFlow 0 (residualCapacity lo hi f.toFun) s t, f.update r = g := by
  obtain ⟨r, hr, hfr⟩ := exists_residualUpdate_eq f.mem_Icc g.mem_Icc
  refine ⟨⟨r, hr, fun v hvs hvt ↦ ?_⟩, BoundedFlow.ext hfr⟩
  have hv := congrArg (excessAt · v) hfr
  rwa [excessAt_residualUpdate, f.conserve v hvs hvt, g.conserve v hvs hvt, zero_add] at hv

section Preorder

variable [Preorder K] {lo hi : Assignment Q K} {s t : V}

/-- A bounded `s`–`t` assignment is *maximum* when it maximizes the value among all bounded
`s`–`t` assignments for the same bounds. -/
def IsMaximum (f : BoundedFlow lo hi s t) : Prop :=
  IsMaxOn val Set.univ f

/-- A bounded `s`–`t` assignment `f` is maximum exactly when every bounded `s`–`t` assignment for
the same bounds has value at most `f.val`. -/
theorem isMaximum_iff {f : BoundedFlow lo hi s t} :
    f.IsMaximum ↔ ∀ g : BoundedFlow lo hi s t, g.val ≤ f.val :=
  isMaxOn_univ_iff

/-- When the terminals coincide, every bounded assignment is maximum. -/
theorem isMaximum_of_eq (hst : s = t) (f : BoundedFlow lo hi s t) : f.IsMaximum :=
  isMaximum_iff.2 fun g ↦ (val_eq_zero_of_eq hst g).trans_le (val_eq_zero_of_eq hst f).ge

/-- A bounded terminal assignment is minimum when no other feasible assignment has smaller
terminal value. No sign condition is imposed on that value. -/
def IsMinimum (f : BoundedFlow lo hi s t) : Prop :=
  IsMinOn val Set.univ f

/-- A bounded `s`–`t` assignment `f` is minimum exactly when every bounded `s`–`t` assignment for
the same bounds has value at least `f.val`. -/
theorem isMinimum_iff {f : BoundedFlow lo hi s t} :
    f.IsMinimum ↔ ∀ g : BoundedFlow lo hi s t, f.val ≤ g.val :=
  isMinOn_univ_iff

/-- When the terminals coincide, every bounded assignment is minimum. -/
theorem isMinimum_of_eq (hst : s = t) (f : BoundedFlow lo hi s t) : f.IsMinimum :=
  isMinimum_iff.2 fun g ↦ (val_eq_zero_of_eq hst f).trans_le (val_eq_zero_of_eq hst g).ge

@[simp]
theorem isMaximum_congr_iff {lo' hi' : Assignment Q K} {s' t' : V} (hlo : lo = lo')
    (hhi : hi = hi') (hs : s = s') (ht : t = t') (f : BoundedFlow lo hi s t) :
    (BoundedFlow.congr hlo hhi hs ht f).IsMaximum ↔ f.IsMaximum := by
  rw [isMaximum_iff, isMaximum_iff, ← (BoundedFlow.congr hlo hhi hs ht).forall_congr_right]
  simp

@[simp]
theorem isMinimum_congr_iff {lo' hi' : Assignment Q K} {s' t' : V} (hlo : lo = lo')
    (hhi : hi = hi') (hs : s = s') (ht : t = t') (f : BoundedFlow lo hi s t) :
    (BoundedFlow.congr hlo hhi hs ht f).IsMinimum ↔ f.IsMinimum := by
  rw [isMinimum_iff, isMinimum_iff, ← (BoundedFlow.congr hlo hhi hs ht).forall_congr_right]
  simp

end Preorder

/-- All minimum bounded terminal assignments have the same value. -/
theorem IsMinimum.val_eq [PartialOrder K] {lo hi : Assignment Q K} {s t : V}
    {f g : BoundedFlow lo hi s t} (hf : f.IsMinimum) (hg : g.IsMinimum) : f.val = g.val :=
  le_antisymm (isMinimum_iff.1 hf g) (isMinimum_iff.1 hg f)

/-- All maximum bounded `s`–`t` assignments have the same value. -/
theorem IsMaximum.val_eq [PartialOrder K] {lo hi : Assignment Q K} {s t : V}
    {f g : BoundedFlow lo hi s t} (hf : f.IsMaximum) (hg : g.IsMaximum) : f.val = g.val :=
  le_antisymm (isMaximum_iff.1 hg f) (isMaximum_iff.1 hf g)

section Ordered

variable [Preorder K] [AddLeftMono K] {lo hi : Assignment Q K} {s t : V}

/-- Exchanging the terminals exchanges minimum and maximum assignments. -/
@[simp]
theorem isMaximum_swap (f : BoundedFlow lo hi s t) : f.swap.IsMaximum ↔ f.IsMinimum := by
  rw [isMaximum_iff, isMinimum_iff]
  constructor
  · intro h g
    simpa using h g.swap
  · intro h g
    rw [val_swap]
    exact le_neg.1 (by simpa using h g.swap)

/-- Exchanging the terminals exchanges maximum and minimum assignments. -/
@[simp]
theorem isMinimum_swap (f : BoundedFlow lo hi s t) : f.swap.IsMinimum ↔ f.IsMaximum := by
  rw [← isMaximum_swap, swap_swap]

/-- A bounded `s`–`t` assignment whose value equals minus the cut bound of the complement of a
vertex set containing `s` but not `t` is minimum. -/
theorem isMinimum_of_val_eq_neg_cutBound_compl [DecidableEq V]
    (f : BoundedFlow lo hi s t) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S)
    (h : f.val = -cutBound lo hi Sᶜ) : f.IsMinimum :=
  isMinimum_iff.2 fun g ↦ h ▸ g.neg_cutBound_compl_le_val hs ht

/-- A bounded `s`–`t` assignment whose value equals the cut bound of a vertex set containing `s`
but not `t` is maximum. -/
theorem isMaximum_of_val_eq_cutBound [DecidableEq V] (f : BoundedFlow lo hi s t) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) (h : f.val = cutBound lo hi S) : f.IsMaximum :=
  isMaximum_iff.2 fun g ↦ h ▸ g.val_le_cutBound hs ht

end Ordered

section Lattice

variable [Lattice K] [IsOrderedAddMonoid K] {lo hi : Assignment Q K} {s t : V}

/-- Updating a bounded assignment by a bounded residual assignment gives a maximum assignment
exactly when the residual assignment is maximum. -/
@[simp]
theorem isMaximum_update_iff (f : BoundedFlow lo hi s t)
    (r : BoundedFlow 0 (residualCapacity lo hi f.toFun) s t) :
    (f.update r).IsMaximum ↔ r.IsMaximum := by
  rw [isMaximum_iff, isMaximum_iff]
  constructor
  · intro h q
    simpa only [val_update, add_le_add_iff_left] using h (f.update q)
  · intro h g
    obtain ⟨q, hq⟩ := f.exists_update_eq g
    rw [← hq, val_update, val_update]
    exact add_le_add le_rfl (h q)

/-- Updating a bounded assignment by a reverse bounded residual assignment gives a minimum
assignment exactly when the reverse residual assignment is maximum. -/
@[simp]
theorem isMinimum_update_swap_iff (f : BoundedFlow lo hi s t)
    (r : BoundedFlow 0 (residualCapacity lo hi f.toFun) t s) :
    (f.update r.swap).IsMinimum ↔ r.IsMaximum := by
  rw [← isMaximum_swap, update_swap_eq_swap_update, swap_swap, isMaximum_update_iff,
    isMaximum_congr_iff]

end Lattice

end BoundedFlow

/-! ### Ordinary flows -/

section Flow

variable [Preorder K]

/-- An *ordinary `s`–`t` flow* for the capacities `cap`: a bounded `s`–`t` assignment with zero
lower bounds, so with `0 ≤ f e ≤ cap e` on every arrow, whose value is nonnegative. -/
@[ext]
structure Flow (cap : Assignment Q K) (s t : V) extends BoundedFlow 0 cap s t where
  /-- The excess at the sink, which is the value of the flow, is nonnegative. -/
  excessAt_sink_nonneg : 0 ≤ excessAt toFun t

namespace Flow

variable {cap : Assignment Q K} {s t : V}

/-- The zero flow for nonnegative capacities. -/
def zero (hcap : 0 ≤ cap) : Flow cap s t where
  toFun := 0
  mem_Icc := ⟨le_rfl, hcap⟩
  conserve v _ _ := excessAt_zero_apply v
  excessAt_sink_nonneg := (excessAt_zero_apply t).ge

@[simp]
theorem zero_toFun (hcap : 0 ≤ cap) : (zero hcap : Flow cap s t).toFun = 0 :=
  (rfl)

@[simp]
theorem val_zero (hcap : 0 ≤ cap) : (zero hcap : Flow cap s t).val = 0 := by
  rw [BoundedFlow.val_def, zero_toFun, excessAt_zero_apply]

theorem nonneg (f : Flow cap s t) {x y : V} (e : Q x y) : 0 ≤ f.toFun e :=
  f.lower_le e

theorem val_nonneg (f : Flow cap s t) : 0 ≤ f.val :=
  f.excessAt_sink_nonneg

/-- Ordinary `s`–`t` flows are the bounded `s`–`t` assignments with zero lower bounds and
nonnegative value. -/
def equivBoundedFlow : Flow cap s t ≃ {f : BoundedFlow 0 cap s t // 0 ≤ f.val} where
  toFun f := ⟨f.toBoundedFlow, f.val_nonneg⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivBoundedFlow_apply (f : Flow cap s t) :
    (equivBoundedFlow f : BoundedFlow 0 cap s t) = f.toBoundedFlow :=
  (rfl)

@[simp]
theorem toBoundedFlow_equivBoundedFlow_symm_apply (f : {f : BoundedFlow 0 cap s t // 0 ≤ f.val}) :
    (equivBoundedFlow.symm f).toBoundedFlow = f :=
  (rfl)

/-- Reindex an ordinary flow along equalities of capacities and terminals. -/
def congr {cap' : Assignment Q K} {s' t' : V} (hcap : cap = cap') (hs : s = s') (ht : t = t') :
    Flow cap s t ≃ Flow cap' s' t' where
  toFun f :=
    { toBoundedFlow := f.toBoundedFlow.congr rfl hcap hs ht
      excessAt_sink_nonneg := ht ▸ f.excessAt_sink_nonneg }
  invFun f :=
    { toBoundedFlow := f.toBoundedFlow.congr rfl hcap.symm hs.symm ht.symm
      excessAt_sink_nonneg := ht.symm ▸ f.excessAt_sink_nonneg }
  left_inv _ := Flow.ext rfl
  right_inv _ := Flow.ext rfl

@[simp]
theorem toBoundedFlow_congr {cap' : Assignment Q K} {s' t' : V} (hcap : cap = cap') (hs : s = s')
    (ht : t = t') (f : Flow cap s t) :
    (Flow.congr hcap hs ht f).toBoundedFlow = f.toBoundedFlow.congr rfl hcap hs ht :=
  (rfl)

@[simp]
theorem congr_symm {cap' : Assignment Q K} {s' t' : V} (hcap : cap = cap') (hs : s = s')
    (ht : t = t') :
    (Flow.congr hcap hs ht).symm = Flow.congr hcap.symm hs.symm ht.symm :=
  (rfl)

@[simp]
theorem congr_refl :
    Flow.congr (rfl : cap = cap) (rfl : s = s) (rfl : t = t) = Equiv.refl _ :=
  (rfl)

/-- An ordinary `s`–`t` flow is *maximum* when it maximizes the value among all ordinary `s`–`t`
flows for the same capacities. -/
def IsMaximum (f : Flow cap s t) : Prop :=
  IsMaxOn (fun g : Flow cap s t ↦ g.val) Set.univ f

/-- An ordinary `s`–`t` flow `f` is maximum exactly when every ordinary `s`–`t` flow for the same
capacities has value at most `f.val`. -/
theorem isMaximum_iff {f : Flow cap s t} : f.IsMaximum ↔ ∀ g : Flow cap s t, g.val ≤ f.val :=
  isMaxOn_univ_iff

@[simp]
theorem isMaximum_congr_iff {cap' : Assignment Q K} {s' t' : V} (hcap : cap = cap') (hs : s = s')
    (ht : t = t') (f : Flow cap s t) :
    (Flow.congr hcap hs ht f).IsMaximum ↔ f.IsMaximum := by
  rw [isMaximum_iff, isMaximum_iff, ← (Flow.congr hcap hs ht).forall_congr_right]
  simp

end Flow

end Flow

namespace Flow

/-- An ordinary flow is maximum among ordinary flows exactly when it is maximum among all bounded
assignments with zero lower bounds: a bounded assignment of larger value has positive value, so it
is itself an ordinary flow. -/
@[simp]
theorem isMaximum_toBoundedFlow [LinearOrder K] {cap : Assignment Q K} {s t : V}
    (f : Flow cap s t) : f.toBoundedFlow.IsMaximum ↔ f.IsMaximum := by
  rw [BoundedFlow.isMaximum_iff, isMaximum_iff]
  refine ⟨fun hf g ↦ hf g.toBoundedFlow, fun hf g ↦ le_of_not_gt fun hg ↦ ?_⟩
  have hg₀ : 0 ≤ excessAt g.toFun t := by
    rw [← BoundedFlow.val_def]
    exact f.val_nonneg.trans hg.le
  exact (hf ⟨g, hg₀⟩).not_gt hg

end Flow

section Ordered

variable [Preorder K] [AddLeftMono K]

/-- **Terminal exchange.** A capacity-feasible `s`–`t` assignment of nonpositive value is an
ordinary `t`–`s` flow, with the same arrow values and the opposite value. -/
def BoundedFlow.swapFlow {cap : Assignment Q K} {s t : V} (f : BoundedFlow 0 cap s t)
    (hf : f.val ≤ 0) : Flow cap t s where
  toBoundedFlow := f.swap
  excessAt_sink_nonneg := by
    rw [← BoundedFlow.val_def, BoundedFlow.val_swap]
    exact neg_nonneg.mpr hf

@[simp]
theorem BoundedFlow.toBoundedFlow_swapFlow {cap : Assignment Q K} {s t : V}
    (f : BoundedFlow 0 cap s t) (hf : f.val ≤ 0) : (f.swapFlow hf).toBoundedFlow = f.swap :=
  (rfl)

/-- Terminal exchange negates the value of a capacity-feasible assignment. -/
theorem BoundedFlow.val_swapFlow {cap : Assignment Q K} {s t : V}
    (f : BoundedFlow 0 cap s t) (hf : f.val ≤ 0) : (f.swapFlow hf).val = -f.val := by
  simp only [BoundedFlow.toBoundedFlow_swapFlow, BoundedFlow.val_swap]

namespace BoundedFlow

variable {lo hi : Assignment Q K} {s t : V}

/-- Augment a bounded terminal assignment by an ordinary flow in its residual network. -/
def augment (f : BoundedFlow lo hi s t)
    (r : Flow (residualCapacity lo hi f.toFun) s t) : BoundedFlow lo hi s t :=
  f.update r.toBoundedFlow

/-- Residual augmentation uses the residual update on the underlying assignments. -/
@[simp]
theorem augment_toFun (f : BoundedFlow lo hi s t)
    (r : Flow (residualCapacity lo hi f.toFun) s t) :
    (f.augment r).toFun = residualUpdate f.toFun r.toFun :=
  f.update_toFun r.toBoundedFlow

/-- Residual augmentation adds the value of the residual flow. -/
@[simp]
theorem val_augment (f : BoundedFlow lo hi s t)
    (r : Flow (residualCapacity lo hi f.toFun) s t) :
    (f.augment r).val = f.val + r.val :=
  f.val_update r.toBoundedFlow

/-- Diminish a bounded terminal assignment by augmenting toward its source in the residual
network. -/
def diminish (f : BoundedFlow lo hi s t)
    (r : Flow (residualCapacity lo hi f.toFun) t s) : BoundedFlow lo hi s t :=
  f.update r.toBoundedFlow.swap

/-- Residual diminution uses the residual update on the underlying assignments. -/
@[simp]
theorem diminish_toFun (f : BoundedFlow lo hi s t)
    (r : Flow (residualCapacity lo hi f.toFun) t s) :
    (f.diminish r).toFun = residualUpdate f.toFun r.toFun := by
  rw [diminish, update_toFun, swap_toFun]

/-- Residual diminution subtracts the value of the reverse residual flow. -/
@[simp]
theorem val_diminish (f : BoundedFlow lo hi s t)
    (r : Flow (residualCapacity lo hi f.toFun) t s) :
    (f.diminish r).val = f.val - r.val := by
  rw [diminish, val_update, val_swap]
  abel

end BoundedFlow

namespace Flow

variable {cap : Assignment Q K} {s t : V}

/-- **Weak duality.** The value of an ordinary `s`–`t` flow is at most the total capacity of the
arrows leaving any vertex set containing `s` but not `t`. -/
theorem val_le_arrowSum [DecidableEq V] (f : Flow cap s t) {S : Finset V} (hs : s ∈ S)
    (ht : t ∉ S) : f.val ≤ arrowSum cap S Sᶜ :=
  calc f.val ≤ cutBound 0 cap S := f.toBoundedFlow.val_le_cutBound hs ht
    _ = arrowSum cap S Sᶜ := cutBound_zero_left cap S

/-- The *augmentation* of an ordinary `s`–`t` flow `f` by an ordinary `s`–`t` flow `r` of its
residual network: the residual update of `f` by `r`. -/
def augment (f : Flow cap s t) (r : Flow (residualCapacity 0 cap f.toFun) s t) :
    Flow cap s t where
  toBoundedFlow := f.update r.toBoundedFlow
  excessAt_sink_nonneg := by
    rw [← BoundedFlow.val_def, BoundedFlow.val_update]
    exact add_nonneg f.val_nonneg r.val_nonneg

@[simp]
theorem toBoundedFlow_augment (f : Flow cap s t) (r : Flow (residualCapacity 0 cap f.toFun) s t) :
    (f.augment r).toBoundedFlow = f.update r.toBoundedFlow :=
  (rfl)

end Flow

end Ordered

/-- The value of an ordinary flow on the arrows from any vertex set to any other is at most the
total capacity of all arrows. -/
theorem Flow.arrowSum_le_arrowSum_univ [PartialOrder K] [IsOrderedAddMonoid K]
    {cap : Assignment Q K} {s t : V} (f : Flow cap s t) (S T : Finset V) :
    arrowSum f.toFun S T ≤ arrowSum cap univ univ :=
  calc arrowSum f.toFun S T ≤ arrowSum f.toFun univ univ :=
        (arrowSum_mono_left f.mem_Icc.1 (subset_univ S) T).trans
          (arrowSum_mono_right f.mem_Icc.1 univ (subset_univ T))
    _ ≤ arrowSum cap univ univ := arrowSum_mono f.mem_Icc.2 univ univ

/-- Every bounded `s`–`t` assignment `g` whose value is at least that of `f` is the residual
update of `f` by an ordinary `s`–`t` flow. -/
theorem BoundedFlow.exists_update_eq_of_le [Lattice K] [IsOrderedAddMonoid K]
    {lo hi : Assignment Q K} {s t : V} (f g : BoundedFlow lo hi s t) (hfg : f.val ≤ g.val) :
    ∃ r : Flow (residualCapacity lo hi f.toFun) s t, f.update r.toBoundedFlow = g := by
  obtain ⟨r, hr⟩ := f.exists_update_eq g
  have hval : r.val = g.val - f.val := by
    rw [← hr, BoundedFlow.val_update, add_sub_cancel_left]
  refine ⟨⟨r, ?_⟩, hr⟩
  rw [← BoundedFlow.val_def, hval]
  exact sub_nonneg.mpr hfg

/-- Every bounded `s`–`t` assignment `g` whose value is at most that of `f` is the residual
update of `f` by an ordinary `t`–`s` flow, viewed with its terminals exchanged. -/
theorem BoundedFlow.exists_update_swap_eq_of_le [Lattice K] [IsOrderedAddMonoid K]
    {lo hi : Assignment Q K} {s t : V} (f g : BoundedFlow lo hi s t) (hgf : g.val ≤ f.val) :
    ∃ r : Flow (residualCapacity lo hi f.toFun) t s,
      f.update r.toBoundedFlow.swap = g := by
  obtain ⟨r, hr⟩ := f.swap.exists_update_eq_of_le g.swap (by simpa using neg_le_neg hgf)
  refine ⟨r, (f.update_swap_eq_swap_update r.toBoundedFlow).trans ?_⟩
  exact congrArg BoundedFlow.swap hr

/-- Every ordinary `s`–`t` flow `g` of value at least that of `f` is the augmentation of `f` by an
ordinary `s`–`t` flow of the residual network of `f`, necessarily of value `g.val - f.val`. -/
theorem Flow.exists_augment_eq [Lattice K] [IsOrderedAddMonoid K] {cap : Assignment Q K}
    {s t : V} (f g : Flow cap s t) (hfg : f.val ≤ g.val) :
    ∃ r : Flow (residualCapacity 0 cap f.toFun) s t, f.augment r = g := by
  obtain ⟨r, hr⟩ := f.toBoundedFlow.exists_update_eq_of_le g.toBoundedFlow hfg
  exact ⟨r, Flow.ext (congrArg BoundedFlow.toFun hr)⟩

/-- For `0 < d`, an ordinary flow with arrow values in `zmultiples d` has value `n • d` for a
natural number `n`. -/
theorem Flow.exists_nsmul_eq_val [Preorder K] [AddLeftMono K] {cap : Assignment Q K}
    {s t : V} {d : K} (hd : 0 < d) {f : Flow cap s t}
    (hf : ∀ ⦃v w⦄ (e : Q v w), f.toFun e ∈ AddSubgroup.zmultiples d) :
    ∃ n : ℕ, n • d = f.val :=
  exists_nsmul_eq_of_nonneg_of_mem_zmultiples hd f.val_nonneg <| by
    rw [BoundedFlow.val_def]
    exact excessAt_mem hf t

/-- For positive `d`, a flow whose capacities and arrow values lie in `zmultiples d` has value
`n • d`, while the capacity of any source--sink cut is `m • d`, for natural numbers `n ≤ m`.
When `s ≠ t`, taking the cut `{s}` bounds the multiplier of the flow value by that of the total
capacity leaving the source. -/
theorem Flow.exists_nsmul_eq_val_and_nsmul_eq_arrowSum_and_le [Preorder K] [AddLeftMono K]
    [DecidableEq V] {cap : Assignment Q K} {s t : V} {d : K} (hd : 0 < d)
    (hcap : ∀ ⦃v w⦄ (e : Q v w), cap e ∈ AddSubgroup.zmultiples d) {f : Flow cap s t}
    (hf : ∀ ⦃v w⦄ (e : Q v w), f.toFun e ∈ AddSubgroup.zmultiples d) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) :
    ∃ n m : ℕ, n • d = f.val ∧ m • d = arrowSum cap S Sᶜ ∧ n ≤ m := by
  have hcap_nonneg : 0 ≤ cap := fun v w e ↦
    (f.mem_Icc.1 v w e).trans (f.mem_Icc.2 v w e)
  obtain ⟨n, hn⟩ := f.exists_nsmul_eq_val hd hf
  obtain ⟨m, hm⟩ := exists_nsmul_eq_arrowSum hd hcap_nonneg hcap S Sᶜ
  refine ⟨n, m, hn, hm, (nsmul_strictMono_of_pos hd).le_iff_le.mp ?_⟩
  rw [hn, hm]
  exact f.val_le_arrowSum hs ht

end BoundedFlow

/-! ### Network abbreviations -/

namespace Network

variable [Fintype V]

/-- The upper cut bound of a network: upper bounds leaving `S` minus lower bounds entering `S`. -/
abbrev cutBound [AddCommGroup K] [LE K] (N : Network K V)
    [∀ x y, Fintype (N.Hom x y)] [DecidableEq V] (S : Finset V) : K :=
  TauCeti.cutBound N.lower N.upper S

variable [AddCommGroup K] [Preorder K]

/-- The bounded `s`–`t` assignments of a network, respecting both its lower and upper bounds. -/
abbrev BoundedFlow (N : Network K V) [∀ x y, Fintype (N.Hom x y)] (s t : V) :=
  TauCeti.BoundedFlow N.lower N.upper s t

/-- The ordinary `s`–`t` flows against the upper bounds of a network. The lower bounds are
ignored, so this is the flow type of `N` only when its lower bounds vanish, as for networks built
by `Network.ofCapacity`. -/
abbrev UpperFlow (N : Network K V) [∀ x y, Fintype (N.Hom x y)] (s t : V) :=
  TauCeti.Flow N.upper s t

end Network

end TauCeti
