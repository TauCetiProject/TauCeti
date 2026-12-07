/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Circular
public import Mathlib.Order.Circular.ZMod
import Mathlib.Data.Set.Card

/-!
# The cyclic successor in a finite subset of a circular order

In a circularly ordered type `α`, such as the circle `AddCircle p` read in the positive direction,
every point `x` of a finite set `s` has a next point of `s`: the point `y` of `s` such that no point
of `s` lies strictly between `x` and `y`. When `s` has at least two points, `y` is the unique such
point different from `x`; when `s` is a single point, it is `x` itself. This file constructs this
successor map as a permutation `Set.cyclicSucc s` of `s` and shows that it runs once through all of
`s`: it is a single cycle on `s`.

This is how the intersection points on an oriented circle are put in cyclic order, for instance the
points where an attaching circle of a Heegaard diagram meets the curves of the other family.

## Main declarations

* `TauCeti.sbtw_or_sbtw_of_ne`: of three distinct points, the middle one lies strictly between
  the other two in one of the two cyclic orders.
* `Set.cyclicSucc`: the cyclic successor in a finite set, as a permutation of the set.
* `Set.sbtw_cyclicSucc_of_ne`: the successor of `x` lies strictly between `x` and any other
  point of `s` that is not the successor.
* `Set.cyclicSucc_eq_iff`: `y` is the successor of `x` exactly when no point of `s` lies strictly
  between `x` and `y`, and `y ≠ x` unless `s` has at most one point.
* `Set.not_sbtw_cyclicSucc` and `Set.cyclicSucc_eq_self_iff`: the two halves of this
  characterization for the successor itself.
* `Set.cyclicSucc_symm_eq_iff`: the same characterization of the cyclic predecessor.
* `Set.isCycleOn_cyclicSucc`: the successor is a single cycle on `s`.
* `Set.cyclicSucc_univ_fin`: in `Fin n` with its circular order, the successor in the whole type
  is `finRotate n`.
-/

public section

variable {α : Type*} [CircularOrder α]

namespace TauCeti

/-- Of three distinct points of a circular order, `b` lies strictly between `a` and `c` either in
the order `a, b, c` or in the order `c, b, a`. -/
theorem sbtw_or_sbtw_of_ne {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    sbtw a b c ∨ sbtw c b a := by
  rcases btw_total a b c with h | h
  · refine .inl (sbtw_of_btw_not_btw h fun h' => ?_)
    rcases h.antisymm h' with h | h | h
    exacts [hab h, hbc h, hca h]
  · refine .inr (sbtw_of_btw_not_btw h fun h' => ?_)
    rcases h.antisymm h' with h | h | h
    exacts [hbc h.symm, hab h.symm, hca h.symm]

end TauCeti

open TauCeti

namespace Set

variable (s : Set α) [Finite s]

/-- Every point `x` of a finite set `s` has a successor `y` in `s`: no point of `s` lies strictly
between `x` and `y`, and `y` differs from `x` unless `s` has at most one point. -/
private theorem exists_cyclicSucc_spec (x : s) :
    ∃ y : s, (y = x → s.Subsingleton) ∧ ∀ z ∈ s, ¬sbtw (x : α) z y := by
  by_cases h : ∃ y : s, y ≠ x
  · -- Among the points of `s` other than `x`, take one that is minimal for the order `sbtw x`.
    let r : {y : s // y ≠ x} → {y : s // y ≠ x} → Prop := fun y z => sbtw (x : α) y z
    have : IsTrans _ r := ⟨fun _ _ _ h₁ h₂ => sbtw_trans_right h₁ h₂⟩
    have : Std.Irrefl r := ⟨fun _ h => sbtw_irrefl_right h⟩
    obtain ⟨y, hy⟩ := h
    obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
      ⟨⟨y, hy⟩, trivial⟩
    refine ⟨m.val, fun h => (m.property h).elim, fun z hz hzm => ?_⟩
    by_cases hzx : (⟨z, hz⟩ : s) = x
    · rw [← congrArg Subtype.val hzx] at hzm
      exact sbtw_irrefl_left hzm
    · exact hm ⟨⟨z, hz⟩, hzx⟩ trivial hzm
  · push Not at h
    refine ⟨x, fun _ y hy z hz => ?_, fun z _ hz => sbtw_irrefl_left_right hz⟩
    have hy' := h ⟨y, hy⟩
    have hz' := h ⟨z, hz⟩
    rw [Subtype.ext_iff] at hy' hz'
    exact hy'.trans hz'.symm

/-- The successor map, before it is shown to be a permutation. -/
private noncomputable def cyclicSuccFun (x : s) : s :=
  (exists_cyclicSucc_spec s x).choose

private theorem cyclicSuccFun_spec (x : s) :
    (s.cyclicSuccFun x = x → s.Subsingleton) ∧ ∀ z ∈ s, ¬sbtw (x : α) z (s.cyclicSuccFun x) :=
  (exists_cyclicSucc_spec s x).choose_spec

private theorem cyclicSuccFun_injective : Function.Injective s.cyclicSuccFun := by
  intro a b hab
  by_contra hne
  have hns : ¬s.Subsingleton := fun h => hne (Subtype.ext (h a.property b.property))
  have hca : s.cyclicSuccFun a ≠ a := fun h => hns ((cyclicSuccFun_spec s a).1 h)
  have hcb : s.cyclicSuccFun b ≠ b := fun h => hns ((cyclicSuccFun_spec s b).1 h)
  rw [hab] at hca
  have hne' : (a : α) ≠ b := fun h => hne (Subtype.ext h)
  have hca' : (s.cyclicSuccFun b : α) ≠ a := fun h => hca (Subtype.ext h)
  have hcb' : (s.cyclicSuccFun b : α) ≠ b := fun h => hcb (Subtype.ext h)
  rcases sbtw_or_sbtw_of_ne hne' hcb'.symm hca' with h | h
  · exact (cyclicSuccFun_spec s a).2 b b.property (hab ▸ h)
  · exact (cyclicSuccFun_spec s b).2 a a.property h.cyclic_left

/-- The **cyclic successor** in a finite subset `s` of a circular order: the permutation of `s`
sending `x` to the next point of `s` after `x`, the point `y` of `s` such that no point of `s` lies
strictly between `x` and `y`. If `s` has a single point, it is fixed. -/
noncomputable def cyclicSucc : Equiv.Perm s :=
  Equiv.ofBijective s.cyclicSuccFun (Finite.injective_iff_bijective.1 (cyclicSuccFun_injective s))

variable {s}

/-- No point of `s` lies strictly between a point and its cyclic successor. -/
theorem not_sbtw_cyclicSucc (x : s) {z : α} (hz : z ∈ s) : ¬sbtw (x : α) z (s.cyclicSucc x) :=
  (cyclicSuccFun_spec s x).2 z hz

/-- The cyclic successor fixes a point exactly when the set has at most one point. -/
@[simp]
theorem cyclicSucc_eq_self_iff {x : s} : s.cyclicSucc x = x ↔ s.Subsingleton :=
  ⟨(cyclicSuccFun_spec s x).1, fun h => Subtype.ext (h (s.cyclicSucc x).property x.property)⟩

/-- In a set with at least two points, the cyclic successor moves every point. -/
theorem cyclicSucc_ne_self (hs : s.Nontrivial) (x : s) : s.cyclicSucc x ≠ x :=
  fun h => hs.not_subsingleton (cyclicSucc_eq_self_iff.1 h)

/-- The cyclic successor of `x` lies strictly between `x` and any point `y` of `s` other than `x`
and its successor. -/
theorem sbtw_cyclicSucc_of_ne {x y : s} (hxy : x ≠ y) (hcy : s.cyclicSucc x ≠ y) :
    sbtw (x : α) (s.cyclicSucc x) y := by
  have hs : ¬s.Subsingleton := fun h => hxy (Subtype.ext (h x.property y.property))
  have hcx : (s.cyclicSucc x : α) ≠ x := fun h => hs (cyclicSucc_eq_self_iff.1 (Subtype.ext h))
  have hxy' : (x : α) ≠ y := fun h => hxy (Subtype.ext h)
  have hcy' : (s.cyclicSucc x : α) ≠ y := fun h => hcy (Subtype.ext h)
  rcases sbtw_or_sbtw_of_ne hcx.symm hcy' hxy'.symm with h | h
  · exact h
  · exact (not_sbtw_cyclicSucc x y.property h.cyclic_left.cyclic_left).elim

/-- The **characterization of the cyclic successor**: `y` is the successor of `x` exactly when no
point of `s` lies strictly between `x` and `y`, and `y` differs from `x` unless `s` has at most one
point. -/
theorem cyclicSucc_eq_iff {x y : s} :
    s.cyclicSucc x = y ↔ (y = x → s.Subsingleton) ∧ ∀ z ∈ s, ¬sbtw (x : α) z y := by
  refine ⟨fun h => h ▸ ⟨cyclicSucc_eq_self_iff.1, fun z hz => not_sbtw_cyclicSucc x hz⟩, ?_⟩
  rintro ⟨hyx, hy⟩
  by_cases hs : s.Subsingleton
  · exact Subtype.ext (hs (s.cyclicSucc x).property y.property)
  by_contra hcy
  exact hy _ (s.cyclicSucc x).property
    (sbtw_cyclicSucc_of_ne (fun h => hs (hyx h.symm)) hcy)

/-- A point of `s` other than `x` with no point of `s` strictly between `x` and it is the cyclic
successor of `x`. -/
theorem cyclicSucc_eq_of_ne {x y : s} (hyx : y ≠ x) (hy : ∀ z ∈ s, ¬sbtw (x : α) z y) :
    s.cyclicSucc x = y :=
  cyclicSucc_eq_iff.2 ⟨fun h => (hyx h).elim, hy⟩

/-- No point of `s` lies strictly between the cyclic predecessor of a point and the point. -/
theorem not_sbtw_cyclicSucc_symm (x : s) {z : α} (hz : z ∈ s) :
    ¬sbtw (s.cyclicSucc.symm x : α) z x := by
  simpa using not_sbtw_cyclicSucc (s.cyclicSucc.symm x) hz

/-- The **characterization of the cyclic predecessor**: `y` is the predecessor of `x` exactly when
no point of `s` lies strictly between `y` and `x`, and `y` differs from `x` unless `s` has at most
one point. -/
theorem cyclicSucc_symm_eq_iff {x y : s} :
    s.cyclicSucc.symm x = y ↔ (y = x → s.Subsingleton) ∧ ∀ z ∈ s, ¬sbtw (y : α) z x := by
  rw [Equiv.symm_apply_eq, eq_comm, cyclicSucc_eq_iff, eq_comm (a := x)]

/-- Starting from a point `x` of `s`, the cyclic successor reaches every point `y` of `s`. -/
theorem exists_pow_cyclicSucc_apply_eq (x y : s) : ∃ k : ℕ, (s.cyclicSucc ^ k) x = y := by
  have hfin : {w : α | w ∈ s}.Finite := s.toFinite
  -- Induct on the number of points of `s` strictly between `x` and `y`, which drops with each step.
  suffices ∀ N : ℕ, ∀ x : s, {w : α | w ∈ s ∧ sbtw (x : α) w y}.ncard = N →
      ∃ k : ℕ, (s.cyclicSucc ^ k) x = y from this _ x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN
  by_cases hxy : x = y
  · exact ⟨0, by simp [hxy]⟩
  set c := s.cyclicSucc x with hc
  by_cases hcy : c = y
  · exact ⟨1, by simp [← hc, hcy]⟩
  -- The successor `c` of `x` lies strictly between `x` and `y`.
  have hxcy : sbtw (x : α) c y := sbtw_cyclicSucc_of_ne hxy hcy
  -- So fewer points of `s` lie strictly between `c` and `y` than between `x` and `y`.
  have hlt : {w : α | w ∈ s ∧ sbtw (c : α) w y}.ncard < N := by
    rw [← hN]
    refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hxcy.trans_left hw.2⟩, fun hsub => ?_⟩
      (hfin.subset fun w hw => hw.1)
    exact sbtw_irrefl_left (hsub ⟨c.property, hxcy⟩).2
  obtain ⟨k, hk⟩ := ih _ hlt c rfl
  exact ⟨k + 1, by rw [pow_succ, Equiv.Perm.mul_apply, ← hc, hk]⟩

/-- The cyclic successor runs once through all of `s`: it is a single cycle on `s`. -/
theorem isCycleOn_cyclicSucc : s.cyclicSucc.IsCycleOn Set.univ := by
  refine ⟨s.cyclicSucc.bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_cyclicSucc_apply_eq x y
  exact ⟨k, by simpa using hk⟩

/-- In `Fin n`, with the circular order of its linear order, the cyclic successor in the whole type
is `finRotate n`. -/
@[simp]
theorem cyclicSucc_univ_fin {n : ℕ} (x : Fin n) :
    (Set.univ : Set (Fin n)).cyclicSucc ⟨x, trivial⟩ = ⟨finRotate n x, trivial⟩ := by
  obtain _ | n := n
  · exact x.elim0
  refine cyclicSucc_eq_iff.2 ⟨fun h => ?_, fun z _ hz => ?_⟩
  · have h : finRotate (n + 1) x = x := congrArg Subtype.val h
    intro a _ b _
    have hx := coe_finRotate x
    rw [h] at hx
    split_ifs at hx with hl
    · subst hl
      have : n = 0 := by simpa using hx
      subst this
      exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    · omega
  · rw [Fin.sbtw_iff] at hz
    simp only [Fin.lt_def, coe_finRotate] at hz
    split_ifs at hz with hl
    · have := x.isLt
      have := z.isLt
      rw [hl, Fin.val_last] at hz
      omega
    · omega

end Set
