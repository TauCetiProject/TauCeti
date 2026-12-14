/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit

/-!
# First-return permutations

Given a permutation `f : Equiv.Perm D` and a subset `S : Set D`, the **first-return map**
`Equiv.Perm.firstReturn f S` sends `d` to `(f ^ (k + 1)) d` for the least `k : ℕ` such that
`(f ^ (k + 1)) d ∈ S`, or to `d` if no positive iterate lands in `S`. Whenever every point of `S`
has a finite `f`-orbit, this restricts to a permutation `Equiv.Perm.firstReturnPerm f S hper` of
`S` whose cycles are those of `f` with the points outside `S` skipped.

On a finite sum `α ⊕ β`, every point of the left summand returns to `α` within `orderOf σ` steps,
giving the specialized permutation `Equiv.Perm.firstReturnInl : Perm α`. This is the operation that
deletes vertices from the cycles of a permutation, for instance the auxiliary nodes through which a
curve passes from one piece of a surface to another when two pieces are glued together.

The first-return map keeps the cycle structure on the left summand: two points of `α` lie on one
cycle of the first-return map exactly when they lie on one cycle of `σ`
(`Equiv.Perm.sameCycle_firstReturnInl_iff`), so a cycle of `σ` on a set `s` gives a cycle of the
first-return map on the points of `α` in `s` (`Equiv.Perm.IsCycleOn.firstReturnInl`).

A function on `α ⊕ β` that is constant along each step of `σ` into `β` takes the same value at the
first-return predecessor of a point as at its `σ`-predecessor
(`Equiv.Perm.apply_inl_firstReturnInl_symm`). For curves cut into segments labelled by the regions
beside them, this says that deleting nodes along which the labels do not change does not change the
labels of the merged segments.

## Main definitions

* `Equiv.Perm.firstReturn`: the first return of a permutation to an arbitrary subset `S`.
* `Equiv.Perm.firstReturnPerm`: the first-return permutation on `S` when every point of `S` has a
  finite orbit.
* `Equiv.Perm.returnTimeInl`: the number of steps until the first return to the left summand.
* `Equiv.Perm.firstReturnInl`: the first-return permutation of the left summand.

## Main results

* `Equiv.Perm.firstReturn_injOn`, `Equiv.Perm.firstReturn_iterate_injOn`, and
  `Equiv.Perm.firstReturn_periodic`: injectivity and periodicity of the general first-return map.
* `Equiv.Perm.coe_firstReturnPerm_apply` and `Equiv.Perm.coe_firstReturnPerm_symm_apply`:
  characterizations of `firstReturnPerm` and its inverse.
* `Equiv.Perm.inl_firstReturnInl_apply` and `Equiv.Perm.inl_firstReturnInl_apply_eq_firstReturn`:
  the first return is a power of `σ` and agrees with `firstReturn`.
* `Equiv.Perm.firstReturnInl_apply_of_apply_inl`: it agrees with `σ` when `σ` stays in `α`, and
  `Equiv.Perm.firstReturnInl_apply_of_apply_inr` skips one step through `β`.
* `Equiv.Perm.sameCycle_firstReturnInl_iff`: it has the cycles of `σ` on `α`.
* `Equiv.Perm.IsCycleOn.firstReturnInl`: a cycle of `σ` restricts to a cycle of it.
* `Equiv.Perm.apply_inl_firstReturnInl_symm`: labels constant along the skipped steps agree at the
  two predecessors.
-/

public section

namespace Equiv.Perm

open Function

/-! ### First return to an arbitrary subset -/

/-- The first return of a permutation `f` to a set `S`: `(f ^ (k + 1)) d` for the least `k` with
`(f ^ (k + 1)) d ∈ S`, or `d` itself if no positive iterate lands in `S`. -/
noncomputable def firstReturn {D : Type*} (f : Perm D) (S : Set D) (d : D) : D := by
  classical
  exact if h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S then (f ^ (Nat.find h + 1)) d else d

open Classical in
theorem firstReturn_of_exists {D : Type*} {f : Perm D} {S : Set D} {d : D}
    (h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    f.firstReturn S d = (f ^ (Nat.find h + 1)) d := by
  simp [firstReturn, h]

theorem firstReturn_of_not_exists {D : Type*} {f : Perm D} {S : Set D} {d : D}
    (h : ¬ ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    f.firstReturn S d = d := by
  classical
  simp [firstReturn, h]

theorem firstReturn_mem {D : Type*} {f : Perm D} {S : Set D} {d : D}
    (h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    f.firstReturn S d ∈ S := by
  classical
  rw [firstReturn_of_exists h]
  exact Nat.find_spec h

theorem firstReturn_apply_of_mem {D : Type*} {f : Perm D} {S : Set D} {d : D}
    (hd : f d ∈ S) :
    f.firstReturn S d = f d := by
  classical
  have h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S := ⟨0, by simpa using hd⟩
  have hfind : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h (by simpa using hd))
  rw [firstReturn_of_exists h, hfind]
  simp

theorem exists_firstReturn_eq_pow {D : Type*} (f : Perm D) (S : Set D) (d : D) :
    ∃ n : ℕ, f.firstReturn S d = (f ^ n) d := by
  classical
  by_cases h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S
  · exact ⟨Nat.find h + 1, firstReturn_of_exists h⟩
  · exact ⟨0, by rw [firstReturn_of_not_exists h]; simp⟩

theorem sameCycle_firstReturn {D : Type*} (f : Perm D) (S : Set D) (d : D) :
    f.SameCycle d (f.firstReturn S d) := by
  obtain ⟨n, hn⟩ := f.exists_firstReturn_eq_pow S d
  rw [hn]
  exact sameCycle_pow_right.mpr (SameCycle.refl _ _)

theorem exists_firstReturn_iterate_eq_pow {D : Type*} (f : Perm D) (S : Set D) (d : D) (k : ℕ) :
    ∃ n : ℕ, (f.firstReturn S)^[k] d = (f ^ n) d := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨m, hm⟩ := f.exists_firstReturn_eq_pow S ((f.firstReturn S)^[k] d)
    exact ⟨m + n, by rw [hm, hn, pow_add, mul_apply]⟩

theorem sameCycle_firstReturn_iterate {D : Type*} (f : Perm D) (S : Set D) (d : D) (k : ℕ) :
    f.SameCycle d ((f.firstReturn S)^[k] d) := by
  obtain ⟨n, hn⟩ := f.exists_firstReturn_iterate_eq_pow S d k
  rw [hn]
  exact sameCycle_pow_right.mpr (SameCycle.refl _ _)

theorem exists_pow_succ_mem_of_periodic {D : Type*} {f : Perm D} {S : Set D} {d : D}
    (hd : d ∈ S) (hper : ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) :
    ∃ k : ℕ, (f ^ (k + 1)) d ∈ S := by
  obtain ⟨k, hk, hfk⟩ := hper
  exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk, hfk]⟩

theorem forall_exists_pow_succ_mem_of_periodic {D : Type*} {f : Perm D} {S : Set D}
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) :
    ∀ d ∈ S, ∃ k : ℕ, (f ^ (k + 1)) d ∈ S :=
  fun d hd ↦ exists_pow_succ_mem_of_periodic hd (hper d hd)

open Classical in
private theorem not_lt_find_of_pow_succ_eq {D : Type*} {f : Perm D} {S : Set D} {x y : D}
    (hx : x ∈ S) (hb : ∃ k : ℕ, (f ^ (k + 1)) y ∈ S) {a : ℕ}
    (h : (f ^ (a + 1)) x = (f ^ (Nat.find hb + 1)) y) :
    ¬ a < Nat.find hb := by
  intro hlt
  have hstep : (f ^ (Nat.find hb - a)) y = x := by
    apply (f ^ (a + 1)).injective
    rw [← mul_apply, ← pow_add, show a + 1 + (Nat.find hb - a) = Nat.find hb + 1 by omega]
    exact h.symm
  have hmem : (f ^ (Nat.find hb - a - 1 + 1)) y ∈ S := by
    rwa [show Nat.find hb - a - 1 + 1 = Nat.find hb - a by omega, hstep]
  exact Nat.find_min hb (by omega) hmem

/-- The first-return map on a subset `S` is injective when every element of `S` returns to `S`. -/
theorem firstReturn_injOn {D : Type*} (f : Perm D) {S : Set D}
    (hret : ∀ d ∈ S, ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    S.InjOn (f.firstReturn S) := by
  classical
  intro d₁ hd₁ d₂ hd₂ heq
  have h₁ := hret d₁ hd₁
  have h₂ := hret d₂ hd₂
  rw [firstReturn_of_exists h₁, firstReturn_of_exists h₂] at heq
  have hne : Nat.find h₁ = Nat.find h₂ := by
    rcases lt_trichotomy (Nat.find h₁) (Nat.find h₂) with hlt | hEq | hgt
    · exact (not_lt_find_of_pow_succ_eq hd₁ h₂ heq hlt).elim
    · exact hEq
    · exact (not_lt_find_of_pow_succ_eq hd₂ h₁ heq.symm hgt).elim
  rw [hne] at heq
  exact (f ^ (Nat.find h₂ + 1)).injective heq

/-- Every iterate of `f.firstReturn S` starting from a point `d ∈ S` stays in `S`. -/
theorem firstReturn_iterate_mem {D : Type*} {f : Perm D} {S : Set D} {d : D}
    (hd : d ∈ S) (n : ℕ) :
    (f.firstReturn S)^[n] d ∈ S := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : ∃ k : ℕ, (f ^ (k + 1)) ((f.firstReturn S)^[n] d) ∈ S
    · exact firstReturn_mem h
    · rw [firstReturn_of_not_exists h]; exact ih

/-- Every iterate of `f.firstReturn S` is injective on `S` when every element of `S` returns to
`S`. -/
theorem firstReturn_iterate_injOn {D : Type*} (f : Perm D) {S : Set D}
    (hret : ∀ d ∈ S, ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) (n : ℕ) :
    S.InjOn (f.firstReturn S)^[n] := by
  induction n with
  | zero => exact Set.injOn_id S
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (f.firstReturn_injOn hret).comp ih fun _ hx ↦ firstReturn_iterate_mem hx n

/-- Every iterate of `f.firstReturn S` starting from a point `d` with finite `f`-orbit stays
inside the finite `f`-orbit of `d`. -/
theorem firstReturn_iterate_mem_range {D : Type*} {f : Perm D} {S : Set D} {d : D}
    {m : ℕ} (hm : 0 < m) (hfm : (f ^ m) d = d) (n : ℕ) :
    (f.firstReturn S)^[n] d ∈ Set.range (fun j : Fin m ↦ (f ^ (j : ℕ)) d) :=
  (f.sameCycle_firstReturn_iterate S d n).mem_range_pow_of_pow_eq hm hfm

/-- When every element of `S` has a finite `f`-orbit, every element of `S` returns to itself
under a positive iterate of `f.firstReturn S`. -/
theorem firstReturn_periodic {D : Type*} {f : Perm D} {S : Set D}
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) {d : D} (hd : d ∈ S) :
    ∃ k : ℕ, 0 < k ∧ (f.firstReturn S)^[k] d = d := by
  obtain ⟨m, hm, hfm⟩ := hper d hd
  obtain ⟨a, b, hlt, hab⟩ := (Set.finite_range _).exists_lt_map_eq_of_forall_mem
    (f := fun n ↦ (f.firstReturn S)^[n] d) (firstReturn_iterate_mem_range hm hfm)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt,
    f.firstReturn_iterate_injOn (forall_exists_pow_succ_mem_of_periodic hper) a
      (firstReturn_iterate_mem hd (b - a)) hd ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hab]

/-- The first-return permutation on a subset `S` of a permutation `f` whose orbits starting in `S`
are finite. -/
noncomputable def firstReturnPerm {D : Type*} (f : Perm D) (S : Set D)
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) : Perm S := by
  have hret := forall_exists_pow_succ_mem_of_periodic hper
  let g : S → S := fun x ↦ ⟨f.firstReturn S x.val, firstReturn_mem (hret x.val x.property)⟩
  have hginj : Injective g := fun x y hxy ↦
    Subtype.ext (f.firstReturn_injOn hret x.property y.property (congrArg Subtype.val hxy))
  have hgsurj : Surjective g := by
    intro x
    obtain ⟨k, hk, hgx⟩ := firstReturn_periodic hper x.property
    refine ⟨⟨(f.firstReturn S)^[k - 1] x.val,
      firstReturn_iterate_mem x.property (k - 1)⟩, ?_⟩
    apply Subtype.ext
    dsimp only [g]
    rw [← Function.iterate_succ_apply' (f.firstReturn S) (k - 1) x.val,
      show (k - 1).succ = k by omega, hgx]
  exact Equiv.ofBijective g ⟨hginj, hgsurj⟩

@[simp]
theorem coe_firstReturnPerm_apply {D : Type*} (f : Perm D) (S : Set D)
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) (x : S) :
    (f.firstReturnPerm S hper x : D) = f.firstReturn S x := by
  rfl

/-- The inverse of `firstReturnPerm f S` is the first return of `f⁻¹` to `S`. -/
@[simp]
theorem coe_firstReturnPerm_symm_apply {D : Type*} (f : Perm D) (S : Set D)
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) (x : S) :
    ((f.firstReturnPerm S hper).symm x : D) = f⁻¹.firstReturn S x := by
  classical
  set y := (f.firstReturnPerm S hper).symm x
  have hy : f.firstReturn S y = x := by
    rw [← coe_firstReturnPerm_apply f S hper y, Equiv.apply_symm_apply]
  have hrety : ∃ k : ℕ, (f ^ (k + 1)) y ∈ S :=
    exists_pow_succ_mem_of_periodic y.property (hper y.val y.property)
  rw [firstReturn_of_exists hrety] at hy
  have hinv_k : ((f⁻¹) ^ (Nat.find hrety + 1)) (x : D) = y := by
    rw [← hy]
    simp
  have hretx : ∃ j : ℕ, ((f⁻¹) ^ (j + 1)) (x : D) ∈ S := ⟨Nat.find hrety, hinv_k.symm ▸ y.property⟩
  have hfind : Nat.find hretx = Nat.find hrety := by
    refine le_antisymm (Nat.find_min' hretx (hinv_k.symm ▸ y.property)) (not_lt.mp ?_)
    refine not_lt_find_of_pow_succ_eq (Nat.find_spec hretx) hrety ?_
    rw [hy]
    simp
  rw [firstReturn_of_exists hretx, hfind, hinv_k]

theorem firstReturnPerm_periodic {D : Type*} (f : Perm D) (S : Set D)
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) (x : S) :
    ∃ k : ℕ, 0 < k ∧ (f.firstReturnPerm S hper ^ k) x = x := by
  obtain ⟨k, hk, hkx⟩ := firstReturn_periodic hper x.property
  refine ⟨k, hk, Subtype.ext ?_⟩
  have hval : ∀ n : ℕ,
      ((f.firstReturnPerm S hper ^ n) x : D) = (f.firstReturn S)^[n] x.val := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ', Function.iterate_succ_apply', ih]
  rw [hval k, hkx]

/-! ### First return to the left summand of a finite sum -/

variable {α β : Type*} [Finite α] [Finite β] (σ : Perm (α ⊕ β))

/-- The iterates of `σ` starting in the left summand return to it: after `orderOf σ` steps they are
back at the start. -/
theorem exists_pos_isLeft_pow_apply_inl (a : α) :
    ∃ k, 0 < k ∧ ((σ ^ k) (.inl a)).isLeft :=
  ⟨orderOf σ, orderOf_pos σ, by simp [pow_orderOf_eq_one]⟩

/-- The **first return time** of `a` to the left summand: the least `k > 0` such that
`σ ^ k` carries `Sum.inl a` into `α`. -/
noncomputable def returnTimeInl (a : α) : ℕ :=
  Nat.find (σ.exists_pos_isLeft_pow_apply_inl a)

theorem returnTimeInl_pos (a : α) : 0 < σ.returnTimeInl a :=
  (Nat.find_spec (σ.exists_pos_isLeft_pow_apply_inl a)).1

theorem isLeft_pow_returnTimeInl_apply (a : α) :
    ((σ ^ σ.returnTimeInl a) (.inl a)).isLeft :=
  (Nat.find_spec (σ.exists_pos_isLeft_pow_apply_inl a)).2

/-- Before the first return time, the iterates stay in the right summand. -/
theorem not_isLeft_pow_apply_of_lt {a : α} {i : ℕ} (hi : 0 < i) (h : i < σ.returnTimeInl a) :
    ¬ ((σ ^ i) (.inl a)).isLeft :=
  fun h' => Nat.find_min (σ.exists_pos_isLeft_pow_apply_inl a) h ⟨hi, h'⟩

/-- The first return time is at most every positive time at which the iterate is in `α`. -/
theorem returnTimeInl_le {a : α} {k : ℕ} (hk : 0 < k) (h : ((σ ^ k) (.inl a)).isLeft) :
    σ.returnTimeInl a ≤ k :=
  Nat.find_min' (σ.exists_pos_isLeft_pow_apply_inl a) ⟨hk, h⟩

/-- The first return of `σ` to the left summand, as a function. -/
private noncomputable def firstReturnInlFun (a : α) : α :=
  ((σ ^ σ.returnTimeInl a) (.inl a)).getLeft (σ.isLeft_pow_returnTimeInl_apply a)

private theorem inl_firstReturnInlFun (a : α) :
    (Sum.inl (σ.firstReturnInlFun a) : α ⊕ β) = (σ ^ σ.returnTimeInl a) (.inl a) :=
  Sum.inl_getLeft _ _

private theorem exists_pow_succ_mem_range_inl (a : α) :
    ∃ k : ℕ, (σ ^ (k + 1)) (.inl a) ∈ Set.range (Sum.inl (β := β)) :=
  ⟨orderOf σ - 1, a, by rw [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one, one_apply]⟩

private theorem inl_firstReturnInlFun_eq_firstReturn (a : α) :
    (Sum.inl (σ.firstReturnInlFun a) : α ⊕ β) = σ.firstReturn (Set.range Sum.inl) (.inl a) := by
  classical
  have hret := σ.exists_pow_succ_mem_range_inl a
  have hfind : Nat.find hret + 1 = σ.returnTimeInl a := by
    have hle₁ : σ.returnTimeInl a ≤ Nat.find hret + 1 := by
      obtain ⟨x, hx⟩ := Nat.find_spec hret
      exact σ.returnTimeInl_le (Nat.succ_pos _) (by rw [← hx]; rfl)
    have hle₂ : Nat.find hret ≤ σ.returnTimeInl a - 1 := by
      refine Nat.find_min' hret ⟨σ.firstReturnInlFun a, ?_⟩
      rw [Nat.sub_add_cancel (σ.returnTimeInl_pos a), inl_firstReturnInlFun]
    have hpos := σ.returnTimeInl_pos a
    omega
  rw [inl_firstReturnInlFun, firstReturn_of_exists hret, hfind]

/-- Two points returning to the same point return after the same number of steps, so they are
equal. -/
private theorem firstReturnInlFun_injective : Injective σ.firstReturnInlFun := by
  intro a b hab
  have hret : ∀ d ∈ Set.range (Sum.inl (β := β)),
      ∃ k : ℕ, (σ ^ (k + 1)) d ∈ Set.range (Sum.inl (β := β)) := by
    rintro _ ⟨x, rfl⟩
    exact σ.exists_pow_succ_mem_range_inl x
  have heq := congrArg (Sum.inl (β := β)) hab
  rw [inl_firstReturnInlFun_eq_firstReturn, inl_firstReturnInlFun_eq_firstReturn] at heq
  exact Sum.inl_injective (σ.firstReturn_injOn hret ⟨a, rfl⟩ ⟨b, rfl⟩ heq)

/-- The **first-return permutation** of `σ` on the left summand: it sends `a` to the first point
of `α` among `σ (inl a), σ² (inl a), …`. Its cycles are those of `σ` with the points of `β`
skipped. -/
noncomputable def firstReturnInl : Perm α :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp σ.firstReturnInlFun_injective)

/-- The first return is the iterate of `σ` at the first return time. -/
theorem inl_firstReturnInl_apply (a : α) :
    (Sum.inl (σ.firstReturnInl a) : α ⊕ β) = (σ ^ σ.returnTimeInl a) (.inl a) :=
  σ.inl_firstReturnInlFun a

/-- `firstReturnInl` agrees with the general `firstReturn` on the left summand. -/
theorem inl_firstReturnInl_apply_eq_firstReturn (a : α) :
    (Sum.inl (σ.firstReturnInl a) : α ⊕ β) = σ.firstReturn (Set.range Sum.inl) (.inl a) :=
  σ.inl_firstReturnInlFun_eq_firstReturn a

/-- When `σ` carries `inl a` to a point of `α`, that point is the first return. -/
theorem firstReturnInl_apply_of_apply_inl {a b : α} (h : σ (.inl a) = .inl b) :
    σ.firstReturnInl a = b := by
  have h1 : σ.returnTimeInl a = 1 :=
    le_antisymm (σ.returnTimeInl_le one_pos (by simp [h])) (σ.returnTimeInl_pos a)
  have := σ.inl_firstReturnInl_apply a
  rw [h1, pow_one, h] at this
  exact Sum.inl_injective this

/-- When `σ` carries `inl a` to a point `inr b` of `β` and then to a point `inl c` of `α`, the
first return of `a` is `c`. -/
theorem firstReturnInl_apply_of_apply_inr {a c : α} {b : β} (h₁ : σ (.inl a) = .inr b)
    (h₂ : σ (.inr b) = .inl c) : σ.firstReturnInl a = c := by
  have h2 : (σ ^ 2) (.inl a) = .inl c := by rw [pow_two, mul_apply, h₁, h₂]
  have hle : σ.returnTimeInl a ≤ 2 := σ.returnTimeInl_le two_pos (by simp [h2])
  have hne : σ.returnTimeInl a ≠ 1 := fun h => by
    have := σ.isLeft_pow_returnTimeInl_apply a
    rw [h, pow_one, h₁] at this
    simp at this
  have ht : σ.returnTimeInl a = 2 := by have := σ.returnTimeInl_pos a; omega
  have := σ.inl_firstReturnInl_apply a
  rw [ht, h2] at this
  exact Sum.inl_injective this

/-- When `σ` carries `inl b` to `inl a`, the first-return predecessor of `a` is `b`. -/
theorem firstReturnInl_symm_apply_of_apply_inl {a b : α} (h : σ (.inl b) = .inl a) :
    σ.firstReturnInl.symm a = b := by
  rw [Equiv.symm_apply_eq, σ.firstReturnInl_apply_of_apply_inl h]

/-- A point and its first return lie on one cycle of `σ`. -/
theorem sameCycle_inl_firstReturnInl (a : α) :
    σ.SameCycle (.inl a) (.inl (σ.firstReturnInl a)) := by
  rw [inl_firstReturnInl_apply]
  exact sameCycle_pow_right.mpr (SameCycle.refl _ _)

/-- **The first-return permutation has the cycles of `σ` on the left summand.** -/
theorem sameCycle_firstReturnInl_iff {a b : α} :
    σ.firstReturnInl.SameCycle a b ↔ σ.SameCycle (.inl a) (.inl b) := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', mul_apply]
      exact ih.trans (σ.sameCycle_inl_firstReturnInl _)
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    clear h
    induction n using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero, one_apply] at hn
        rw [Sum.inl_injective hn]
      · have hle : σ.returnTimeInl a ≤ n := σ.returnTimeInl_le hpos (by simp [hn])
        have hstep : (σ ^ (n - σ.returnTimeInl a)) (.inl (σ.firstReturnInl a)) = .inl b := by
          rw [inl_firstReturnInl_apply, ← mul_apply, ← pow_add, Nat.sub_add_cancel hle, hn]
        have := ih _ (Nat.sub_lt hpos (σ.returnTimeInl_pos a)) hstep
        exact sameCycle_apply_left.mp this

/-- **A cycle of `σ` restricts to a cycle of the first-return permutation** on its points in the
left summand. -/
theorem IsCycleOn.firstReturnInl {s : Set (α ⊕ β)} (h : σ.IsCycleOn s) :
    σ.firstReturnInl.IsCycleOn (Sum.inl ⁻¹' s) := by
  have hmaps : Set.MapsTo σ.firstReturnInl (Sum.inl ⁻¹' s) (Sum.inl ⁻¹' s) := by
    intro a ha
    rw [Set.mem_preimage, inl_firstReturnInl_apply, coe_pow]
    exact (h.1.mapsTo.iterate _) ha
  refine ⟨((Set.toFinite _).injOn_iff_bijOn_of_mapsTo hmaps).mp
    σ.firstReturnInl.injective.injOn, fun a ha b hb => ?_⟩
  exact (σ.sameCycle_firstReturnInl_iff).mpr (h.2 ha hb)

section Labels

variable {γ : Type*} {f : α ⊕ β → γ}

/-- Along the iterates of `inl a` before its first return, a function constant along each step of
`σ` into `β` keeps its value at `inl a`. -/
theorem apply_pow_apply_inl_of_lt (hf : ∀ u b, σ u = .inr b → f (.inr b) = f u) {a : α} :
    ∀ i < σ.returnTimeInl a, f ((σ ^ i) (.inl a)) = f (.inl a) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hnot := σ.not_isLeft_pow_apply_of_lt (Nat.succ_pos i) hi
    obtain ⟨b, hb⟩ : ∃ b, (σ ^ (i + 1)) (.inl a) = .inr b := by
      rcases h : (σ ^ (i + 1)) (.inl a) with x | b
      · rw [h] at hnot; simp at hnot
      · exact ⟨b, rfl⟩
    have hσ : σ ((σ ^ i) (.inl a)) = .inr b := by rw [← mul_apply, ← pow_succ', hb]
    rw [hb, hf _ b hσ, ih (Nat.lt_of_succ_lt hi)]

/-- **Labels at the two predecessors.** If `f` does not change along the steps of `σ` into `β`, it
takes the same value at the first-return predecessor of a point as at its `σ`-predecessor. -/
theorem apply_inl_firstReturnInl_symm (hf : ∀ u b, σ u = .inr b → f (.inr b) = f u) (a : α) :
    f (.inl (σ.firstReturnInl.symm a)) = f (σ.symm (.inl a)) := by
  set y := σ.firstReturnInl.symm a
  have hy : (Sum.inl a : α ⊕ β) = (σ ^ σ.returnTimeInl y) (.inl y) := by
    rw [← inl_firstReturnInl_apply, Equiv.apply_symm_apply]
  obtain ⟨k, hk⟩ : ∃ k, σ.returnTimeInl y = k + 1 :=
    ⟨σ.returnTimeInl y - 1, (Nat.succ_pred_eq_of_pos (σ.returnTimeInl_pos y)).symm⟩
  have hpred : σ.symm (.inl a) = (σ ^ k) (.inl y) := by
    rw [Equiv.symm_apply_eq, hy, hk, pow_succ', mul_apply]
  rw [hpred, σ.apply_pow_apply_inl_of_lt hf k (by omega)]

end Labels

end Equiv.Perm
