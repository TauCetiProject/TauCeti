/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The trace of an equivalence of sums

An equivalence `φ : A ⊕ U ≃ B ⊕ U` with `U` finite has a trace `φ.trace : A ≃ B`.
To compute `φ.trace a`, apply `φ` to `a` and keep feeding the result back into `φ` for as long
as it lies in `U`; injectivity of `φ` and finiteness of `U` make the walk leave through `B`.
The inverse is the trace of `φ.symm`, which walks the same path backwards.

The points of `U` to which the walk returns lie on closed loops of `φ`. They form the set
`φ.traceLoop`, on which `φ` restricts to the permutation `φ.traceLoopPerm`. The cycles of this
permutation form the finite type `φ.TraceCycle`. When `A` and `B` are empty, every point of `U`
lies on a closed loop.

This is the trace of the symmetric monoidal category of finite types and bijections under
disjoint union. Gluing finite graphs along a common boundary is an instance: following an edge
across the glued boundary is the walk above, and the loops are the components which close up
entirely inside the glued region.

## Main definitions

* `Equiv.trace`: the trace `A ≃ B` of `φ : A ⊕ U ≃ B ⊕ U`.
* `Equiv.traceLoop`, `Equiv.traceLoopPerm` and `Equiv.TraceCycle`: the closed loops of `φ`
  inside `U`, the permutation induced on them, and its cycles.

## Main results

* `Equiv.trace_eq_iff`: `φ.trace a = b` exactly when the walk from `a` leaves at `b`.
* `Equiv.apply_inl_trace`: a labelling preserved by `φ` and agreeing on both copies of `U`
  is preserved by the trace.
* `Equiv.TraceCycle.lift`: a function on `U` constant along `φ` descends to the cycles.

## References

* A. Joyal, R. Street and D. Verity, *Traced monoidal categories*, Math. Proc. Cambridge
  Philos. Soc. 119 (1996), 447–468.
-/

public section

namespace Equiv

variable {A B U : Type*} (φ : A ⊕ U ≃ B ⊕ U)

/-- One step of the walk through `U`: a point of `B` stays where it is, and a point of `U` is
fed back into `φ`. -/
def traceStep : B ⊕ U → B ⊕ U := Sum.elim Sum.inl (φ ∘ Sum.inr)

@[simp] theorem traceStep_inl (b : B) : φ.traceStep (Sum.inl b) = Sum.inl b := (rfl)

@[simp] theorem traceStep_inr (u : U) : φ.traceStep (Sum.inr u) = φ (Sum.inr u) := (rfl)

/-- Once the walk has left through `B`, it stays there. -/
@[simp] theorem iterate_traceStep_inl (n : ℕ) (b : B) :
    φ.traceStep^[n] (Sum.inl b) = Sum.inl b :=
  Function.iterate_fixed (φ.traceStep_inl b) n

/-- A walk which has left through `B` by time `n` is still there at every later time. -/
theorem iterate_traceStep_of_le {x : B ⊕ U} {b : B} {n m : ℕ}
    (h : φ.traceStep^[n] x = Sum.inl b) (hnm : n ≤ m) : φ.traceStep^[m] x = Sum.inl b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm, Function.iterate_add_apply, h, iterate_traceStep_inl]

/-- A walk leaves through at most one point of `B`. -/
theorem eq_of_iterate_traceStep {x : B ⊕ U} {b b' : B} {n m : ℕ}
    (h : φ.traceStep^[n] x = Sum.inl b) (h' : φ.traceStep^[m] x = Sum.inl b') : b = b' := by
  have h₁ := φ.iterate_traceStep_of_le h (le_max_left n m)
  rw [φ.iterate_traceStep_of_le h' (le_max_right n m), Sum.inl.injEq] at h₁
  exact h₁.symm

/-- Walking backwards along `φ.symm` from the exit point returns to the starting point. -/
theorem exists_iterate_symm_traceStep {n : ℕ} {c : A ⊕ U} {b : B}
    (h : φ.traceStep^[n] (φ c) = Sum.inl b) :
    ∃ m, φ.symm.traceStep^[m] (φ.symm (Sum.inl b)) = c := by
  induction n generalizing c with
  | zero => exact ⟨0, by simp [← h]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases hc : φ c with b' | u
    · rw [hc, traceStep_inl, iterate_traceStep_inl, Sum.inl.injEq] at h
      exact ⟨0, by simp [← h, ← hc]⟩
    · rw [hc, traceStep_inr] at h
      obtain ⟨m, hm⟩ := ih h
      exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, traceStep_inr, ← hc,
        symm_apply_apply]⟩

/-- A walk from `a` that stays in `U` never returns to a point it has already visited. -/
private theorem iterate_traceStep_ne_of_forall {a : A} {f : ℕ → U}
    (hf : ∀ n, φ.traceStep^[n] (φ (Sum.inl a)) = Sum.inr (f n)) (i d : ℕ) :
    f i ≠ f (i + d + 1) := by
  have hsucc : ∀ n, φ (Sum.inr (f n)) = Sum.inr (f (n + 1)) := fun n ↦ by
    rw [← hf (n + 1), Function.iterate_succ_apply', hf n, traceStep_inr]
  induction i with
  | zero =>
    intro h
    have h₁ := hf 0
    rw [Function.iterate_zero_apply, h, Nat.zero_add, ← hsucc d] at h₁
    exact Sum.inl_ne_inr (φ.injective h₁)
  | succ i ih =>
    intro h
    apply ih
    rw [Nat.add_right_comm i 1 d] at h
    have h₁ := (hsucc i).trans ((congrArg Sum.inr h).trans (hsucc (i + d + 1)).symm)
    exact Sum.inr_injective (φ.injective h₁)

/-- The walk from a point of `A` leaves through `B` after finitely many steps. -/
theorem exists_iterate_traceStep_eq_inl [Finite U] (a : A) :
    ∃ b, ∃ n, φ.traceStep^[n] (φ (Sum.inl a)) = Sum.inl b := by
  by_contra h
  have hU : ∀ n, ∃ u, φ.traceStep^[n] (φ (Sum.inl a)) = Sum.inr u := fun n ↦ by
    rcases hx : φ.traceStep^[n] (φ (Sum.inl a)) with b | u
    · exact (h ⟨b, n, hx⟩).elim
    · exact ⟨u, rfl⟩
  choose f hf using hU
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact φ.iterate_traceStep_ne_of_forall hf i d hfij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact φ.iterate_traceStep_ne_of_forall hf j d hfij.symm

/-- The exit point of the walk from `a : A`. -/
private noncomputable def traceFun [Finite U] (a : A) : B :=
  Classical.choose (φ.exists_iterate_traceStep_eq_inl a)

private theorem exists_iterate_traceStep_eq_traceFun [Finite U] (a : A) :
    ∃ n, φ.traceStep^[n] (φ (Sum.inl a)) = Sum.inl (φ.traceFun a) :=
  Classical.choose_spec (φ.exists_iterate_traceStep_eq_inl a)

private theorem traceFun_eq_iff [Finite U] {a : A} {b : B} :
    φ.traceFun a = b ↔ ∃ n, φ.traceStep^[n] (φ (Sum.inl a)) = Sum.inl b := by
  obtain ⟨n, hn⟩ := φ.exists_iterate_traceStep_eq_traceFun a
  exact ⟨fun h ↦ ⟨n, h ▸ hn⟩, fun ⟨m, hm⟩ ↦ φ.eq_of_iterate_traceStep hn hm⟩

private theorem traceFun_symm_traceFun [Finite U] (a : A) : φ.symm.traceFun (φ.traceFun a) = a := by
  obtain ⟨n, hn⟩ := φ.exists_iterate_traceStep_eq_traceFun a
  obtain ⟨m, hm⟩ := φ.exists_iterate_symm_traceStep hn
  exact (φ.symm.traceFun_eq_iff).2 ⟨m, hm⟩

/-- The trace of `φ : A ⊕ U ≃ B ⊕ U` along `U`: a point of `A` is sent along `φ`, and fed back
into `φ` for as long as it lies in `U`, until it leaves through `B`. -/
noncomputable def trace [Finite U] : A ≃ B where
  toFun := φ.traceFun
  invFun := φ.symm.traceFun
  left_inv := φ.traceFun_symm_traceFun
  right_inv b := by simpa using φ.symm.traceFun_symm_traceFun b

variable [Finite U]

/-- `φ.trace a` is the point at which the walk from `a` leaves through `B`. -/
theorem trace_eq_iff {a : A} {b : B} :
    φ.trace a = b ↔ ∃ n, φ.traceStep^[n] (φ (Sum.inl a)) = Sum.inl b :=
  φ.traceFun_eq_iff

/-- The walk from `a` leaves at `φ.trace a`. -/
theorem exists_iterate_traceStep_eq_trace (a : A) :
    ∃ n, φ.traceStep^[n] (φ (Sum.inl a)) = Sum.inl (φ.trace a) :=
  φ.trace_eq_iff.1 rfl

/-- The inverse of the trace is the trace of the inverse. -/
@[simp] theorem symm_trace : φ.trace.symm = φ.symm.trace := (rfl)

/-- A point which `φ` sends directly to `B` is sent there by the trace. -/
theorem trace_apply_of_apply_inl_eq_inl {a : A} {b : B} (h : φ (Sum.inl a) = Sum.inl b) :
    φ.trace a = b :=
  φ.trace_eq_iff.2 ⟨0, h⟩

/-- A point which `φ` sends into `U` continues along `φ`. -/
theorem trace_apply_of_apply_inl_eq_inr {a : A} {u : U} {b : B}
    (h : φ (Sum.inl a) = Sum.inr u) (h' : ∃ n, φ.traceStep^[n] (φ (Sum.inr u)) = Sum.inl b) :
    φ.trace a = b := by
  obtain ⟨n, hn⟩ := h'
  exact φ.trace_eq_iff.2 ⟨n + 1, by rw [Function.iterate_succ_apply, h, traceStep_inr, hn]⟩

/-- **The trace preserves labels preserved by `φ`.** If a labelling of `B ⊕ U` pulls back
along `φ` to a labelling of `A ⊕ U`, and the two labellings agree on `U`, then the trace
preserves the labels of `A` and `B`. -/
theorem apply_inl_trace {Λ : Type*} (l : A ⊕ U → Λ) (l' : B ⊕ U → Λ)
    (hφ : ∀ c, l' (φ c) = l c) (hU : ∀ u, l (Sum.inr u) = l' (Sum.inr u)) (a : A) :
    l' (Sum.inl (φ.trace a)) = l (Sum.inl a) := by
  obtain ⟨n, hn⟩ := φ.exists_iterate_traceStep_eq_trace a
  rw [← hn]
  clear hn
  induction n with
  | zero => exact hφ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases hx : φ.traceStep^[n] (φ (Sum.inl a)) with b | u
    · rw [traceStep_inl, ← hx, ih]
    · rw [traceStep_inr, hφ, hU, ← hx, ih]

/-! ### Closed loops -/

/-- The points of `U` on closed loops of `φ`: those to which the walk returns. -/
def traceLoop : Set U := {u | ∃ n, 0 < n ∧ φ.traceStep^[n] (Sum.inr u) = Sum.inr u}

omit [Finite U] in
/-- A point lies on a closed loop exactly when a positive number of steps returns to it. -/
@[simp] theorem mem_traceLoop_iff {u : U} :
    u ∈ φ.traceLoop ↔ ∃ n, 0 < n ∧ φ.traceStep^[n] (Sum.inr u) = Sum.inr u :=
  Iff.rfl

omit [Finite U] in
/-- A point on a closed loop is sent by `φ` to another point on a closed loop. -/
theorem exists_apply_inr_eq_inr_of_mem_traceLoop {u : U} (hu : u ∈ φ.traceLoop) :
    ∃ u' ∈ φ.traceLoop, φ (Sum.inr u) = Sum.inr u' := by
  obtain ⟨n, hn, hu⟩ := hu
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [Nat.zero_add, Function.iterate_succ_apply, traceStep_inr] at hu
  rcases hφ : φ (Sum.inr u) with b | u'
  · rw [hφ, iterate_traceStep_inl] at hu
    exact (Sum.inl_ne_inr hu).elim
  · refine ⟨u', ⟨n + 1, n.succ_pos, ?_⟩, rfl⟩
    rw [Function.iterate_succ_apply', ← hφ, hu, traceStep_inr]

/-- The next point on a closed loop. -/
private noncomputable def traceLoopNext (u : φ.traceLoop) : φ.traceLoop :=
  ⟨Classical.choose (φ.exists_apply_inr_eq_inr_of_mem_traceLoop u.property),
    (Classical.choose_spec (φ.exists_apply_inr_eq_inr_of_mem_traceLoop u.property)).1⟩

omit [Finite U] in
private theorem apply_inr_eq_inr_traceLoopNext (u : φ.traceLoop) :
    φ (Sum.inr u.val) = Sum.inr (φ.traceLoopNext u).val :=
  (Classical.choose_spec (φ.exists_apply_inr_eq_inr_of_mem_traceLoop u.property)).2

omit [Finite U] in
private theorem traceLoopNext_injective : Function.Injective φ.traceLoopNext := fun u v h ↦ by
  have h' := (φ.apply_inr_eq_inr_traceLoopNext u).trans
    ((congrArg (Sum.inr ∘ Subtype.val) h).trans (φ.apply_inr_eq_inr_traceLoopNext v).symm)
  exact Subtype.ext (Sum.inr_injective (φ.injective h'))

/-- The permutation of the closed loops of `φ` given by `φ`. -/
noncomputable def traceLoopPerm : Perm φ.traceLoop :=
  Equiv.ofBijective φ.traceLoopNext
    (Finite.injective_iff_bijective.1 φ.traceLoopNext_injective)

/-- On closed loops, `φ` acts by `φ.traceLoopPerm`. -/
theorem apply_inr_eq_inr_traceLoopPerm (u : φ.traceLoop) :
    φ (Sum.inr u.val) = Sum.inr (φ.traceLoopPerm u).val :=
  φ.apply_inr_eq_inr_traceLoopNext u

/-- The closed loops of `φ` inside `U`: the cycles of `φ.traceLoopPerm`. -/
abbrev TraceCycle : Type _ := Quotient (Perm.SameCycle.setoid φ.traceLoopPerm)

/-- A function on `U` which is constant along `φ` is constant on the cycles of
`φ.traceLoopPerm`. -/
theorem apply_eq_of_sameCycle_traceLoopPerm {Λ : Type*} (l : U → Λ)
    (hl : ∀ u u', φ (Sum.inr u) = Sum.inr u' → l u' = l u) {u v : φ.traceLoop}
    (h : φ.traceLoopPerm.SameCycle u v) : l u.val = l v.val := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih, pow_succ', Perm.mul_apply]
    exact (hl _ _ (φ.apply_inr_eq_inr_traceLoopPerm _)).symm

/-- A function on `U` which is constant along `φ` gives a function on the closed loops. -/
noncomputable def TraceCycle.lift {Λ : Type*} (l : U → Λ)
    (hl : ∀ u u', φ (Sum.inr u) = Sum.inr u' → l u' = l u) : φ.TraceCycle → Λ :=
  Quotient.lift (fun u ↦ l u.val) fun _ _ h ↦ φ.apply_eq_of_sameCycle_traceLoopPerm l hl h

@[simp] theorem TraceCycle.lift_mk {Λ : Type*} (l : U → Λ)
    (hl : ∀ u u', φ (Sum.inr u) = Sum.inr u' → l u' = l u) (u : φ.traceLoop) :
    TraceCycle.lift φ l hl ⟦u⟧ = l u.val := (rfl)

/-- When `A` and `B` are empty, every point of `U` lies on a closed loop. -/
theorem mem_traceLoop_of_isEmpty [IsEmpty A] [IsEmpty B] (u : U) : u ∈ φ.traceLoop := by
  let σ : Perm U := ((Equiv.emptySum A U).symm.trans φ).trans (Equiv.emptySum B U)
  have hσ : ∀ n (u : U), φ.traceStep^[n] (Sum.inr u) = Sum.inr ((σ ^ n) u) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u
      rw [Function.iterate_succ_apply', ih, traceStep_inr, pow_succ', Perm.mul_apply]
      rcases h : φ (Sum.inr ((σ ^ n) u)) with b | u'
      · exact isEmptyElim b
      · simp [σ, h]
  exact ⟨orderOf σ, orderOf_pos σ, by rw [hσ, pow_orderOf_eq_one, Perm.one_apply]⟩

end Equiv
