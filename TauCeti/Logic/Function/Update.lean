/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Function
public import Mathlib.Algebra.Notation.Pi.Basic

import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Agreement of functions away from a finite set

Two functions `f` and `g` agree away from a finset `S` when `∀ x ∉ S, f x = g x`. This file
records how such an agreement condition changes when a point is added to `S`, and when one of the
functions is updated at a point inside or outside `S`. These are the steps that move an updated
coordinate in and out of a comparison of tuples, as in the matrix entries of operators acting on
finitely many coordinates of a tuple. It also describes the fibres of `Function.update id b a`,
the map that sends `b` to `a` and fixes every other point.
Applying an involution at one coordinate of a dependent function is itself an involution
(`Function.Involutive.update`).

## Main results

* `Function.sub_eq_sub_of_update_sub_eq_update_sub`: on a finite product, functions with the
  same single-coordinate differences differ by a constant.

* `Finset.forall_notMem_iff_forall_notMem_insert`: a property holds away from `s` iff it holds
  away from `insert a s` and at `a`, for `a ∉ s`.
* `Function.forall_notMem_update_eq_iff_of_mem`: updating `f` at a point of `S` does not change
  whether it agrees with `g` away from `S`.
* `Function.forall_notMem_update_eq_iff_of_notMem`: updating `f` at a point `a ∉ S` to `b` agrees
  with `g` away from `S` iff `f` agrees with `g` away from `insert a S` and `b = g a`.
* `Set.eqOn_update_of_notMem`: updating a function outside a set preserves its values on the set.
* `Set.injOn_update_of_injOn_diff`: a map injective off a point `a` of a set, whose value `L` at `a`
  is taken nowhere else on the set, stays injective after being redefined to be `L` at `a`.
* `Function.update_id_apply_eq_iff`: `Function.update id b a` takes the value `a` exactly at `a`
  and `b`.
* `Function.update_id_apply_eq_update_id_apply_iff`, `Function.update_id_swap_apply`: two points
  have the same image under `Function.update id b a` exactly when they agree up to
  `Equiv.swap a b`.
* `Function.eq_or_swap_eq_of_update_id_eq`: the two identified points form the only distinct
  pair with the same image under `Function.update id b a`, up to reversal.
* `Function.comp_update_id_eq_self_iff`: a map factors through `Function.update id b a` if and
  only if it assigns the same value to `a` and `b`.
* `Function.update_apply_of_heq`: at a point equal to `a`, `Function.update f a v` takes the value
  equal to `v` up to the equality of the points.
* `Function.Embedding.update_id_comp_eq_update_id_comp_iff`: two embeddings have the same
  composite with `Function.update id b a` exactly when they agree up to `Equiv.swap a b`.
* `Function.eq_update_add_one_iff`: for `ℕ`-valued functions, adding one at `j` takes `m` to `n`
  exactly when `n j` is positive and subtracting one at `j` takes `n` to `m`.
* `Function.update_update_sub_one_add_one_eq_iff`: for `ℕ`-valued functions, moving one unit from
  `j` to `k ≠ j` takes `n` to `m` exactly when moving one unit from `k` to `j` takes `m` to `n`.
* `Function.update_update_sub_one_add_one_inj`: for `ℕ`-valued functions, moving one unit from
  `j` to `k ≠ j` out of a positive entry is determined by `j` and `k`.
* `Function.update_update_sub_one_add_one_add_single`: for `ℕ`-valued functions, moving one unit
  from a positive entry `j` to `k ≠ j` is subtracting `Pi.single j 1` and adding `Pi.single k 1`.
-/

public section

variable {α : Type*} [DecidableEq α]

namespace Finset

/-- A property holds away from `s` iff it holds away from `insert a s` and at `a`, for `a ∉ s`. -/
theorem forall_notMem_iff_forall_notMem_insert {s : Finset α} {a : α} {p : α → Prop}
    (h : a ∉ s) : (∀ x ∉ s, p x) ↔ (∀ x ∉ insert a s, p x) ∧ p a := by
  grind

end Finset

namespace Function

/-- On a finite dependent product, two functions with the same differences under updates
from a reference coordinate value differ by a constant.

Adapted from `log_weight_eq_at_zero_of_update_sub` in B. Braams's `lean-MSSS`,
`MSSS/Lattice/MarkovField.lean` (<https://github.com/bjbraams/lean-MSSS>), with an arbitrary
reference configuration and additive commutative group. -/
theorem sub_eq_sub_of_update_sub_eq_update_sub [Finite α] {β : α → Type*} {M : Type*}
    [AddCommGroup M] (f w : (∀ i, β i) → M) (a : ∀ i, β i)
    (h : ∀ i x y, f (update x i y) - f (update x i (a i)) =
      w (update x i y) - w (update x i (a i))) (x : ∀ i, β i) :
    f x - w x = f a - w a := by
  have := Fintype.ofFinite α
  let u (T : Finset α) (j : α) : β j := if j ∈ T then x j else a j
  have hu (T : Finset α) : f (u T) - w (u T) = f a - w a := by
    induction T using Finset.induction_on with
    | empty =>
      have he : u ∅ = a := funext fun j ↦ by simp [u]
      rw [he]
    | insert i T hi ih =>
      have hup : update (u T) i (x i) = u (insert i T) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [u]
        · simp [u, hji]
      have hz : update (u T) i (a i) = u T :=
        update_eq_self_iff.2 (by simp [u, hi])
      have hv := h i (u T) (x i)
      rw [hup, hz] at hv
      calc
        f (u (insert i T)) - w (u (insert i T)) = f (u T) - w (u T) := by
          rw [sub_eq_sub_iff_add_eq_add] at hv ⊢
          exact hv.trans (add_comm _ _)
        _ = f a - w a := ih
  simpa [u] using hu Finset.univ

/-- Applying an involution at one coordinate of a dependent function is an involution. -/
theorem Involutive.update {β : α → Type*} {a : α} {f : β a → β a}
    (hf : Involutive f) : Involutive (fun g : ∀ a, β a ↦ update g a (f (g a))) := fun g ↦ by
  simp only [update_self, update_idem, hf (g a), update_eq_self]

variable {β : α → Type*} {S : Finset α} {a : α} {f g : ∀ x, β x} {b : β a}

/-- Updating `f` at a point of `S` does not change whether it agrees with `g` away from `S`. -/
@[simp] theorem forall_notMem_update_eq_iff_of_mem (h : a ∈ S) :
    (∀ x ∉ S, update f a b x = g x) ↔ ∀ x ∉ S, f x = g x := by
  grind

/-- Updating `f` at a point `a ∉ S` to `b` agrees with `g` away from `S` iff `f` agrees with `g`
away from `insert a S` and `b = g a`. -/
@[simp] theorem forall_notMem_update_eq_iff_of_notMem (h : a ∉ S) :
    (∀ x ∉ S, update f a b x = g x) ↔ (∀ x ∉ insert a S, f x = g x) ∧ b = g a := by
  grind

end Function

/-- Updating a function at a point outside `s` preserves its values on `s`. -/
theorem Set.eqOn_update_of_notMem {β : Type*} {f : α → β} {a : α} {s : Set α}
    (ha : a ∉ s) (b : β) : Set.EqOn f (Function.update f a b) s :=
  fun _ hx ↦ (Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _).symm

/-- A map that is injective off a point `a` of a set `s`, and whose value `L` at `a` is taken
nowhere else on `s`, stays injective on `s` after being redefined to be `L` at `a`. -/
theorem Set.injOn_update_of_injOn_diff {α β : Type*} [DecidableEq α] {G : α → β} {s : Set α}
    {a : α} {L : β} (hG : Set.InjOn G (s \ {a})) (hL : ∀ x ∈ s, x ≠ a → G x ≠ L) :
    Set.InjOn (Function.update G a L) s := by
  intro x hx y hy h
  by_cases h₁ : x = a <;> by_cases h₂ : y = a
  · rw [h₁, h₂]
  · rw [h₁, Function.update_self, Function.update_of_ne h₂] at h
    exact (hL y hy h₂ h.symm).elim
  · rw [h₂, Function.update_self, Function.update_of_ne h₁] at h
    exact (hL x hx h₁ h).elim
  · rw [Function.update_of_ne h₁, Function.update_of_ne h₂] at h
    exact hG ⟨hx, h₁⟩ ⟨hy, h₂⟩ h

namespace Function

variable {a b : α}

/-- `update id b a` takes the value `a` exactly at the two points `a` and `b`. -/
@[simp]
theorem update_id_apply_eq_iff {x : α} : update id b a x = a ↔ x = a ∨ x = b := by
  rw [update_apply]
  split_ifs with h <;> simp [h]

/-- Two points have the same image under `update id b a` exactly when they agree up to swapping
`a` and `b`. -/
theorem update_id_apply_eq_update_id_apply_iff {x y : α} :
    update id b a y = update id b a x ↔ y = x ∨ y = Equiv.swap a b x := by
  simp only [update_apply, id_eq, Equiv.swap_apply_def]
  split_ifs <;> grind

/-- Identifying `j` with `i` can identify two distinct indices only when they are `i` and `j`. -/
theorem eq_or_swap_eq_of_update_id_eq {i j k l : α} (hkl : k ≠ l)
    (h : update id j i l = update id j i k) :
    (i, j) = (k, l) ∨ (i, j).swap = (k, l) := by
  have hl := (update_id_apply_eq_update_id_apply_iff.mp h).resolve_left hkl.symm
  have hk : k = i ∨ k = j := (Equiv.swap_apply_ne_self_iff.mp
    (fun he ↦ hkl (he.symm.trans hl.symm))).2
  rcases hk with rfl | rfl
  · exact Or.inl (by simp [hl])
  · exact Or.inr (by simp [hl])

/-- `update id b a` is invariant under swapping `a` and `b`. -/
@[simp]
theorem update_id_swap_apply (x : α) :
    update id b a (Equiv.swap a b x) = update id b a x :=
  update_id_apply_eq_update_id_apply_iff.2 (Or.inr rfl)

/-- A map factors through `update id b a` if and only if it assigns the same value to `a` and
`b`. -/
@[simp]
theorem comp_update_id_eq_self_iff {β : Sort*} {x : α → β} :
    x ∘ update id b a = x ↔ x a = x b := by
  rw [comp_update, comp_id, update_eq_self_iff]

/-- Pointwise formula for a dependent update using a cast between the two fibers. -/
theorem update_apply_cast {ι : Sort*} [DecidableEq ι] {β : ι → Sort*} (f : ∀ x, β x)
    (i : ι) (v : β i) (j : ι) :
    update f i v j = if h : j = i then cast (congrArg β h).symm v else f j := by
  simp only [update, eqRec_eq_cast]

/-- At a point `b` equal to `a`, the dependent function `update f a v` takes the value `w` that
equals `v` up to the equality `a = b` of the points. This is the `HEq` form of `update_self`, for
families whose values at `a` and `b` lie in types that are only propositionally equal. -/
theorem update_apply_of_heq {β : α → Sort*} (f : ∀ x, β x) (h : a = b) {v : β a} {w : β b}
    (hvw : v ≍ w) : update f a v b = w := by
  subst h
  rw [update_self, eq_of_heq hvw]

end Function

namespace Function.Embedding

variable {a b : α}

/-- Two embeddings `f` and `g` have the same composite with `update id b a` exactly when `g` is `f`
or `Equiv.swap a b ∘ f`. -/
theorem update_id_comp_eq_update_id_comp_iff {ι : Type*} (f g : ι ↪ α) :
    update id b a ∘ g = update id b a ∘ f ↔ g = f ∨ g = f.trans (Equiv.swap a b).toEmbedding := by
  constructor
  · intro h
    have hpt (i : ι) : g i = f i ∨ g i = Equiv.swap a b (f i) :=
      update_id_apply_eq_update_id_apply_iff.1 (congrFun h i)
    by_contra hne
    simp only [not_or, DFunLike.ext_iff, not_forall, Embedding.trans_apply,
      Equiv.coe_toEmbedding] at hne
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hne
    have hi' : g i = Equiv.swap a b (f i) := (hpt i).resolve_left hi
    have hj' : g j = f j := (hpt j).resolve_right hj
    -- Both `f i` and `f j` are moved by the swap, so they are `a` and `b` in some order, and
    -- then `g i = g j`.
    have hfi : f i = a ∨ f i = b :=
      (Equiv.swap_apply_ne_self_iff.1 fun h => hi (hi'.trans h)).2
    have hfj : f j = a ∨ f j = b :=
      (Equiv.swap_apply_ne_self_iff.1 fun h => hj (hj'.trans h.symm)).2
    have hij : i ≠ j := by
      rintro rfl
      exact hi hj'
    have hfij : f i ≠ f j := f.injective.ne hij
    apply g.injective.ne hij
    rw [hi', hj']
    rcases hfi with hfi | hfi <;> rcases hfj with hfj | hfj <;>
      simp_all [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · rintro (rfl | rfl)
    · rfl
    · funext i
      exact update_id_swap_apply (f i)

end Function.Embedding

namespace Function

/-- For functions with values in `ℕ`, `n` is `m` with one more at `j` exactly when `n` is positive
at `j` and `m` is `n` with one fewer at `j`. -/
theorem eq_update_add_one_iff {n m : α → ℕ} {j : α} :
    n = update m j (m j + 1) ↔ 0 < n j ∧ m = update n j (n j - 1) := by
  constructor
  · rintro rfl
    refine ⟨by simp, funext fun i ↦ ?_⟩
    simp only [update_apply]
    split_ifs <;> grind
  · rintro ⟨hn, rfl⟩
    funext i
    simp only [update_apply]
    split_ifs <;> grind

/-- For functions with values in `ℕ` and `j ≠ k`: moving one unit from `j` to `k` takes `n` to `m`
exactly when moving one unit from `k` to `j` takes `m` to `n`. -/
theorem update_update_sub_one_add_one_eq_iff {n m : α → ℕ} {j k : α} :
    (j ≠ k ∧ 0 < n j ∧ m = update (update n j (n j - 1)) k (n k + 1)) ↔
      (j ≠ k ∧ 0 < m k) ∧ n = update (update m k (m k - 1)) j (m j + 1) := by
  constructor
  · rintro ⟨hjk, hn, rfl⟩
    refine ⟨⟨hjk, by simp⟩, funext fun i ↦ ?_⟩
    simp only [update_apply]
    split_ifs <;> grind
  · rintro ⟨⟨hjk, hm⟩, rfl⟩
    refine ⟨hjk, by simp, funext fun i ↦ ?_⟩
    simp only [update_apply]
    split_ifs <;> grind

/-- For functions with values in `ℕ` and `n j > 0`, moving one unit from `j` to `k ≠ j` is
determined by the two points: it gives the same function as moving one unit from `a` to `b`
exactly when `a = j` and `b = k`. -/
theorem update_update_sub_one_add_one_inj {n : α → ℕ} {a b j k : α} (hjk : j ≠ k)
    (hj : 0 < n j) :
    update (update n a (n a - 1)) b (n b + 1) = update (update n j (n j - 1)) k (n k + 1) ↔
      a = j ∧ b = k := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hj' := congrFun h j
  have hk' := congrFun h k
  simp only [update_apply, ite_eq_right hjk, ite_eq_right hjk.symm, ite_true] at hj' hk'
  constructor <;> split_ifs at hj' hk' <;> grind

/-- For functions with values in `ℕ` and `n j > 0`, moving one unit from `j` to `k ≠ j` and then
adding one at `j` is adding one at `k`. -/
theorem update_update_sub_one_add_one_add_single {n : α → ℕ} {j k : α} (hjk : j ≠ k)
    (hj : 0 < n j) :
    update (update n j (n j - 1)) k (n k + 1) + Pi.single j 1 = n + Pi.single k 1 := by
  funext i
  simp only [Pi.add_apply, update_apply, Pi.single_apply]
  split_ifs <;> grind

end Function
