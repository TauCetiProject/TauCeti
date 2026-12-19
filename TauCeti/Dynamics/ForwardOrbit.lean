/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The forward orbit of a point under a self-map

For a self-map `f : α → α` of an arbitrary type and a point `x : α`, the *forward orbit* of `x`
is the set `{f^[n] x | n : ℕ}` of all its iterates, including `x = f^[0] x` itself. In arithmetic
dynamics a point is preperiodic exactly when its forward orbit is finite, and a point of canonical
height zero is preperiodic because its forward orbit has bounded height; this file supplies the
set-theoretic API for these arguments.

## Main definitions

* `Function.forwardOrbit f x`: the forward orbit of `x` under `f`, the range of `n ↦ f^[n] x`.

## Main results

* `Function.frequently_iterate_mem_iff` says that removal of an initial segment of an orbit
  preserves infinitely frequent visits.
* `Function.mem_forwardOrbit`: `y` lies in the forward orbit of `x` iff `f^[n] x = y` for
  some `n`.
* `Function.mem_forwardOrbit_iff_exists_lt_ncard`: if the forward orbit of `x` is finite, every
  point of it is reached in fewer iterations than the number of points of the orbit.
* `Function.mem_forwardOrbit_iff_exists_lt_card`: on a finite type, every point of the forward
  orbit of `x` is reached in fewer iterations than the number of points of the type.
* `Function.forwardOrbit_eq_insert`: the forward orbit of `x` is `x` together with the forward
  orbit of `f x`.
* `Function.exists_iterate_eq_iff_exists_iterate_apply_eq`: a point `x ≠ y` reaches `y` under
  iteration of `f` exactly when `f x` does.
* `Set.MapsTo.forwardOrbit_subset_iff`: the forward orbit of `x` is the smallest set containing
  `x` and mapped into itself by `f`.
* `Function.Semiconj.image_forwardOrbit`: a semiconjugacy `g` from `fa` to `fb` maps the forward
  orbit of `x` under `fa` onto the forward orbit of `g x` under `fb`.

The forward orbit is the orbit of `x` under the `ℕ`-action `IterateMulAct f`
(`MulAction.orbit_iterateMulAct`); as a range it is indexed directly by the number of iterations.
Unlike the orbit of a group action, it only moves forwards: under `n ↦ n + 1` on `ℤ`, the point
`1` is not in the forward orbit of `2`.

## References

* J. H. Silverman, *Lecture notes on arithmetic dynamics*, Arizona Winter School 2010, §1.
* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*,
  Compositio Math. 89 (1993), §1.
-/

public section

open Set

namespace Function

variable {α β : Type*} {f : α → α} {x y : α}

open Filter in
/-- An orbit visits `s` infinitely often if and only if its tail after `k` steps does. -/
theorem frequently_iterate_mem_iff {s : Set α} (k : ℕ) :
    (∃ᶠ n in atTop, f^[n] (f^[k] x) ∈ s) ↔ ∃ᶠ n in atTop, f^[n] x ∈ s := by
  conv_rhs => rw [← map_add_atTop_eq_nat k, frequently_map]
  simp only [iterate_add_apply]

/-- The forward orbit `{f^[n] x | n : ℕ}` of a point `x` under a self-map `f`. It contains `x`
itself, as `f^[0] x`. -/
def forwardOrbit (f : α → α) (x : α) : Set α :=
  range fun n : ℕ ↦ f^[n] x

theorem forwardOrbit_def (f : α → α) (x : α) :
    forwardOrbit f x = range fun n : ℕ ↦ f^[n] x :=
  (rfl)

theorem mem_forwardOrbit : y ∈ forwardOrbit f x ↔ ∃ n : ℕ, f^[n] x = y :=
  Iff.rfl

@[simp]
theorem iterate_mem_forwardOrbit (f : α → α) (x : α) (n : ℕ) : f^[n] x ∈ forwardOrbit f x :=
  ⟨n, rfl⟩

@[simp]
theorem self_mem_forwardOrbit (f : α → α) (x : α) : x ∈ forwardOrbit f x :=
  iterate_mem_forwardOrbit f x 0

@[simp]
theorem apply_mem_forwardOrbit (f : α → α) (x : α) : f x ∈ forwardOrbit f x :=
  iterate_mem_forwardOrbit f x 1

/-- The forward orbit of `x` is the smallest set containing `x` and mapped into itself by `f`. -/
theorem _root_.Set.MapsTo.forwardOrbit_subset_iff {s : Set α} (hs : MapsTo f s s) :
    forwardOrbit f x ⊆ s ↔ x ∈ s :=
  ⟨fun h ↦ h (self_mem_forwardOrbit f x), fun hx _ ⟨n, hn⟩ ↦ hn ▸ hs.iterate n hx⟩

/-- `f` maps the forward orbit of any point into itself. -/
theorem mapsTo_forwardOrbit (f : α → α) (x : α) : MapsTo f (forwardOrbit f x) (forwardOrbit f x) :=
  by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, iterate_succ_apply' f n x⟩

theorem forwardOrbit_subset_of_mem (hy : y ∈ forwardOrbit f x) :
    forwardOrbit f y ⊆ forwardOrbit f x :=
  (mapsTo_forwardOrbit f x).forwardOrbit_subset_iff.2 hy

theorem forwardOrbit_apply_iterate_subset (f : α → α) (x : α) (n : ℕ) :
    forwardOrbit f (f^[n] x) ⊆ forwardOrbit f x :=
  forwardOrbit_subset_of_mem (iterate_mem_forwardOrbit f x n)

theorem forwardOrbit_apply_subset (f : α → α) (x : α) : forwardOrbit f (f x) ⊆ forwardOrbit f x :=
  forwardOrbit_apply_iterate_subset f x 1

/-- The forward orbit of `x` is `x` together with the forward orbit of `f x`. -/
theorem forwardOrbit_eq_insert (f : α → α) (x : α) :
    forwardOrbit f x = insert x (forwardOrbit f (f x)) := by
  refine (insert_subset (self_mem_forwardOrbit f x) (forwardOrbit_apply_subset f x)).antisymm' ?_
  rintro _ ⟨_ | n, rfl⟩
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨n, (iterate_succ_apply f n x).symm⟩

/-- A point `x ≠ y` reaches `y` under iteration of `f` exactly when its image `f x` does. -/
theorem exists_iterate_eq_iff_exists_iterate_apply_eq (hxy : x ≠ y) :
    (∃ n : ℕ, f^[n] x = y) ↔ ∃ n : ℕ, f^[n] (f x) = y := by
  simp only [← mem_forwardOrbit, forwardOrbit_eq_insert f x, Set.mem_insert_iff, hxy.symm,
    false_or]

/-- If every point reaches `y` by iterating `f`, there is a natural-valued height that
strictly decreases under `f` away from `y`. The point `y` need not be fixed by `f`. -/
theorem exists_height_of_forall_exists_iterate_eq (h : ∀ x : α, ∃ n : ℕ, f^[n] x = y) :
    ∃ d : α → ℕ, ∀ x, x ≠ y → d (f x) < d x := by
  classical
  let d (x : α) := Nat.find (h x)
  refine ⟨d, fun x hx ↦ ?_⟩
  have hpos : 0 < d x := by
    refine Nat.pos_of_ne_zero fun hzero ↦ hx ?_
    simpa only [d, hzero, iterate_zero, id_eq] using Nat.find_spec (h x)
  refine lt_of_le_of_lt (Nat.find_min' (h (f x)) ?_) (Nat.sub_one_lt_of_lt hpos)
  rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  exact Nat.find_spec (h x)

/-- The forward orbit of `x` under an iterate `f^[k]` is contained in its forward orbit under
`f`. -/
theorem forwardOrbit_iterate_subset (f : α → α) (x : α) (k : ℕ) :
    forwardOrbit f^[k] x ⊆ forwardOrbit f x := by
  rintro _ ⟨n, rfl⟩
  exact ⟨k * n, congrFun (iterate_mul f k n) x⟩

@[simp]
theorem forwardOrbit_id (x : α) : forwardOrbit id x = {x} := by
  simp [forwardOrbit]

/-- The forward orbit of a fixed point is the singleton of that point. -/
theorem IsFixedPt.forwardOrbit_eq (hx : IsFixedPt f x) : forwardOrbit f x = {x} := by
  simp [forwardOrbit, iterate_fixed hx]

/-- A semiconjugacy `g` from `fa` to `fb` maps the forward orbit of `x` under `fa` onto the forward
orbit of `g x` under `fb`. -/
theorem Semiconj.image_forwardOrbit {fa : α → α} {fb : β → β} {g : α → β}
    (h : Semiconj g fa fb) (x : α) : g '' forwardOrbit fa x = forwardOrbit fb (g x) := by
  simp only [forwardOrbit, ← range_comp, comp_def, (h.iterate_right _).eq]

/-- The forward orbit of `f x` is the image of the forward orbit of `x` under `f`. -/
theorem forwardOrbit_apply (f : α → α) (x : α) : forwardOrbit f (f x) = f '' forwardOrbit f x :=
  (Semiconj.image_forwardOrbit (Commute.refl f) x).symm

/-- If the forward orbit of `x` is finite, a point `y` lies in it exactly when it is reached
from `x` in fewer iterations of `f` than the number of points of the orbit. -/
theorem mem_forwardOrbit_iff_exists_lt_ncard (hfin : (forwardOrbit f x).Finite) :
    y ∈ forwardOrbit f x ↔ ∃ n < (forwardOrbit f x).ncard, f^[n] x = y := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  have hex : ∃ n, f^[n] x = y := mem_forwardOrbit.1 h
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  set k := Nat.find hex
  -- Two iterates up to the first visit `k` cannot agree: a repetition would shorten the path.
  have key : ∀ i j : ℕ, i < j → j ≤ k → f^[i] x ≠ f^[j] x := by
    intro i j hij hjk heq
    have : f^[k - j + i] x = y := by
      rw [iterate_add_apply, heq, ← iterate_add_apply, Nat.sub_add_cancel hjk]
      exact Nat.find_spec hex
    exact Nat.find_min hex (by omega) this
  have hinj : Injective fun i : Fin (k + 1) ↦
      (⟨f^[i] x, iterate_mem_forwardOrbit f x i⟩ : forwardOrbit f x) := by
    intro i j hij
    replace hij : f^[i] x = f^[j] x := congrArg Subtype.val hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key _ _ h (by omega))
    · exact Fin.ext h
    · exact absurd hij.symm (key _ _ h (by omega))
  have := hfin.to_subtype
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

/-- On a finite type, a point `y` lies in the forward orbit of `x` exactly when it is reached
from `x` in fewer iterations of `f` than the number of points. -/
theorem mem_forwardOrbit_iff_exists_lt_card [Finite α] :
    y ∈ forwardOrbit f x ↔ ∃ n < Nat.card α, f^[n] x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  obtain ⟨n, hn, hy⟩ := (mem_forwardOrbit_iff_exists_lt_ncard (toFinite _)).1 h
  exact ⟨n, hn.trans_le (ncard_le_card _), hy⟩

end Function
