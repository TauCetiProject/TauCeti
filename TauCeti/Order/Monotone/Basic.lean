/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.SuccPred.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Order.SuccPred.Nat

/-!
# Monotonicity on sets: point updates, grids and two-sided minima

No function is both strictly monotone and strictly antitone on a set with two points
(`Set.Nontrivial.not_strictMonoOn_and_strictAntiOn`).

Redefining a function at a single point `a` keeps it strictly monotone on a set `s` as long as
the new value lies strictly between the values at the points of `s` on either side of `a`
(`StrictMonoOn.update`). For instance, a crossing time may be moved along a parameter interval
containing no other crossing time without changing the order of the crossings.

Likewise, redefining a monotone (antitone) function at a single point keeps it monotone (antitone)
as long as the new value lies between its values on either side (`Monotone.update`,
`Antitone.update`).

A function strictly monotone on `s` maps the part of `s` above `a ∈ s` onto the part of `f '' s`
above `f a` (`StrictMonoOn.image_Ioi_inter`).

The consecutive intervals `[f i, f (i + 1)]`, `i < n`, of a grid `f` monotone through its last
point `f n` follow one another: of two distinct ones, one ends before the other starts
(`MonotoneOn.pairwise_succ_le_or_succ_le`). For a monotone `ℤ`-indexed sequence, a point strictly
inside one of these intervals lies in no other (`Monotone.mem_Icc_iff_eq_of_mem_Ioo`). For a
monotone `ℕ`-indexed sequence, a point between two of its values that is not itself a value lies
strictly inside one of these intervals (`Monotone.exists_mem_Ioo_of_mem_Ioo`).

A decreasing surjection of a closed interval `[a, b]` onto itself exchanges its endpoints
(`Antitone.coe_apply_eq_left_of_surjective`, `Antitone.coe_apply_eq_right_of_surjective`).

A strictly increasing family indexed by an order without a maximum lies strictly below exactly
its upper bounds (`StrictMono.forall_lt_iff_mem_upperBounds_range`), so it attains none of them
(`StrictMono.notMem_range_of_mem_upperBounds`).

An injective function is weakly increasing on every level set of a map `f` exactly when it is
strictly increasing on every level set of `f`
(`Function.Injective.forall_le_imp_le_iff_forall_lt_imp_lt`).

If a map to a linear order is injective on every level set of `f`, so is every map that is strictly
increasing along it on every level set of `f`
(`Function.Injective.prodMk_of_forall_lt_imp_lt`).

A monotone map applied coordinatewise is monotone on functions (`Monotone.comp_left`), so
Mathlib's `Monotone.mapsTo_Icc`, `Monotone.map_isLeast` and `Monotone.map_isGreatest` apply to it:
it maps the box `Set.Icc l u` into `Set.Icc (f ∘ l) (f ∘ u)`, attaining both bounds when `l ≤ u`.

A monotone map sending every point to a nonzero element sends two points with a common lower
bound to elements that meet (`Monotone.inf_ne_bot_of_exists_le_le`).

For a monotone map `f`, `f x < f z` exactly when `x < z`, provided `z ≤ x` whenever `f z = f x`
(`Monotone.lt_iff_lt_of_eq_imp_le`).

Let `f` be a monotone self-map of a linear order with values in `Set.Iic c`, such that `x ≤ f x` for
`x ≤ c`; for instance, `f` first replaces `x` by `min x c`, and then rounds up in `Set.Iic c`. The
inequality `x ≤ f x` fails for `x > c`, but `f` is constant after such an `x`, so `x ≤ f x` as soon
as `f x < f y` for some `y` (`Monotone.le_apply_of_apply_lt_apply`).

A monotone map on an order with a least and a greatest element is constant as soon as it takes
the same value at both, since every value lies between those two
(`Monotone.forall_apply_eq_iff_apply_bot_eq_apply_top`).

Composing a function monotone or antitone on `[c, ∞)` with `x ↦ x ⊔ c` yields a globally monotone
or antitone function (`MonotoneOn.comp_sup_right`, `AntitoneOn.comp_sup_right`), and dually for
`(-∞, c]` and `x ↦ x ⊓ c` (`MonotoneOn.comp_inf_right`, `AntitoneOn.comp_inf_right`).

When elements have predecessors, as in `ℕ`, a function monotone or antitone on `(-∞, c)` agrees
there with a globally monotone or antitone function (`MonotoneOn.exists_monotone_eqOn_Iio`,
`AntitoneOn.exists_antitone_eqOn_Iio`).

A function which agrees on every `(-∞, t]` with a monotone (antitone) function, which may depend on
`t`, is monotone (antitone) (`TauCeti.monotone_of_forall_exists_eqOn_Iic`,
`TauCeti.antitone_of_forall_exists_eqOn_Iic`).

A function on a linearly ordered domain that decreases on `s ∩ (-∞, a]` and increases
on `s ∩ [a, ∞)` attains its global minimum on `s` at `a` (`TauCeti.le_of_antitoneOn_monotoneOn`),
strictly so away from `a` when both halves are strict (`TauCeti.lt_of_strictAntiOn_strictMonoOn`).

A function on a linearly ordered domain that takes one value on `(-∞, a]` and a different value on
`[b, ∞)`, such as a profile going from `0` to `1`, has `a ≤ b`
(`TauCeti.le_of_forall_le_eq_of_forall_ge_eq`).

## Main results

* `Set.Nontrivial.not_strictMonoOn_and_strictAntiOn`: no function is both strictly monotone and
  strictly antitone on a set with two points.
* `StrictMonoOn.update`: a function strictly monotone on `s \ {a}`, updated at `a` to a value
  above its values before `a` and below its values after `a`, is strictly monotone on `s`.
* `Monotone.update`, `Antitone.update`: a monotone (antitone) function updated at `a` to a value
  between its values before and after `a` stays monotone (antitone).
* `StrictMonoOn.image_Ioi_inter`: `f '' ((a, ∞) ∩ s) = (f a, ∞) ∩ f '' s` for `f` strictly
  monotone on `s` and `a ∈ s`.
* `MonotoneOn.pairwise_succ_le_or_succ_le`: distinct consecutive intervals of a monotone grid
  overlap at most at an endpoint.
* `Monotone.mem_Icc_iff_eq_of_mem_Ioo`: a point strictly inside the interval `(a k, a (k + 1))`
  of a monotone `ℤ`-indexed sequence lies in `[a q, a (q + 1)]` exactly when `q = k`.
* `Monotone.exists_mem_Ioo_of_mem_Ioo`: a point of `(f i, f j)` that is not a value of a
  monotone sequence `f : ℕ → α` lies in a gap `(f l, f (l + 1))` with `i ≤ l < j`.
* `Antitone.coe_apply_eq_left_of_surjective`, `Antitone.coe_apply_eq_right_of_surjective`: an
  antitone surjection of `[a, b]` onto itself sends `b` to `a` and `a` to `b`.
* `StrictMono.forall_lt_iff_mem_upperBounds_range`: for `f` strictly monotone on an index order
  without a maximum, `f i < a` for all `i` exactly when `a` is an upper bound of `range f`.
* `StrictMono.notMem_range_of_mem_upperBounds`: for such `f`, no upper bound of `range f` is a value
  of `f`.
* `Antitone.induction_int`: induction on antitone integer functions on a finite preorder, from the
  functions with values in some `{m, m + 1}` by addition.
* `IsCofinal.forall_of_antitone`: an antitone predicate true on a cofinal set is true everywhere.
* `Monotone.comp_left`: a monotone map applied coordinatewise, `g ↦ f ∘ g`, is monotone.
* `Monotone.inf_ne_bot_of_exists_le_le`: a monotone map into nonzero elements sends two points
  with a common lower bound to elements whose infimum is nonzero.
* `Monotone.lt_iff_lt_of_eq_imp_le`: for `f` monotone, `f x < f z ↔ x < z` when `f z = f x`
  forces `z ≤ x`.
* `Monotone.le_apply_of_apply_lt_apply`: if `f` is monotone with values in `Iic c` and `x ≤ f x` on
  `Iic c`, then `x ≤ f x` whenever `f x < f y` for some `y`.
* `Monotone.forall_apply_eq_iff_apply_bot_eq_apply_top`: a monotone map on an order with `⊥` and
  `⊤` is constant exactly when `f ⊥ = f ⊤`.
* `MonotoneOn.comp_sup_right`, `AntitoneOn.comp_sup_right`: if `f` is monotone (antitone) on
  `Ici c`, then `x ↦ f (x ⊔ c)` is monotone (antitone).
* `MonotoneOn.comp_inf_right`, `AntitoneOn.comp_inf_right`: if `f` is monotone (antitone) on
  `Iic c`, then `x ↦ f (x ⊓ c)` is monotone (antitone).
* `MonotoneOn.exists_monotone_eqOn_Iio`, `AntitoneOn.exists_antitone_eqOn_Iio`: a function monotone
  (antitone) on `Iio c` agrees there with a monotone (antitone) function.
* `TauCeti.monotone_of_forall_exists_eqOn_Iic`, `TauCeti.antitone_of_forall_exists_eqOn_Iic`: a
  function which agrees on every `Iic t` with some monotone (antitone) function is monotone
  (antitone).
* `TauCeti.le_of_antitoneOn_monotoneOn`: if `f` is antitone on `s ∩ Iic a` and monotone on
  `s ∩ Ici a` with `a ∈ s`, then `f a ≤ f x` for all `x ∈ s`.
* `TauCeti.lt_of_strictAntiOn_strictMonoOn`: if `f` is strictly antitone on `s ∩ Iic a` and
  strictly monotone on `s ∩ Ici a` with `a ∈ s`, then `f a < f x` for all `x ∈ s` with `x ≠ a`.
* `TauCeti.le_of_forall_le_eq_of_forall_ge_eq`: if `f = c` on `Iic a` and `f = d` on `Ici b`
  with `c ≠ d`, then `a ≤ b`.
-/

public section

open Function Set

/-- **Induction on antitone integer functions.** Every antitone function from a finite preorder to
`ℤ` is a sum of antitone functions each of which has values in `{m, m + 1}` for some `m`. So a
property of antitone functions holds for all of them if it holds for these and is preserved by
addition. -/
@[elab_as_elim]
theorem Antitone.induction_int {ι : Type*} [Preorder ι] [Finite ι]
    {P : ∀ μ : ι → ℤ, Antitone μ → Prop}
    (step : ∀ μ hμ, (∃ m, ∀ i, μ i = m ∨ μ i = m + 1) → P μ hμ)
    (add : ∀ μ ν (hμ : Antitone μ) (hν : Antitone ν), P μ hμ → P ν hν →
      P (μ + ν) fun _ _ h ↦ Int.add_le_add (hμ h) (hν h))
    {μ : ι → ℤ} (hμ : Antitone μ) : P μ hμ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i j, μ i ≤ μ j + N := by
    obtain ⟨a, ha⟩ := (finite_range μ).bddAbove
    obtain ⟨b, hb⟩ := (finite_range μ).bddBelow
    refine ⟨(a - b).toNat, fun i j ↦ ?_⟩
    have := ha ⟨i, rfl⟩
    have := hb ⟨j, rfl⟩
    omega
  rcases isEmpty_or_nonempty ι with h | h
  · exact step μ hμ ⟨0, h.elim⟩
  induction N generalizing μ with
  | zero =>
    obtain ⟨j⟩ := h
    exact step μ hμ ⟨μ j, fun i ↦
      .inl (le_antisymm (by simpa using hN i j) (by simpa using hN j i))⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ := Finite.exists_min μ
    -- Split off the indicator of the entries above the minimum.
    have h₁ : Antitone fun i ↦ if μ j < μ i then (1 : ℤ) else 0 := fun a b hab ↦ by
      have := hμ hab
      dsimp only
      split_ifs <;> omega
    have h₂ : Antitone fun i ↦ max (μ j) (μ i - 1) := fun a b hab ↦ by
      have := hμ hab
      dsimp only
      omega
    have h : μ = (fun i ↦ if μ j < μ i then 1 else 0) + fun i ↦ max (μ j) (μ i - 1) := by
      ext i
      have := hj i
      simp only [Pi.add_apply]
      split_ifs <;> omega
    have := add _ _ h₁ h₂ (step _ h₁ ⟨0, fun i ↦ by split_ifs <;> simp⟩) (ih h₂ fun a b ↦ by
      have := hN a j
      have := hj b
      omega)
    simpa only [← h] using this

/-- An injective function `u` is weakly increasing on every level set of `f` exactly when it is
strictly increasing on every level set of `f`. -/
theorem Function.Injective.forall_le_imp_le_iff_forall_lt_imp_lt {ι α β : Type*} [PartialOrder ι]
    [PartialOrder β] {u : ι → β} (hu : Function.Injective u) {f : ι → α} :
    (∀ ⦃a b⦄, a ≤ b → f a = f b → u a ≤ u b) ↔ ∀ ⦃a b⦄, a < b → f a = f b → u a < u b :=
  ⟨fun h _ _ hab heq ↦ (h hab.le heq).lt_of_ne (hu.ne hab.ne), fun h _ _ hab heq ↦
    hab.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (h hlt heq).le⟩

/-- Let `l` be a map to a linear order that is injective on every level set of `f`. If `u` is
strictly increasing along `l` on every level set of `f`, then `u` is injective on every level set
of `f`. -/
theorem Function.Injective.prodMk_of_forall_lt_imp_lt {ι α β γ : Type*} [LinearOrder β]
    [Preorder γ] {f : ι → α} {l : ι → β} {u : ι → γ} (hl : Injective fun a ↦ (f a, l a))
    (hu : ∀ a b, f a = f b → l a < l b → u a < u b) : Injective fun a ↦ (f a, u a) := fun a b h ↦ by
  obtain ⟨hf, hab⟩ := Prod.ext_iff.1 h
  refine hl (Prod.ext hf (le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_)))
  · exact (hu b a hf.symm hlt).ne' hab
  · exact (hu a b hf hlt).ne hab

/-- A monotone map with values in `Set.Iic c` which moves the points of `Set.Iic c` to the right
only fails to move a point to the right if it is constant after that point. -/
theorem Monotone.le_apply_of_apply_lt_apply {α : Type*} [LinearOrder α] {f : α → α} {c : α}
    (hf : Monotone f) (hfc : ∀ x, f x ≤ c) (hle : ∀ x ≤ c, x ≤ f x) ⦃x y : α⦄ (h : f x < f y) :
    x ≤ f x := by
  refine hle x (not_lt.1 fun hcx ↦ h.not_ge ?_)
  exact (hfc y).trans ((hle c le_rfl).trans (hf hcx.le))

/-- An antitone predicate on a preorder holds everywhere if it holds on a cofinal set. -/
theorem IsCofinal.forall_of_antitone {α : Type*} [Preorder α] {s : Set α} {p : α → Prop}
    (hs : IsCofinal s) (hp : Antitone p) (h : ∀ a ∈ s, p a) (a : α) : p a := by
  obtain ⟨b, hb, hab⟩ := hs a
  exact hp hab (h b hb)

/-- A function is not both strictly monotone and strictly antitone on a set with two points. -/
theorem Set.Nontrivial.not_strictMonoOn_and_strictAntiOn {α β : Type*} [LinearOrder α]
    [Preorder β] {f : α → β} {s : Set α} (hs : s.Nontrivial) :
    ¬(StrictMonoOn f s ∧ StrictAntiOn f s) := by
  rintro ⟨hm, ha⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hs
  rcases hxy.lt_or_gt with h | h
  · exact lt_asymm (hm hx hy h) (ha hx hy h)
  · exact lt_asymm (hm hy hx h) (ha hy hx h)

/-- Updating a function at `a` keeps it strictly monotone on `s`, provided it is strictly
monotone on `s` away from `a` and the new value `b` lies above the values at points of `s` before
`a` and below those at points of `s` after `a`. -/
theorem StrictMonoOn.update {α β : Type*} [Preorder α] [Preorder β] [DecidableEq α] {f : α → β}
    {s : Set α} {a : α} (hf : StrictMonoOn f (s \ {a})) {b : β}
    (hlt : ∀ t ∈ s, t < a → f t < b) (hgt : ∀ t ∈ s, a < t → b < f t) :
    StrictMonoOn (update f a b) s := by
  intro x hx y hy hxy
  by_cases hxa : x = a
  · subst hxa
    rw [update_self, update_of_ne hxy.ne']
    exact hgt y hy hxy
  by_cases hya : y = a
  · subst hya
    rw [update_self, update_of_ne hxa]
    exact hlt x hx hxy
  rw [update_of_ne hxa, update_of_ne hya]
  exact hf ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy

/-- Updating a monotone function at `a` keeps it monotone, provided the new value `b` lies above
the values at points before `a` and below those at points after `a`. -/
theorem Monotone.update {α β : Type*} [PartialOrder α] [Preorder β] [DecidableEq α] {f : α → β}
    (hf : Monotone f) {a : α} {b : β} (hlt : ∀ t < a, f t ≤ b) (hgt : ∀ t, a < t → b ≤ f t) :
    Monotone (update f a b) := by
  intro x y hxy
  by_cases hxa : x = a <;> by_cases hya : y = a
  · subst hxa hya
    exact le_rfl
  · subst hxa
    rw [update_self, update_of_ne hya]
    exact hgt y (lt_of_le_of_ne hxy (Ne.symm hya))
  · subst hya
    rw [update_self, update_of_ne hxa]
    exact hlt x (lt_of_le_of_ne hxy hxa)
  · rw [update_of_ne hxa, update_of_ne hya]
    exact hf hxy

/-- Updating an antitone function at `a` keeps it antitone, provided the new value `b` lies below
the values at points before `a` and above those at points after `a`. -/
theorem Antitone.update {α β : Type*} [PartialOrder α] [Preorder β] [DecidableEq α] {f : α → β}
    (hf : Antitone f) {a : α} {b : β} (hlt : ∀ t < a, b ≤ f t) (hgt : ∀ t, a < t → f t ≤ b) :
    Antitone (update f a b) :=
  -- `Antitone f` is by definition `Monotone f` with `f` valued in the order dual `βᵒᵈ`.
  Monotone.update (β := βᵒᵈ) hf hlt hgt

/-- A function strictly monotone on `s` maps `(a, ∞) ∩ s` onto `(f a, ∞) ∩ f '' s`, for
`a ∈ s`. -/
theorem StrictMonoOn.image_Ioi_inter {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β}
    {s : Set α} (hf : StrictMonoOn f s) {a : α} (ha : a ∈ s) :
    f '' (Ioi a ∩ s) = Ioi (f a) ∩ f '' s := by
  ext y
  constructor
  · rintro ⟨x, ⟨hax, hx⟩, rfl⟩
    exact ⟨hf ha hx hax, mem_image_of_mem f hx⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨(hf.lt_iff_lt ha hx).1 hy, hx⟩, rfl⟩

/-- Distinct consecutive intervals `[f i, f (i + 1)]`, `i < n`, of a grid monotone through its last
point `f n` overlap at most at an endpoint: one of them ends before the other starts. -/
theorem MonotoneOn.pairwise_succ_le_or_succ_le {α : Type*} [Preorder α] {f : ℕ → α} {n : ℕ}
    (hf : MonotoneOn f (Iic n)) :
    (Iio n).Pairwise fun i j ↦ f (i + 1) ≤ f j ∨ f (j + 1) ≤ f i := by
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hf (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (mem_Iic.mpr (le_of_lt hj))
      (Nat.succ_le_of_lt h))
  · exact Or.inr (hf (mem_Iic.mpr (Nat.succ_le_of_lt hj)) (mem_Iic.mpr (le_of_lt hi))
      (Nat.succ_le_of_lt h))

/-- A point strictly inside the interval `(a k, a (k + 1))` of a monotone `ℤ`-indexed sequence `a`
lies in the closed interval `[a q, a (q + 1)]` exactly when `q = k`. -/
theorem Monotone.mem_Icc_iff_eq_of_mem_Ioo {α : Type*} [Preorder α] {a : ℤ → α}
    (ha : Monotone a) {x : α} {k : ℤ} (hx : x ∈ Ioo (a k) (a (k + 1))) {q : ℤ} :
    x ∈ Icc (a q) (a (q + 1)) ↔ q = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨hx.1.le, hx.2.le⟩⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h.2.trans_lt ((ha (by omega)).trans_lt hx.1)).false
  · exact ((hx.2.trans_le (ha (by omega))).trans_le h.1).false

/-- A point of `(f i, f j)` that is not a value of the monotone sequence `f : ℕ → α` lies strictly
inside one of the intervals `(f l, f (l + 1))` with `i ≤ l < j`. -/
theorem Monotone.exists_mem_Ioo_of_mem_Ioo {α : Type*} [LinearOrder α] {f : ℕ → α}
    (hf : Monotone f) {i j : ℕ} {x : α} (hx : x ∈ Ioo (f i) (f j)) (hxf : ∀ m, f m ≠ x) :
    ∃ l, i ≤ l ∧ l < j ∧ x ∈ Ioo (f l) (f (l + 1)) := by
  have hx' : x ∈ ⋃ l ∈ Ico i j, Ioc (f l) (f (Order.succ l)) := by
    rw [hf.biUnion_Ico_Ioc_map_succ i j]
    exact Ioo_subset_Ioc_self hx
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
  rw [Order.succ_eq_add_one] at hxl
  exact ⟨l, hl.1, hl.2, hxl.1, hxl.2.lt_of_ne (hxf _).symm⟩

/-- An antitone surjection of `[a, b]` onto itself sends `b` to `a`. -/
theorem Antitone.coe_apply_eq_left_of_surjective {α : Type*} [PartialOrder α] {a b : α}
    {f : Icc a b → Icc a b} (hf : Antitone f) (hs : Surjective f) {y : Icc a b}
    (hy : (y : α) = b) : (f y : α) = a := by
  obtain ⟨z, hz⟩ := hs ⟨a, left_mem_Icc.2 (y.property.1.trans y.property.2)⟩
  have hzy : z ≤ y := Subtype.coe_le_coe.1 (by rw [hy]; exact z.property.2)
  exact le_antisymm (by simpa [hz] using Subtype.coe_le_coe.2 (hf hzy)) (f y).property.1

/-- An antitone surjection of `[a, b]` onto itself sends `a` to `b`. -/
theorem Antitone.coe_apply_eq_right_of_surjective {α : Type*} [PartialOrder α] {a b : α}
    {f : Icc a b → Icc a b} (hf : Antitone f) (hs : Surjective f) {y : Icc a b}
    (hy : (y : α) = a) : (f y : α) = b := by
  obtain ⟨z, hz⟩ := hs ⟨b, right_mem_Icc.2 (y.property.1.trans y.property.2)⟩
  have hzy : y ≤ z := Subtype.coe_le_coe.1 (by rw [hy]; exact z.property.1)
  exact le_antisymm (f y).property.2 (by simpa [hz] using Subtype.coe_le_coe.2 (hf hzy))

/-- A strictly increasing family indexed by an order without a maximum lies strictly below exactly
its upper bounds. -/
theorem StrictMono.forall_lt_iff_mem_upperBounds_range {α ι : Type*} [Preorder α] [Preorder ι]
    [NoMaxOrder ι] {f : ι → α} (hf : StrictMono f) {a : α} :
    (∀ i, f i < a) ↔ a ∈ upperBounds (Set.range f) := by
  rw [mem_upperBounds, Set.forall_mem_range]
  exact ⟨fun h i => (h i).le, fun h i => let ⟨j, hj⟩ := exists_gt i; (hf hj).trans_le (h j)⟩

/-- A strictly increasing family indexed by an order without a maximum attains none of its upper
bounds. -/
theorem StrictMono.notMem_range_of_mem_upperBounds {α ι : Type*} [Preorder α] [Preorder ι]
    [NoMaxOrder ι] {f : ι → α} (hf : StrictMono f) {a : α} (ha : a ∈ upperBounds (Set.range f)) :
    a ∉ Set.range f :=
  fun ⟨i, hi⟩ => (hf.forall_lt_iff_mem_upperBounds_range.2 ha i).ne hi

/-- A monotone map applied coordinatewise is monotone: `g ↦ f ∘ g` is monotone for the pointwise
order on functions. -/
theorem Monotone.comp_left {ι α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (hf : Monotone f) : Monotone (f ∘ · : (ι → α) → ι → β) :=
  fun _ _ h => hf.comp_le_comp_left h

/-- A monotone map sending every point to a nonzero element sends two points with a common lower
bound to elements that meet. -/
theorem Monotone.inf_ne_bot_of_exists_le_le {α β : Type*} [Preorder α] [SemilatticeInf β]
    [OrderBot β] {f : α → β} (hf : Monotone f) (hf₀ : ∀ a, f a ≠ ⊥) {a b : α}
    (h : ∃ c, c ≤ a ∧ c ≤ b) : f a ⊓ f b ≠ ⊥ := by
  obtain ⟨c, hca, hcb⟩ := h
  exact fun h' ↦ hf₀ c (le_bot_iff.1 (h' ▸ le_inf (hf hca) (hf hcb)))

/-- For a monotone map `f`, `f x < f z` exactly when `x < z`, as long as `z ≤ x` whenever
`f z = f x`. -/
theorem Monotone.lt_iff_lt_of_eq_imp_le {α β : Type*} [LinearOrder α] [PartialOrder β]
    {f : α → β} (hf : Monotone f) {x z : α} (h : f z = f x → z ≤ x) : f x < f z ↔ x < z :=
  ⟨hf.reflect_lt, fun hxz => (hf hxz.le).lt_of_ne fun he => (h he.symm).not_gt hxz⟩

/-- A monotone map on an order with a least and a greatest element is constant exactly when it
takes the same value at `⊥` and at `⊤`. -/
theorem Monotone.forall_apply_eq_iff_apply_bot_eq_apply_top {α β : Type*} [Preorder α]
    [OrderBot α] [OrderTop α] [PartialOrder β] {f : α → β} (hf : Monotone f) :
    (∀ a b, f a = f b) ↔ f ⊥ = f ⊤ := by
  refine ⟨fun h ↦ h ⊥ ⊤, fun h a b ↦ ?_⟩
  have key (c : α) : f c = f ⊥ := hf.eq_of_ge_of_le h bot_le le_top
  rw [key a, key b]

/-- If `f` is monotone on `[c, ∞)`, then `x ↦ f (x ⊔ c)` is monotone. -/
theorem MonotoneOn.comp_sup_right {α β : Type*} [SemilatticeSup α] [Preorder β] {f : α → β}
    {c : α} (hf : MonotoneOn f (Ici c)) : Monotone (fun x => f (x ⊔ c)) :=
  fun _ _ h => hf le_sup_right le_sup_right (sup_le_sup_right h c)

/-- If `f` is antitone on `[c, ∞)`, then `x ↦ f (x ⊔ c)` is antitone. -/
theorem AntitoneOn.comp_sup_right {α β : Type*} [SemilatticeSup α] [Preorder β] {f : α → β}
    {c : α} (hf : AntitoneOn f (Ici c)) : Antitone (fun x => f (x ⊔ c)) :=
  fun _ _ h => hf le_sup_right le_sup_right (sup_le_sup_right h c)

/-- If `f` is monotone on `(-∞, c]`, then `x ↦ f (x ⊓ c)` is monotone. -/
theorem MonotoneOn.comp_inf_right {α β : Type*} [SemilatticeInf α] [Preorder β] {f : α → β}
    {c : α} (hf : MonotoneOn f (Iic c)) : Monotone (fun x => f (x ⊓ c)) :=
  fun _ _ h => hf inf_le_right inf_le_right (inf_le_inf_right c h)

/-- If `f` is antitone on `(-∞, c]`, then `x ↦ f (x ⊓ c)` is antitone. -/
theorem AntitoneOn.comp_inf_right {α β : Type*} [SemilatticeInf α] [Preorder β] {f : α → β}
    {c : α} (hf : AntitoneOn f (Iic c)) : Antitone (fun x => f (x ⊓ c)) :=
  fun _ _ h => hf inf_le_right inf_le_right (inf_le_inf_right c h)

/-- A function that is monotone on `(-∞, c)`, in an order with predecessors, agrees there with a
monotone function. No boundedness is needed, unlike in `MonotoneOn.exists_monotone_extension`. -/
theorem MonotoneOn.exists_monotone_eqOn_Iio {α β : Type*} [Preorder α] [PredOrder α] [Preorder β]
    {f : α → β} {c : α} (hf : MonotoneOn f (Iio c)) :
    ∃ g : α → β, Monotone g ∧ EqOn f g (Iio c) := by
  classical
  refine ⟨fun x ↦ if x < c then f x else f (Order.pred c), fun x y hxy ↦ ?_,
    fun x hx ↦ (ite_eq_left hx).symm⟩
  dsimp only
  split_ifs with hx hy hy
  · exact hf hx hy hxy
  · exact hf hx (Order.pred_lt_of_not_isMin hx.not_isMin) (Order.le_pred_of_lt hx)
  · exact (hx (hxy.trans_lt hy)).elim
  · exact le_rfl

/-- A function that is antitone on `(-∞, c)`, in an order with predecessors, agrees there with an
antitone function. No boundedness is needed, unlike in `AntitoneOn.exists_antitone_extension`. -/
theorem AntitoneOn.exists_antitone_eqOn_Iio {α β : Type*} [Preorder α] [PredOrder α] [Preorder β]
    {f : α → β} {c : α} (hf : AntitoneOn f (Iio c)) :
    ∃ g : α → β, Antitone g ∧ EqOn f g (Iio c) :=
  hf.dual_right.exists_monotone_eqOn_Iio

namespace TauCeti

/-- A function which agrees on every `(-∞, t]` with a monotone function, which may depend on `t`, is
monotone. -/
theorem monotone_of_forall_exists_eqOn_Iic {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (h : ∀ t, ∃ g : α → β, Monotone g ∧ EqOn f g (Iic t)) : Monotone f := fun s t hst ↦ by
  obtain ⟨g, hg, hfg⟩ := h t
  simpa only [hfg (mem_Iic.2 hst), hfg self_mem_Iic] using hg hst

/-- A function which agrees on every `(-∞, t]` with an antitone function, which may depend on `t`,
is antitone. -/
theorem antitone_of_forall_exists_eqOn_Iic {α β : Type*} [Preorder α] [Preorder β] {f : α → β}
    (h : ∀ t, ∃ g : α → β, Antitone g ∧ EqOn f g (Iic t)) : Antitone f :=
  monotone_of_forall_exists_eqOn_Iic (β := βᵒᵈ) h

/-- If `f` is antitone on `s ∩ (-∞, a]` and monotone on `s ∩ [a, ∞)` with `a ∈ s`, then `f`
attains its minimum on `s` at `a`. -/
theorem le_of_antitoneOn_monotoneOn {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β}
    {s : Set α} {a x : α} (ha : a ∈ s) (hanti : AntitoneOn f (s ∩ Iic a))
    (hmono : MonotoneOn f (s ∩ Ici a)) (hx : x ∈ s) :
    f a ≤ f x :=
  (le_total x a).elim (fun h ↦ hanti ⟨hx, h⟩ ⟨ha, le_rfl⟩ h)
    (fun h ↦ hmono ⟨ha, le_rfl⟩ ⟨hx, h⟩ h)

/-- If `f` is strictly antitone on `s ∩ (-∞, a]` and strictly monotone on `s ∩ [a, ∞)` with
`a ∈ s`, then `f a < f x` for every `x ∈ s` distinct from `a`. -/
theorem lt_of_strictAntiOn_strictMonoOn {α β : Type*} [LinearOrder α] [Preorder β] {f : α → β}
    {s : Set α} {a x : α} (ha : a ∈ s) (hanti : StrictAntiOn f (s ∩ Iic a))
    (hmono : StrictMonoOn f (s ∩ Ici a)) (hx : x ∈ s) (hne : x ≠ a) :
    f a < f x :=
  hne.lt_or_gt.elim (fun h ↦ hanti ⟨hx, h.le⟩ ⟨ha, le_rfl⟩ h)
    (fun h ↦ hmono ⟨ha, le_rfl⟩ ⟨hx, h.le⟩ h)

/-- A function on a linear order which is `c` on `(-∞, a]` and `d ≠ c` on `[b, ∞)`, such as a
profile which is `0` for `s ≤ a` and `1` for `s ≥ b`, has `a ≤ b`. -/
theorem le_of_forall_le_eq_of_forall_ge_eq {α β : Type*} [LinearOrder α] {f : α → β} {a b : α}
    {c d : β} (hc : ∀ x ≤ a, f x = c) (hd : ∀ x ≥ b, f x = d) (hcd : c ≠ d) : a ≤ b :=
  le_of_not_gt fun h ↦ hcd ((hc b h.le).symm.trans (hd b le_rfl))

end TauCeti
