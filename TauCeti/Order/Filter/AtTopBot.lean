/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Order.WithBot

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.Finite
import TauCeti.Order.SuccPred.IntermediateValue

/-!
# Diagonal indices, extractions, and cutoffs along `atTop`

This file collects general utilities for `Filter.atTop` (and duals along `Filter.atBot`):

- **Monotone right-composition:** if `f` is monotone on `[a, ∞)`, `g` eventually takes values in
  `[a, ∞)` along `l`, and `f ∘ g` tends to `+∞` along `l`, then `g` tends to `+∞` along `l`
  (`MonotoneOn.tendsto_atTop_of_tendsto_comp`, with dual
  `MonotoneOn.tendsto_atBot_of_tendsto_comp`).
- **Slowly growing diagonal indices:** if `φ : α → ℕ` tends to infinity along `l` and for every `k`
  a property `P k x` holds eventually along `l`, then an index `κ x` tending to infinity along `l`
  can be chosen so slowly that `P (κ x) x` holds eventually along `l`
  (`Filter.Tendsto.exists_tendsto_atTop_of_forall_eventually`, specialized to `atTop : Filter ℕ` in
  `TauCeti.exists_tendsto_atTop_of_forall_eventually`). This complements Mathlib's
  `Filter.extraction_forall_of_eventually`, which meets the requirements along a subsequence
  instead.
- **Diagonal and finite extractions:** `TauCeti.extraction_forall` gives a single extraction
  eventually contained in an extraction with each property `P j`, transferring properties via
  `TauCeti.exists_tendsto_eventuallyEq_comp_of_eq_apply_of_le` and
  `TauCeti.eventually_of_eq_apply_of_le`. For countably many properties of filters on `ℕ` stable
  under refinement, one extraction has all of them (`TauCeti.extraction_forall_of_antitone`); in
  particular, one subsequence makes countably many sequences converge at once
  (`TauCeti.extraction_forall_exists_tendsto`). For finitely many properties preserved by further
  extraction, `TauCeti.extraction_forall_mem_finset` and `TauCeti.extraction_forall_of_finite`
  extract one property at a time.
- **Floor cutoffs and step-bounded reindexings:** in any floor semiring, `Nat.floor` pushes
  `atTop` forward to `atTop` (`TauCeti.map_natFloor_atTop`), so a sequence converges along `atTop`
  exactly when it does along floor cutoffs `x ↦ u ⌊x⌋₊` (`TauCeti.tendsto_comp_natFloor_iff`).
  More generally, any sequence `g : ℕ → α` into a partially ordered successor order that tends to
  infinity and eventually increases by at most one successor at each step satisfies
  `map g atTop = atTop` (`Filter.Tendsto.map_atTop_eq_of_le_succ`), so `u ∘ g` converges exactly
  when `u` does (`Filter.Tendsto.tendsto_comp_iff_of_le_succ`).
- **Block location along unbounded sequences:** for `B : ℕ → α` tending to infinity, the index of
  a block `B k ≤ x < B (k + 1)` containing `x` tends to infinity with `x`
  (`Filter.Tendsto.exists_tendsto_atTop_le_lt_succ`). Likewise, every sufficiently large `m` lies
  in a block `(n j, n (j + 1)]` with `j ≥ J` (`Filter.Tendsto.eventually_exists_ge_mem_Ioc_succ`),
  turning a bound `S k < f (n j)` on large blocks into `S m < f m` for all large `m` when `f` is
  monotone (`Filter.Tendsto.eventually_lt_of_eventually_forall_mem_Ioc_lt`).
- **Eventual vanishing, Archimedean intervals, and `WithTop` truncation:** in a torsion-free
  monoid, `a * b ^ k = 1` holds for all large `k : ℕ` exactly when `a = 1 ∧ b = 1`
  (`TauCeti.eventually_mul_pow_eq_one_iff`, with additive version
  `TauCeti.eventually_add_nsmul_eq_zero_iff` and semiring version
  `TauCeti.eventually_add_mul_eq_zero_iff`). In an archimedean partially ordered ring, every
  element eventually lies in `[-n, n]` (`TauCeti.eventually_mem_Icc_neg_natCast`). Truncating a
  finite `WithTop` element at a function tending to `+∞` eventually leaves it unchanged
  (`Filter.Tendsto.eventually_inf_coe_eq`, with dual `Filter.Tendsto.eventually_sup_coe_eq` on
  `WithBot`).
-/

public section

open Filter

/-! ### Monotone right-composition -/

/-- If `f` is monotone on `[a, ∞)`, `g` eventually takes values in `[a, ∞)` along `l`, and
`f ∘ g` tends to `+∞` along `l`, then `g` tends to `+∞` along `l`. -/
@[to_dual
/-- If `f` is monotone on `(-∞, a]`, `g` eventually takes values in `(-∞, a]` along `l`, and
`f ∘ g` tends to `-∞` along `l`, then `g` tends to `-∞` along `l`. -/]
theorem MonotoneOn.tendsto_atTop_of_tendsto_comp {α β γ : Type*}
    [LinearOrder α] [Preorder β] [NoTopOrder β] {f : α → β} {a : α}
    (hmono : MonotoneOn f (Set.Ici a)) {g : γ → α} {l : Filter γ}
    (hga : ∀ᶠ x in l, a ≤ g x) (hfg : Tendsto (f ∘ g) l atTop) : Tendsto g l atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  obtain ⟨c, hc⟩ := exists_not_le (f (max M a))
  filter_upwards [hga, hfg.eventually_ge_atTop c] with x hax hcx
  by_contra! hlt
  exact hc (hcx.trans (hmono hax (le_max_right M a) (hlt.le.trans (le_max_left M a))))

/-! ### Diagonal indices -/

/-- If `φ : α → ℕ` tends to infinity along `l` and for every `k` the property `P k x` holds
eventually along `l`, then there is an index `κ x` tending to infinity along `l` with `P (κ x) x`
eventually along `l`. -/
theorem Filter.Tendsto.exists_tendsto_atTop_of_forall_eventually {α : Type*} {l : Filter α}
    {φ : α → ℕ} (hφ : Tendsto φ l atTop) {P : ℕ → α → Prop} (h : ∀ k, ∀ᶠ x in l, P k x) :
    ∃ κ : α → ℕ, Tendsto κ l atTop ∧ ∀ᶠ x in l, P (κ x) x := by
  classical
  -- `κ x` is the largest `k ≤ φ x` such that `P j x` holds for every `j ≤ k`.
  refine ⟨fun x ↦ Nat.findGreatest (fun k ↦ ∀ j ≤ k, P j x) (φ x), tendsto_atTop.2 fun k ↦ ?_, ?_⟩
  · filter_upwards [hφ.eventually_ge_atTop k, (eventually_all_finset (Finset.range (k + 1))).2
      fun j _ ↦ h j] with x hkx hx
    exact Nat.le_findGreatest hkx fun j hj ↦ hx j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · filter_upwards [h 0] with x hx
    exact Nat.findGreatest_spec (P := fun k ↦ ∀ j ≤ k, P j x) (Nat.zero_le (φ x))
      (fun j hj ↦ Nat.le_zero.1 hj ▸ hx) _ le_rfl

namespace TauCeti

/-- If for every `k` the property `P k n` holds for all large `n`, then there is an index `κ n`
tending to infinity with `P (κ n) n` for all large `n`. -/
theorem exists_tendsto_atTop_of_forall_eventually {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ n in atTop, P (κ n) n :=
  tendsto_id.exists_tendsto_atTop_of_forall_eventually h

/-! ### Diagonal and finite extractions -/

/-- **Diagonal extraction for countably many properties.** Let `P j` be properties of extractions
`ψ : ℕ → ℕ`, for `j ∈ ℕ`. If every extraction has, for each `j`, a further extraction with property
`P j`, then there is one extraction `D` which for every `j` is, from the index `j` on, a
subsequence of an extraction `ψ` with property `P j`: each `D n` with `j ≤ n` is a term `ψ k` with
`n ≤ k`. So `D` is eventually a reindexing of `ψ` along a map tending to infinity
(`TauCeti.exists_tendsto_eventuallyEq_comp_of_eq_apply_of_le`), and properties of the form
`∀ᶠ n in atTop, Q (ψ n)` pass from `ψ` to `D` (`TauCeti.eventually_of_eq_apply_of_le`). -/
theorem extraction_forall {P : ℕ → (ℕ → ℕ) → Prop}
    (h : ∀ j (ψ : ℕ → ℕ), StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P j (ψ ∘ ψ')) :
    ∃ D : ℕ → ℕ, StrictMono D ∧
      ∀ j, ∃ ψ : ℕ → ℕ, P j ψ ∧ ∀ n, j ≤ n → ∃ k, n ≤ k ∧ D n = ψ k := by
  choose ψ' hψ' hP using h
  -- `θ j` is the extraction with the properties `P 0, …, P j`, each refining the previous one.
  let θ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun j ↦ Nat.rec
    ⟨ψ' 0 id strictMono_id, hψ' 0 id strictMono_id⟩
    (fun j θj ↦ ⟨θj.val ∘ ψ' (j + 1) θj.val θj.property, θj.property.comp (hψ'
        (j + 1) θj.val θj.property)⟩) j
  have hθ0 : (θ 0).val = ψ' 0 id strictMono_id := rfl
  have hθsucc j : (θ (j + 1)).val = (θ j).val ∘ ψ' (j + 1) (θ j).val (θ j).property := rfl
  have hθ j : P j (θ j).val := by
    cases j with
    | zero => exact hθ0 ▸ hP 0 id strictMono_id
    | succ j => exact (hθsucc j) ▸ hP (j + 1) (θ j).val (θ j).property
  -- Every later `θ n` is a subsequence of `θ j`.
  have hsub j n (hjn : j ≤ n) a : ∃ b, a ≤ b ∧ (θ n).val a = (θ j).val b := by
    induction n, hjn using Nat.le_induction generalizing a with
    | base => exact ⟨a, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨b, hab, hb⟩ := ih (ψ' (n + 1) (θ n).val (θ n).property a)
      exact ⟨b, ((hψ' _ _ _).id_le a).trans hab, by rw [hθsucc]; exact hb⟩
  -- The diagonal extraction `n ↦ θ n n`.
  refine ⟨fun n ↦ (θ n).val n, strictMono_nat_of_lt_succ fun n ↦ ?_,
    fun j ↦ ⟨(θ j).val, hθ j, fun n hjn ↦ hsub j n hjn n⟩⟩
  rw [hθsucc]
  exact (θ n).property.monotone ((hψ' _ _ _).id_le _) |>.trans_lt' ((θ n).property n.lt_succ_self)

/-- A family `D` whose terms from some index `m` on are terms `ψ k` with `n ≤ k` is eventually the
reindexing `ψ ∘ f` of `ψ` along a map `f` tending to infinity. This is how the properties of the
extractions given by `TauCeti.extraction_forall` pass to the diagonal. -/
theorem exists_tendsto_eventuallyEq_comp_of_eq_apply_of_le {ι α : Type*} [Preorder ι]
    {ψ D : ι → α} {m : ι} (hD : ∀ n, m ≤ n → ∃ k, n ≤ k ∧ D n = ψ k) :
    ∃ f : ι → ι, Tendsto f atTop atTop ∧ D =ᶠ[atTop] ψ ∘ f := by
  have : Nonempty ι := ⟨m⟩
  choose! f hf using hD
  have hev : ∀ᶠ n in atTop, n ≤ f n ∧ D n = ψ (f n) := (eventually_ge_atTop m).mono hf
  exact ⟨f, tendsto_atTop_mono' atTop (hev.mono fun _ h ↦ h.1) tendsto_id, hev.mono fun _ h ↦ h.2⟩

/-- **Diagonal extraction for properties stable under refinement.** Let `P j` be countably many
properties of filters on `ℕ` that pass from a filter to every finer one. If every extraction has,
for each `j`, a further extraction `ψ` with `P j (map ψ atTop)`, then one extraction `D` has
`P j (map D atTop)` for every `j`. -/
theorem extraction_forall_of_antitone {ι : Type*} [Countable ι] {P : ι → Filter ℕ → Prop}
    (hP : ∀ j ⦃l l' : Filter ℕ⦄, l' ≤ l → P j l → P j l')
    (h : ∀ j (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P j (map (ψ ∘ ψ') atTop)) :
    ∃ D : ℕ → ℕ, StrictMono D ∧ ∀ j, P j (map D atTop) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨id, strictMono_id, isEmptyElim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨D, hD, hDP⟩ := extraction_forall (P := fun k ψ ↦ P (e k) (map ψ atTop)) fun k ↦ h (e k)
  refine ⟨D, hD, fun j ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he j
  obtain ⟨ψ, hψ, hDψ⟩ := hDP k
  -- `D` is eventually a reindexing `ψ ∘ f` of `ψ`, so `map D atTop` refines `map ψ atTop`.
  obtain ⟨f, hf, hDf⟩ := exists_tendsto_eventuallyEq_comp_of_eq_apply_of_le hDψ
  refine hP (e k) ?_ hψ
  rw [map_congr hDf, ← map_map]
  exact map_mono hf

/-- A property eventually true along a family `ψ` is eventually true along a family `D` whose terms
from some index `m` on are terms `ψ k` with `n ≤ k`. -/
theorem eventually_of_eq_apply_of_le {ι α : Type*} [Preorder ι] {p : α → Prop} {ψ D : ι → α}
    {m : ι} (hD : ∀ n, m ≤ n → ∃ k, n ≤ k ∧ D n = ψ k) (h : ∀ᶠ k in atTop, p (ψ k)) :
    ∀ᶠ n in atTop, p (D n) := by
  obtain ⟨f, hf, hDf⟩ := exists_tendsto_eventuallyEq_comp_of_eq_apply_of_le hD
  filter_upwards [hDf, hf.eventually h] with n hn hp
  rwa [hn]

/-- **Diagonal extraction.** Let `x j : ℕ → X` be countably many sequences and `l y` a family of
target filters on `X`. If every subsequence of every `x j` has a further subsequence converging to
some `l y`, then one subsequence makes every `x j` converge to some `l y`. -/
theorem extraction_forall_exists_tendsto {ι X Y : Type*} [Countable ι] {l : Y → Filter X}
    {x : ι → ℕ → X}
    (h : ∀ j (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ y, ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ Tendsto (fun n ↦ x j (ψ (ψ' n))) atTop (l y)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, ∃ y, Tendsto (fun n ↦ x j (ψ n)) atTop (l y) := by
  refine extraction_forall_of_antitone (P := fun j L ↦ ∃ y, Tendsto (x j) L (l y))
    (fun _ _ _ hle ⟨y, hy⟩ ↦ ⟨y, hy.mono_left hle⟩) fun j ψ hψ ↦ ?_
  obtain ⟨y, ψ', hψ', hy⟩ := h j ψ hψ
  exact ⟨ψ', hψ', y, tendsto_map'_iff.2 hy⟩

/-- **Common extraction for finitely many properties.** Let `P i` be properties of extractions
`ψ : ℕ → ℕ`, for `i` in a finite set `s`, each preserved by passing to a further extraction. If
every extraction has, for each `i ∈ s`, a further extraction with property `P i`, then a single
extraction has every property `P i`, `i ∈ s`. -/
theorem extraction_forall_mem_finset {ι : Type*} {s : Finset ι} {P : ι → (ℕ → ℕ) → Prop}
    (h : ∀ i ∈ s, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ'))
    (hP : ∀ i ∈ s, ∀ ψ ψ' : ℕ → ℕ, StrictMono ψ' → P i ψ → P i (ψ ∘ ψ')) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i ∈ s, P i ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ψ, hψ, hs⟩ := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    obtain ⟨ψ', hψ', ha⟩ := h a (Finset.mem_insert_self a s) ψ hψ
    exact ⟨ψ ∘ ψ', hψ.comp hψ', (Finset.forall_mem_insert _ _ _).2
      ⟨ha, fun i hi ↦ hP i (Finset.mem_insert_of_mem hi) ψ ψ' hψ' (hs i hi)⟩⟩

/-- **Common extraction for properties indexed by a finite type.** Let `P i` be properties of
extractions `ψ : ℕ → ℕ`, for `i` in a finite type `ι`, each preserved by passing to a further
extraction. If every extraction has, for each `i`, a further extraction with property `P i`, then
a single extraction has every property `P i`. -/
theorem extraction_forall_of_finite {ι : Type*} [Finite ι] {P : ι → (ℕ → ℕ) → Prop}
    (h : ∀ i (ψ : ℕ → ℕ), StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ'))
    (hP : ∀ i (ψ ψ' : ℕ → ℕ), StrictMono ψ' → P i ψ → P i (ψ ∘ ψ')) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, P i ψ :=
  have := Fintype.ofFinite ι
  (extraction_forall_mem_finset (s := Finset.univ) (fun i _ ↦ h i) fun i _ ↦ hP i).imp
    fun _ h ↦ ⟨h.1, fun i ↦ h.2 i (Finset.mem_univ i)⟩

/-! ### Floor cutoffs and step-bounded reindexings -/

/-- In a floor semiring, `Nat.floor` pushes `atTop` forward to `atTop`. -/
@[simp]
theorem map_natFloor_atTop {R : Type*} [Semiring R] [PartialOrder R] [FloorSemiring R] :
    map (Nat.floor : R → ℕ) atTop = atTop := by
  refine le_antisymm
    (tendsto_atTop.2 fun n ↦ (eventually_ge_atTop (n : R)).mono fun _ ↦ Nat.le_floor) ?_
  have hcast : Tendsto (Nat.cast : ℕ → R) atTop atTop :=
    tendsto_atTop.2 fun x ↦ (eventually_ge_atTop ⌈x⌉₊).mono fun _ ↦ Nat.ceil_le.1
  have hcomp : (Nat.floor : R → ℕ) ∘ (Nat.cast : ℕ → R) = id := funext fun n ↦
    eq_of_forall_le_iff fun a ↦ by
      rw [Function.comp_apply, id_eq, Nat.le_floor_iff (FloorSemiring.natCast_nonneg n),
        FloorSemiring.natCast_le_iff]
  calc atTop = map ((Nat.floor : R → ℕ) ∘ Nat.cast) atTop := by rw [hcomp, map_id]
    _ = map Nat.floor (map Nat.cast atTop) := map_map.symm
    _ ≤ map Nat.floor atTop := map_mono hcast

/-- A sequence `u` converges along `atTop` if and only if its values `u ⌊x⌋₊` at the natural
floors of `x` converge as `x → ∞` in a floor semiring such as `ℝ`. -/
theorem tendsto_comp_natFloor_iff {R X : Type*} [Semiring R] [PartialOrder R]
    [FloorSemiring R] {u : ℕ → X} {l : Filter X} :
    Tendsto (fun x : R ↦ u ⌊x⌋₊) atTop l ↔ Tendsto u atTop l := by
  rw [← Function.comp_def u Nat.floor, ← tendsto_map'_iff, map_natFloor_atTop]

end TauCeti

/-- A sequence `g : ℕ → α` into a partially ordered successor order that tends to infinity and
eventually increases by at most one successor at each step takes every large value, so it pushes
`atTop` forward to `atTop`. -/
theorem Filter.Tendsto.map_atTop_eq_of_le_succ {α : Type*} [PartialOrder α] [SuccOrder α]
    {g : ℕ → α} (hg : Tendsto g atTop atTop) (hle : ∀ᶠ n in atTop, g (n + 1) ≤ Order.succ (g n)) :
    map g atTop = atTop := by
  have : Nonempty α := ⟨g 0⟩
  have : (atTop : Filter α).NeBot := hg.neBot
  have : IsDirectedOrder α := ⟨fun a b ↦
    ((eventually_ge_atTop a).and (eventually_ge_atTop b)).exists⟩
  refine le_antisymm hg (le_map fun s hs ↦ ?_)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((eventually_mem_set.2 hs).and hle)
  refine mem_atTop_sets.2 ⟨g K, fun m hm ↦ ?_⟩
  obtain ⟨A, hA⟩ := (hg.eventually_ge_atTop m).exists_forall_of_atTop
  obtain ⟨n, hn, hgn⟩ := Nat.exists_mem_Icc_eq_of_le_succ (le_max_left K A)
    (fun i hKi _ ↦ (hK i hKi).2) hm (hA (max K A) (le_max_right K A))
  exact ⟨n, (hK n hn.1).1, hgn⟩

/-- If `g : ℕ → α` tends to infinity in a partially ordered successor order and eventually increases
by at most one successor at each step, then `u ∘ g` converges along `atTop` exactly when `u` does.
-/
theorem Filter.Tendsto.tendsto_comp_iff_of_le_succ {α X : Type*} [PartialOrder α] [SuccOrder α]
    {g : ℕ → α} (hg : Tendsto g atTop atTop) (hle : ∀ᶠ n in atTop, g (n + 1) ≤ Order.succ (g n))
    {u : α → X} {l : Filter X} : Tendsto (u ∘ g) atTop l ↔ Tendsto u atTop l := by
  rw [← tendsto_map'_iff, hg.map_atTop_eq_of_le_succ hle]

/-! ### Block location along unbounded sequences -/

/-- If `B : ℕ → α` tends to infinity, then every `x ≥ B 0` lies in a block `B k ≤ x < B (k + 1)`,
and the index `κ x` of such a block tends to infinity with `x`. -/
theorem Filter.Tendsto.exists_tendsto_atTop_le_lt_succ {α : Type*} [LinearOrder α] [NoMaxOrder α]
    {B : ℕ → α} (hB : Tendsto B atTop atTop) :
    ∃ κ : α → ℕ, Tendsto κ atTop atTop ∧ ∀ x, B 0 ≤ x → B (κ x) ≤ x ∧ x < B (κ x + 1) := by
  have h (x : α) : ∃ k, B 0 ≤ x → B k ≤ x ∧ x < B (k + 1) := by
    by_cases hx : B 0 ≤ x
    · obtain ⟨k, -, hk⟩ := hB.exists_le_lt_succ hx
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose κ hκ using h
  refine ⟨κ, tendsto_atTop.2 fun a ↦ ?_, hκ⟩
  filter_upwards [(eventually_all_finset (Finset.range (a + 1))).2 fun j _ ↦
    eventually_ge_atTop (B j)] with x hx
  by_contra! hlt
  have h0 : B 0 ≤ x := hx 0 (Finset.mem_range.2 (Nat.succ_pos a))
  exact (hκ x h0).2.not_ge (hx (κ x + 1) (Finset.mem_range.2 (Nat.succ_lt_succ hlt)))

/-- If `n : ℕ → β` tends to infinity, then every sufficiently large `m : β` lies in a block
`(n j, n (j + 1)]` with `j ≥ J`. -/
theorem Filter.Tendsto.eventually_exists_ge_mem_Ioc_succ {β : Type*} [LinearOrder β] [NoMaxOrder β]
    {n : ℕ → β} (hn : Tendsto n atTop atTop) (J : ℕ) :
    ∀ᶠ m in atTop, ∃ j ≥ J, m ∈ Set.Ioc (n j) (n (j + 1)) := by
  classical
  filter_upwards [eventually_all.2 fun i : Fin (J + 1) ↦ eventually_gt_atTop (n i)] with m hm
  -- The first index `i` with `m ≤ n i` exceeds `J`, so it is `j + 1` for some `j ≥ J`.
  have hex : ∃ i, m ≤ n i := (hn.eventually_ge_atTop m).exists
  have hJi : J < Nat.find hex := not_le.1 fun hi ↦
    (Nat.find_spec hex).not_gt (hm ⟨_, Nat.lt_succ_of_le hi⟩)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2 (J.zero_le.trans_lt hJi)
  exact ⟨j, by omega, not_le.1 (Nat.find_min hex (by omega)), hj ▸ Nat.find_spec hex⟩

/-- Let `n : ℕ → β` tend to infinity and `f` be monotone. If, for all large `j`, every `S k` with
`n j < k ≤ n (j + 1)` is below `f (n j)`, then `S m < f m` for all large `m`: such an `m` lies in a
block `n j < m ≤ n (j + 1)` with `j` large, and `f (n j) ≤ f m`. This turns a bound along blocks
into a bound at every large index, as in Kolmogorov's proof of the law of the iterated
logarithm. -/
theorem Filter.Tendsto.eventually_lt_of_eventually_forall_mem_Ioc_lt {α β : Type*} [Preorder α]
    [LinearOrder β] [NoMaxOrder β] {n : ℕ → β} (hn : Tendsto n atTop atTop) {f S : β → α}
    (hf : Monotone f) (h : ∀ᶠ j in atTop, ∀ k ∈ Set.Ioc (n j) (n (j + 1)), S k < f (n j)) :
    ∀ᶠ m in atTop, S m < f m := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  filter_upwards [hn.eventually_exists_ge_mem_Ioc_succ J] with m ⟨j, hjJ, hm⟩
  exact (hJ j hjJ m hm).trans_le (hf hm.1.le)

/-! ### Eventual vanishing and `WithTop` truncation -/

namespace TauCeti

/-- In a torsion-free monoid, `a * b ^ k = 1` holds for all large natural numbers `k` exactly when
`a = 1` and `b = 1`, and otherwise it is not `1` for all large `k`. -/
@[to_additive
/-- In a torsion-free additive monoid, `a + k • b` vanishes for all large natural numbers `k`
exactly when `a = 0` and `b = 0`, and otherwise it is nonzero for all large `k`. -/]
theorem eventually_mul_pow_eq_one_iff {M : Type*} [Monoid M] [IsMulTorsionFree M] (a b : M) :
    ∀ᶠ k : ℕ in atTop, (a * b ^ k = 1 ↔ a = 1 ∧ b = 1) := by
  by_cases h : ∃ k₀ : ℕ, a * b ^ k₀ = 1
  · obtain ⟨k₀, hk₀⟩ := h
    filter_upwards [eventually_gt_atTop k₀] with k hk
    refine ⟨fun hk' ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
    -- Two solutions `k₀ < k` force `b ^ (k - k₀) = 1`, hence `b = 1`.
    have hb : b = 1 := by
      have hpow : b ^ (k - k₀) = 1 := by
        calc b ^ (k - k₀)
            = 1 * b ^ (k - k₀) := (one_mul _).symm
          _ = (a * b ^ k₀) * b ^ (k - k₀) := by rw [hk₀]
          _ = a * b ^ (k₀ + (k - k₀)) := by rw [mul_assoc, pow_add]
          _ = a * b ^ k := by rw [Nat.add_sub_of_le hk.le]
          _ = 1 := hk'
      exact eq_of_pow_eq_pow_of_commute (Nat.sub_ne_zero_of_lt hk) (Commute.one_right b)
        (by simpa using hpow)
    exact ⟨by simpa [hb] using hk', hb⟩
  · push Not at h
    exact .of_forall fun k ↦ iff_of_false (h k) fun ⟨ha, hb⟩ ↦ h 0 (by simp [ha, hb])

/-- In an additively torsion-free semiring, `a + k * b` vanishes for all large natural numbers `k`
exactly when `a = 0` and `b = 0`, and otherwise it is nonzero for all large `k`. -/
theorem eventually_add_mul_eq_zero_iff {R : Type*} [NonAssocSemiring R] [IsAddTorsionFree R]
    (a b : R) : ∀ᶠ k : ℕ in atTop, (a + k * b = 0 ↔ a = 0 ∧ b = 0) := by
  simpa only [← nsmul_eq_mul] using eventually_add_nsmul_eq_zero_iff a b

/-- Every element `r` of an archimedean partially ordered ring eventually lies in the symmetric
interval `[-n, n]`. -/
theorem eventually_mem_Icc_neg_natCast {α : Type*} [Ring α] [PartialOrder α] [IsOrderedRing α]
    [Archimedean α] (r : α) :
    ∀ᶠ n : ℕ in atTop, r ∈ Set.Icc (-(n : α)) n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-r),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn₁ hn₂
  exact ⟨neg_le.mp hn₁, hn₂⟩

end TauCeti

/-- If `f` tends to `+∞` along `l`, then truncating a finite element of `WithTop ι` at `f x`
eventually leaves it unchanged. -/
@[to_dual
/-- If `f` tends to `-∞` along `l`, then taking the supremum of a non-bottom element of
`WithBot ι` with `f x` eventually leaves it unchanged. -/]
theorem Filter.Tendsto.eventually_inf_coe_eq {α ι : Type*} [SemilatticeInf ι] {f : α → ι}
    {l : Filter α} (hf : Tendsto f l atTop) {τ : WithTop ι} (hfin : τ ≠ ⊤) :
    ∀ᶠ x in l, (f x : WithTop ι) ⊓ τ = τ := by
  cases τ with
  | top => exact absurd rfl hfin
  | coe s =>
    filter_upwards [hf.eventually_ge_atTop s] with x hx
    exact inf_eq_right.mpr (WithTop.coe_le_coe.mpr hx)
