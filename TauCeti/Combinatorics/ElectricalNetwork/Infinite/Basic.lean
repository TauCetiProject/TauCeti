/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.ENNReal.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance

import TauCeti.Algebra.BigOperators.Finprod

/-!
# Wired networks and the resistance to infinity

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
define the wired network `N.wired S` of a finite set `S`, in which all
vertices outside `S` are merged into one vertex `none`, the wired resistance from `a` to
`none`, and the resistance to infinity `N.resistanceToInfty a`, its supremum over all finite
`S`. On a locally finite connected infinite network, `R(a ↔ ∞)` is the increasing limit of the
wired resistances along an exhaustion, and the random walk is transient exactly when it is
finite; this file provides the objects for those results.

## Main definitions

* `TauCeti.ElectricalNetwork.wired`: the wired network on `Option S`.
* `TauCeti.ElectricalNetwork.wiredResistance`: the effective resistance from `a` to `none`
  in `N.wired S`, and `0` when `a ∉ S`.
* `TauCeti.ElectricalNetwork.resistanceToInfty`: the supremum in `ℝ≥0∞` of the wired resistances
  over all finite sets.

## Main results

* `TauCeti.ElectricalNetwork.weight_wired_some`: wiring outside a finite set `S` preserves the
  weight of every vertex `x ∈ S` whose conductance row has finite support.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- The wired network of a finite set `S`: the vertices of `S` keep their conductances, and all
vertices outside `S` are merged into one vertex `none`, joined to `x ∈ S` with conductance
`∑ᶠ y ∉ S, N.cond x y`. This is the intended wiring only when `N` is locally finite
(`IsLocallyFiniteNetwork`): if `x` has infinitely many neighbours outside `S`, the `finsum`
takes its junk value `0`, so the edge from `x` to `none` is silently dropped. -/
noncomputable def wired (S : Finset V) : ElectricalNetwork (Option S) where
  cond
    | some x, some y => N.cond x y
    | some x, none => ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y
    | none, some y => ∑ᶠ x ∈ (↑S : Set V)ᶜ, N.cond y x
    | none, none => 0
  symm := by
    rintro (_ | x) (_ | y)
    · rfl
    · rfl
    · rfl
    · exact N.symm x y
  nonneg := by
    rintro (_ | x) (_ | y)
    · exact le_rfl
    · exact finsum_nonneg fun z => finsum_nonneg fun _ => N.nonneg y z
    · exact finsum_nonneg fun z => finsum_nonneg fun _ => N.nonneg x z
    · exact N.nonneg x y

/-- Conductance between two vertices of `S` in the wired network. -/
@[simp]
theorem wired_cond_some_some (S : Finset V) (x y : S) :
    (N.wired S).cond (some x) (some y) = N.cond x y := (rfl)

/-- Conductance from a vertex of `S` to the merged vertex `none`. -/
@[simp]
theorem wired_cond_some_none (S : Finset V) (x : S) :
    (N.wired S).cond (some x) none = ∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x y := (rfl)

/-- Conductance from the merged vertex `none` to a vertex of `S`. -/
@[simp]
theorem wired_cond_none_some (S : Finset V) (y : S) :
    (N.wired S).cond none (some y) = ∑ᶠ x ∈ (↑S : Set V)ᶜ, N.cond y x := (rfl)

/-- The merged vertex `none` carries no loop. -/
@[simp]
theorem wired_cond_none_none (S : Finset V) : (N.wired S).cond none none = 0 := (rfl)

/-- In the wired network `N.wired S`, every vertex `x ∈ S` with finitely many nonzero
conductances in `N` (automatic on a finite vertex type) keeps its weight from `N`. -/
@[simp]
theorem weight_wired_some (S : Finset V) (x : S)
    (hfin : (Function.support (N.cond x.val)).Finite := by exact Set.toFinite _) :
    (N.wired S).weight (some x) = N.weight x.val := by
  rw [weight_eq_sum, Fintype.sum_option, wired_cond_some_none, weight_def,
    TauCeti.finsum_eq_sum_add_finsum_compl hfin S,
    finsum_subtype_eq_finsum_cond (f := N.cond x.val) (fun i => i ∉ S),
    add_comm (∑ᶠ y ∈ (↑S : Set V)ᶜ, N.cond x.val y)]
  simp only [wired_cond_some_some, Set.mem_compl_iff, Finset.mem_coe]

/-- The effective resistance from `a` to the merged vertex `none` in `N.wired S`, and `0`
when `a ∉ S`. -/
noncomputable def wiredResistance (S : Finset V) (a : V) : ℝ := by
  classical
  exact if ha : a ∈ S then (N.wired S).effResistance (some ⟨a, ha⟩) none else 0

/-- The resistance to infinity `R(a ↔ ∞) ∈ [0, ∞]`: the supremum of the wired resistances over
all finite sets of vertices. This is the intended quantity only for a locally finite network
(`IsLocallyFiniteNetwork`): otherwise `wired` drops the edge from `x` to `none` when infinitely
many vertices outside `S` have positive conductance to `x`, since the `finsum` then takes its
junk value `0`. On a finite or disconnected network it is also a junk value. -/
noncomputable def resistanceToInfty (a : V) : ℝ≥0∞ :=
  ⨆ S : Finset V, ENNReal.ofReal (N.wiredResistance S a)

/-- For `a ∈ S`, `wiredResistance` is the effective resistance in `N.wired S`. -/
theorem wiredResistance_of_mem [DecidableEq V] {S : Finset V} {a : V} (ha : a ∈ S) :
    N.wiredResistance S a = (N.wired S).effResistance (some ⟨a, ha⟩) none := by
  simp only [wiredResistance, ha, ↓reduceDIte]
  -- `wiredResistance` uses `Classical.decEq V`; `congr!` matches the caller's instance.
  congr!

/-- `wiredResistance` vanishes when `a ∉ S`. -/
@[simp]
theorem wiredResistance_of_notMem {S : Finset V} {a : V} (ha : a ∉ S) :
    N.wiredResistance S a = 0 := by
  simp [wiredResistance, ha]

/-- Wired resistance is nonnegative. -/
theorem wiredResistance_nonneg (S : Finset V) (a : V) : 0 ≤ N.wiredResistance S a := by
  classical
  by_cases ha : a ∈ S
  · exact N.wiredResistance_of_mem ha ▸ (N.wired S).effResistance_nonneg _ _
  · simp [ha]

/-- Unfolding lemma for `resistanceToInfty`. -/
theorem resistanceToInfty_def (a : V) :
    N.resistanceToInfty a = ⨆ S : Finset V, ENNReal.ofReal (N.wiredResistance S a) := (rfl)

/-- Each wired resistance is a lower bound for the resistance to infinity. -/
theorem ofReal_wiredResistance_le_resistanceToInfty (S : Finset V) (a : V) :
    ENNReal.ofReal (N.wiredResistance S a) ≤ N.resistanceToInfty a :=
  le_iSup (fun S : Finset V => ENNReal.ofReal (N.wiredResistance S a)) S

/-- `resistanceToInfty a ≤ r` iff every wired resistance is at most `r`. -/
theorem resistanceToInfty_le_iff {a : V} {r : ℝ≥0∞} :
    N.resistanceToInfty a ≤ r ↔ ∀ S : Finset V, ENNReal.ofReal (N.wiredResistance S a) ≤ r :=
  iSup_le_iff

end TauCeti.ElectricalNetwork
