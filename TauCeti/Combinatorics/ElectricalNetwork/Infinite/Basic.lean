/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance

/-!
# Wired networks and the resistance to infinity

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
define local finiteness, the wired network `N.wired S` of a finite set `S`, in which all
vertices outside `S` are merged into one vertex `none`, the wired resistance from `a` to
`none`, and the resistance to infinity `N.resistanceToInfty a`, its supremum over all finite
`S`. On a locally finite connected infinite network, `R(a ↔ ∞)` is the increasing limit of the
wired resistances along an exhaustion, and the random walk is transient exactly when it is
finite; this file provides the objects for those results.

## Main definitions

* `TauCeti.ElectricalNetwork.IsLocallyFiniteNetwork`: every vertex has finitely many vertices at
  positive conductance.
* `TauCeti.ElectricalNetwork.wired`: the wired network on `Option S`.
* `TauCeti.ElectricalNetwork.wiredResistance`: the effective resistance from `a` to `none`
  in `N.wired S`, and `0` when `a ∉ S`.
* `TauCeti.ElectricalNetwork.resistanceToInfty`: the supremum in `ℝ≥0∞` of the wired resistances
  over all finite sets.

## Main results

* `TauCeti.ElectricalNetwork.tsum_ofReal_cond_eq_ofReal_weight`: at a vertex with finitely many
  nonzero conductances, the `ℝ≥0∞`-sum of the conductances is `ENNReal.ofReal (N.weight x)`. The
  weight `N.weight x = ∑ᶠ y, N.cond x y` is the total conductance only at such vertices: it is `0`
  at a vertex with infinitely many positive conductances, even when they are summable.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-- A network is locally finite when every vertex has finitely many vertices at positive
conductance. -/
def IsLocallyFiniteNetwork : Prop :=
  ∀ x, (Function.support (N.cond x)).Finite

/-- Unfolding lemma for `IsLocallyFiniteNetwork`. -/
theorem isLocallyFiniteNetwork_def :
    N.IsLocallyFiniteNetwork ↔ ∀ x, (Function.support (N.cond x)).Finite := Iff.rfl

/-- Every network on a finite vertex type is locally finite. -/
theorem isLocallyFiniteNetwork_of_finite [Finite V] : N.IsLocallyFiniteNetwork :=
  fun _ => Set.toFinite _

/-- In a locally finite network, every vertex has finitely many graph neighbors. -/
theorem IsLocallyFiniteNetwork.finite_adj {N : ElectricalNetwork V} (hlf : N.IsLocallyFiniteNetwork)
    (x : V) :
    {y | N.graph.Adj x y}.Finite :=
  (hlf x).subset fun _ hy => (N.cond_pos_of_adj hy).ne'

/-! ### Vertex weights at vertices of finite degree -/

/-- `N.weight x` is the sum of `N.cond x y` over any finset containing the support of
`N.cond x`. -/
theorem weight_eq_sum {N : ElectricalNetwork V} {x : V} {S : Finset V}
    (hS : Function.support (N.cond x) ⊆ (S : Set V)) :
    N.weight x = ∑ y ∈ S, N.cond x y :=
  (N.weight_eq_finsum x).trans (finsum_eq_sum_of_support_subset _ hS)

/-- If `N.cond x` has finite support, the `ℝ≥0∞`-sum of the conductances at `x` is
`ENNReal.ofReal (N.weight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_weight {N : ElectricalNetwork V} {x : V}
    (hfin : (Function.support (N.cond x)).Finite) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.weight x) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (N.nonneg x) (summable_of_hasFiniteSupport hfin),
    tsum_eq_finsum hfin, weight_eq_finsum]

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
