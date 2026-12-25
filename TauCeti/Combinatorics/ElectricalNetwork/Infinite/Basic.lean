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
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Data.Sym.Sym2

import TauCeti.Algebra.BigOperators.Finprod

/-!
# Wired networks and the resistance to infinity

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
define the wired network `N.wired S` of a finite set `S`, in which all
vertices outside `S` are merged into one vertex `none`, the wired resistance from `a` to
`none`, and the resistance to infinity `N.resistanceToInfty a`, its supremum over all finite
`S`. On a locally finite connected infinite network, `R(a ↔ ∞)` is the increasing limit of the
wired resistances along an exhaustion, and the random walk is transient exactly when it is
finite; this file provides the objects for those results, together with `Finset.wiredLiftPair`
for lifting unordered pairs of vertices into `Option S` while preserving conductances of pairs
and finite sets of pairs with endpoints in `S`.

## Main definitions

* `TauCeti.ElectricalNetwork.wired`: the wired network on `Option S`.
* `Finset.wiredLiftPair`: lifts an unordered pair of vertices of `V` to the vertex type
  `Option S` of the wired network on `S`.
* `TauCeti.ElectricalNetwork.wiredResistance`: the effective resistance from `a` to `none`
  in `N.wired S`, and `0` when `a ∉ S`.
* `TauCeti.ElectricalNetwork.resistanceToInfty`: the supremum in `ℝ≥0∞` of the wired resistances
  over all finite sets.

## Main results

* `TauCeti.ElectricalNetwork.weight_wired_some`: wiring outside a finite set `S` preserves the
  weight of every vertex `x ∈ S` whose conductance row has finite support.
* `TauCeti.ElectricalNetwork.laplacian_wired_mulVec_some`: for a potential that is constant outside
  `S`, the current leaving a vertex `x ∈ S` in `N.wired S` is the current leaving `x` in `N`,
  provided the conductance row of `x` has finite support.
* `TauCeti.ElectricalNetwork.ofReal_wired_cond_some_none`: for a finitely supported row,
  the boundary conductance is the extended nonnegative sum of the outside conductances.
* `TauCeti.ElectricalNetwork.connected_wired`: wiring a proper finite set in a preconnected
  network preserves connectivity when the rows inside the set have finite support.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open scoped ENNReal Matrix

namespace Finset

variable {V : Type*}

/-- Lift an unordered pair of vertices of `V` to `Option S` (the vertex type of the wired
network on `S`), sending vertices of `S` to `some` and all others to the wired vertex `none`. -/
def wiredLiftPair [DecidableEq V] (S : Finset V) : Sym2 V → Sym2 (Option S) :=
  Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none

/-- Unfolding lemma for `Finset.wiredLiftPair`. -/
theorem wiredLiftPair_def [DecidableEq V] (S : Finset V) :
    S.wiredLiftPair = Sym2.map fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none :=
  (rfl)

/-- Value of `S.wiredLiftPair` on an unordered pair `s(x, y)`. -/
@[simp]
theorem wiredLiftPair_mk [DecidableEq V] (S : Finset V) (x y : V) :
    S.wiredLiftPair s(x, y) =
      s(if hx : x ∈ S then some ⟨x, hx⟩ else none, if hy : y ∈ S then some ⟨y, hy⟩ else none) := by
  rw [wiredLiftPair_def, Sym2.map_mk]

/-- `some x` belongs to `S.wiredLiftPair e` iff `(x : V) ∈ e`. -/
@[simp]
theorem some_mem_wiredLiftPair [DecidableEq V] (S : Finset V) (x : S) (e : Sym2 V) :
    some x ∈ S.wiredLiftPair e ↔ (x : V) ∈ e := by
  rw [wiredLiftPair_def, Sym2.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    split_ifs at h with hS
    cases h
    exact hy
  · exact fun hx => ⟨x, hx, by simp [x.property]⟩

/-- `none` belongs to `S.wiredLiftPair e` iff `e` has an endpoint outside `S`. -/
@[simp]
theorem none_mem_wiredLiftPair [DecidableEq V] (S : Finset V) (e : Sym2 V) :
    none ∈ S.wiredLiftPair e ↔ ∃ x ∈ e, x ∉ S := by
  rw [wiredLiftPair_def, Sym2.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    split_ifs at h with hS
    exact ⟨x, hx, hS⟩
  · exact fun ⟨x, hx, hS⟩ => ⟨x, hx, by simp [hS]⟩

/-- `S.wiredLiftPair` is injective on unordered pairs with both endpoints in `S`. -/
theorem wiredLiftPair_injOn [DecidableEq V] (S : Finset V) :
    Set.InjOn S.wiredLiftPair (S : Set V).sym2 :=
  Set.InjOn.sym2Map fun _ hx _ hy h => by
    simpa [Finset.mem_coe.1 hx, Finset.mem_coe.1 hy] using h

end Finset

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

section

open Function

variable {N} {S : Finset V}

/-- The conductance to the wired boundary is the total outside conductance,
expressed as an extended nonnegative sum. -/
theorem ofReal_wired_cond_some_none (x : S) (hx : (support (N.cond x)).Finite) :
    ENNReal.ofReal ((N.wired S).cond (some x) none) =
      ∑' y : ↥((↑S : Set V)ᶜ), ENNReal.ofReal (N.cond x y) := by
  have hf : HasFiniteSupport (fun y : ↥((↑S : Set V)ᶜ) => N.cond x y) :=
    hx.preimage Subtype.val_injective.injOn
  rw [wired_cond_some_none, ← finsum_set_coe_eq_finsum_mem,
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) hf,
    ENNReal.ofReal_tsum_of_nonneg (fun y : ↥((↑S : Set V)ᶜ) => N.nonneg x y)
      (summable_of_hasFiniteSupport hf)]

/-- Wiring a proper finite subset of a preconnected network gives a connected network
provided the conductance rows inside the set have finite support. -/
theorem connected_wired (hc : N.graph.Preconnected)
    (hf : ∀ x : S, (support (N.cond x)).Finite) (hs : ∃ y, y ∉ S) :
    (N.wired S).graph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨none, ?_⟩
  rintro (_ | x)
  · exact .rfl
  -- An edge leaving the reachable interior must leave S, hence leads to the boundary.
  let K := {v : V | ∃ hv : v ∈ S, (N.wired S).graph.Reachable (some x) (some ⟨v, hv⟩)}
  obtain ⟨b, hb⟩ := hs
  have hb' : b ∉ K := fun ⟨h, _⟩ => hb h
  obtain ⟨v, ⟨hv, hreach⟩, w, hw, hadj⟩ :=
    hc.exists_adj_of_mem_of_notMem (s := K) (a := x.val) ⟨x.property, .rfl⟩ hb'
  have hp := N.cond_pos_of_adj hadj
  have hout : w ∉ S := by
    intro h
    apply hw
    refine ⟨h, hreach.trans ((N.wired S).reachable_of_cond_pos ?_)⟩
    rwa [wired_cond_some_some]
  apply SimpleGraph.Reachable.symm
  refine hreach.trans ((N.wired S).reachable_of_cond_pos ?_)
  rw [← ENNReal.ofReal_pos, ofReal_wired_cond_some_none _ (hf _)]
  exact (ENNReal.ofReal_pos.mpr hp).trans_le
    (le_tsum (fun y : ↥((↑S : Set V)ᶜ) => ENNReal.ofReal (N.cond v y)) ⟨w, hout⟩)

end

/-- Conductance from the merged vertex `none` to a vertex of `S`. -/
@[simp]
theorem wired_cond_none_some (S : Finset V) (y : S) :
    (N.wired S).cond none (some y) = ∑ᶠ x ∈ (↑S : Set V)ᶜ, N.cond y x := (rfl)

/-- The merged vertex `none` carries no loop. -/
@[simp]
theorem wired_cond_none_none (S : Finset V) : (N.wired S).cond none none = 0 := (rfl)

/-- Lifting an unordered pair with both endpoints in `S` to `N.wired S` preserves its
conductance. -/
@[simp]
theorem wired_edgeCond_wiredLiftPair [DecidableEq V] {S : Finset V} {e : Sym2 V}
    (he : ∀ x ∈ e, x ∈ S) :
    (N.wired S).edgeCond (S.wiredLiftPair e) = N.edgeCond e := by
  induction e with | _ x y =>
  simp [he x (Sym2.mem_mk_left ..), he y (Sym2.mem_mk_right ..)]

/-- The total conductance of `cut.image S.wiredLiftPair` in `N.wired S` equals that of `cut`
in `N` when both endpoints of every pair in `cut` lie in `S`. -/
@[simp]
theorem sum_edgeCond_wiredLiftPair_image [DecidableEq V] {S : Finset V} {cut : Finset (Sym2 V)}
    (hEnd : (cut : Set (Sym2 V)) ⊆ (S : Set V).sym2) :
    ∑ e' ∈ cut.image S.wiredLiftPair, (N.wired S).edgeCond e' = ∑ e ∈ cut, N.edgeCond e := by
  rw [Finset.sum_image (S.wiredLiftPair_injOn.mono hEnd)]
  exact Finset.sum_congr rfl fun e he =>
    N.wired_edgeCond_wiredLiftPair (Set.mem_sym2_iff_subset.1 (hEnd he))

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

/-- Let the potential `f` on the vertices of `N` take the value `g none` at every vertex outside
`S`, and agree with the potential `g` on `S`. Then at a vertex `x ∈ S` whose conductance row in `N`
has finite support, the Laplacian of `N.wired S` sends `g` to the current that `f` drives out of `x`
in `N`. -/
theorem laplacian_wired_mulVec_some [DecidableEq V] {S : Finset V} {f : V → ℝ} {g : Option S → ℝ}
    (hg : ∀ y : S, g (some y) = f y) (hf : ∀ y ∉ S, f y = g none) (x : S)
    (hx : (Function.support (N.cond x)).Finite) :
    ((N.wired S).laplacian *ᵥ g) (some x) = ∑ᶠ y, N.cond x y * (f x - f y) := by
  have hfin : (Function.support fun y => N.cond x y * (f x - f y)).Finite :=
    hx.subset fun y hy => left_ne_zero_of_mul hy
  rw [laplacian_mulVec_apply, Fintype.sum_option, TauCeti.finsum_eq_sum_add_finsum_compl hfin S,
    finsum_subtype_eq_finsum_cond (f := fun y => N.cond x y * (f x - f y)) (fun y => y ∉ S),
    add_comm]
  congr 1
  · simp only [wired_cond_some_some, hg]
  · rw [wired_cond_some_none, finsum_mem_mul, hg]
    exact finsum_mem_congr rfl fun y hy => by rw [hf y hy]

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
