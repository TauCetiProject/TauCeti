/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.Group.Action.Pointwise.Finset
import TauCeti.MeasureTheory.Group.Foelner.Count

/-!
# Products of Følner families of finite sets

Let finitely many groups `G j` act on types `X j` with measurable singletons. If the finite sets
`F j i ⊆ X j` form a Følner family along a filter `l` for counting measure for each `j`, the
products `∏ j, F j i` form a Følner family for the action of `∏ j, G j` on `∏ j, X j` along `l`.

For a finite set `F` in a group action, `|gF ∆ F| = 2 (|F| - |gF ∩ F|)`. The relative boundaries
of `F` at `g` tend to zero exactly when the overlap ratios `|gF ∩ F| / |F|` tend to one. Overlap
ratios are multiplicative in products.

## Main results

* `IsFoelner.piFinset`, `IsAddFoelner.piFinset`: finite products of Følner families of finite sets.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped Pointwise symmDiff

variable {ι κ : Type*} {l : Filter ι}

/-- **Products of Følner families.** Suppose each group `G j` acts on a type `X j` with measurable
singletons. If the finite sets `F j i ⊆ X j` form a Følner family along `l` for counting measure
for each `j`, the products `∏ j, F j i` form such a family for the product action. -/
@[to_additive /-- **Products of additive Følner families.** Suppose each additive group `G j` acts
on a type `X j` with measurable singletons. If the finite sets `F j i ⊆ X j` form an additive
Følner family along `l` for counting measure for each `j`, the products `∏ j, F j i` form such a
family for the product action. -/]
theorem IsFoelner.piFinset [Fintype κ] [DecidableEq κ] {G : κ → Type*} {X : κ → Type*}
    [∀ j, Group (G j)] [∀ j, MulAction (G j) (X j)] [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSingletonClass (X j)] {F : ∀ j, ι → Finset (X j)}
    (hF : ∀ j, IsFoelner (G j) Measure.count l fun i => (F j i : Set (X j))) :
    IsFoelner (∀ j, G j) Measure.count l
      fun i => (Fintype.piFinset fun j => F j i : Set (∀ j, X j)) := by
  classical
  have hne : ∀ᶠ i in l, ∀ j, (F j i).Nonempty :=
    eventually_all.2 fun j => (TauCeti.isFoelner_count_iff.1 (hF j)).1
  refine TauCeti.isFoelner_count_iff.2
    ⟨hne.mono fun i hi => Fintype.piFinset_nonempty.2 hi, fun g => ?_⟩
  -- Each factor has overlap ratio tending to one.
  have hoverlap (j : κ) :
      Tendsto (fun i => (#((g j • F j i) ∩ F j i) : ℝ) / #(F j i)) l (𝓝 1) := by
    have h := (((hF j).tendsto_card_smul_symmDiff_div_card (g j)).div_const 2).const_sub 1
    rw [zero_div, sub_zero] at h
    refine h.congr' (hne.mono fun i hi => ?_)
    rw [card_smul_finset_symmDiff_div_card_eq (hi j)]
    ring
  have hlim := ((tendsto_finsetProd univ fun j _ => hoverlap j).const_sub 1).const_mul 2
  rw [prod_const_one, sub_self, mul_zero] at hlim
  refine hlim.congr' (hne.mono fun i hi => ?_)
  beta_reduce
  rw [card_smul_finset_symmDiff_div_card_eq (Fintype.piFinset_nonempty.2 hi),
    ← Fintype.piFinset_smul_finset g (fun j => F j i), ← Fintype.piFinset_inter,
    Fintype.card_piFinset, Fintype.card_piFinset, prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
