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
import TauCeti.GroupTheory.Amenable.Foelner

/-!
# Products of Følner families of finite sets

Let `G j` be finitely many groups and, for each `j`, let `F j i ⊆ G j` be finite sets forming a
Følner family along a filter `l` for counting measure. Then the products `∏ j, F j i` form a Følner
family of the product group `∏ j, G j` along `l`.

For a finite subset `F` of a group, `|gF ∆ F| = 2 (|F| - |gF ∩ F|)`, so the relative boundaries of
`F` at `g` tend to zero exactly when the overlap ratios `|gF ∩ F| / |F|` tend to one, and overlap
ratios are multiplicative in products.

## Main results

* `IsFoelner.piFinset`, `IsAddFoelner.piFinset`: finite products of Følner families of finite sets.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped Pointwise symmDiff

variable {ι κ : Type*} {l : Filter ι}

/-- The relative boundary of a nonempty finite set is twice the defect of its overlap ratio. -/
@[to_additive card_vadd_symmDiff_div_card_eq /-- The relative boundary of a nonempty finite set
is twice the defect of its overlap ratio. -/]
private theorem card_smul_symmDiff_div_card_eq {G : Type*} [Group G] [DecidableEq G]
    {F : Finset G} (hF : F.Nonempty) (g : G) :
    (#((g • F) ∆ F) : ℝ) / #F = 2 * (1 - #((g • F) ∩ F) / #F) := by
  have h0 : (#F : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  have h : (#((g • F) \ F) : ℝ) + #((g • F) ∩ F) = #F := by
    exact_mod_cast (card_sdiff_add_card_inter _ _).trans (card_smul_finset g F)
  rw [card_smul_finset_symmDiff, Nat.cast_mul, Nat.cast_ofNat, ← h]
  rw [← h] at h0
  field_simp
  ring

/-- **Products of Følner families.** If finite sets `F j i ⊆ G j` form a Følner family along `l` for
each of finitely many `j`, then the products `∏ j, F j i` form a Følner family of `∏ j, G j`. -/
@[to_additive /-- **Products of additive Følner families.** If finite sets `F j i ⊆ G j` form an
additive Følner family along `l` for each of finitely many `j`, then the products `∏ j, F j i` form
an additive Følner family of `∏ j, G j`. -/]
theorem IsFoelner.piFinset [Fintype κ] [DecidableEq κ] {G : κ → Type*} [∀ j, Group (G j)]
    [∀ j, MeasurableSpace (G j)] [∀ j, MeasurableSingletonClass (G j)]
    {F : ∀ j, ι → Finset (G j)}
    (hF : ∀ j, IsFoelner (G j) Measure.count l fun i => (F j i : Set (G j))) :
    IsFoelner (∀ j, G j) Measure.count l
      fun i => (Fintype.piFinset fun j => F j i : Set (∀ j, G j)) := by
  classical
  have hne : ∀ᶠ i in l, ∀ j, (F j i).Nonempty :=
    eventually_all.2 fun j => (isFoelner_count_iff.1 (hF j)).1
  refine isFoelner_count_iff.2 ⟨hne.mono fun i hi => Fintype.piFinset_nonempty.2 hi, fun g => ?_⟩
  -- Each factor has overlap ratio tending to one.
  have hoverlap (j : κ) :
      Tendsto (fun i => (#((g j • F j i) ∩ F j i) : ℝ) / #(F j i)) l (𝓝 1) := by
    have h := (((hF j).tendsto_card_smul_symmDiff_div_card (g j)).div_const 2).const_sub 1
    rw [zero_div, sub_zero] at h
    refine h.congr' (hne.mono fun i hi => ?_)
    rw [card_smul_symmDiff_div_card_eq (hi j)]
    ring
  have hlim := ((tendsto_finsetProd univ fun j _ => hoverlap j).const_sub 1).const_mul 2
  rw [prod_const_one, sub_self, mul_zero] at hlim
  refine hlim.congr' (hne.mono fun i hi => ?_)
  have hinter : (g • Fintype.piFinset fun j => F j i) ∩ (Fintype.piFinset fun j => F j i) =
      Fintype.piFinset fun j => (g j • F j i) ∩ F j i := by
    ext x
    simp [← inv_smul_mem_iff, forall_and]
  beta_reduce
  rw [card_smul_symmDiff_div_card_eq (Fintype.piFinset_nonempty.2 hi), hinter,
    Fintype.card_piFinset, Fintype.card_piFinset, prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
