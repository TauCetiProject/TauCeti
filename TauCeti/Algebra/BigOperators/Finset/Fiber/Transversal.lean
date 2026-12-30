/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products of sums over fibres as sums over transversals

For a map `g : ι → κ` and a finite set `t` of values, a transversal of the fibres of `g` over `t`
is a set `u` of indices that `g` maps bijectively onto `t`: it contains exactly one index over each
value in `t`. Multiplying out a product over `k ∈ t` of sums over the fibre of `g` at `k` gives a
sum over these transversals.

`Finset.prod_sum` indexes the same expansion by dependent functions on `t`. The form with sets is
the one needed when the transversals are themselves the objects being counted, as for the subgraphs
of a multigraph lying over a given simple graph.
-/

public section

namespace Finset

variable {ι κ R : Type*} [DecidableEq κ] [CommSemiring R]

open Classical in
/-- A product over `k ∈ t` of sums over the indices `i ∈ s` with `g i = k` is a sum over the subsets
of `s` that `g` maps bijectively onto `t`. -/
theorem prod_sum_filter_eq_sum_powerset_bijOn (s : Finset ι) (t : Finset κ) (g : ι → κ)
    (w : ι → R) :
    ∏ k ∈ t, ∑ i ∈ s with g i = k, w i =
      ∑ u ∈ s.powerset.filter fun u : Finset ι => Set.BijOn g u t, ∏ i ∈ u, w i := by
  rw [prod_sum]
  -- A choice function on `t` corresponds to its set of values.
  have hg {p : ∀ k ∈ t, ι} (hp : p ∈ t.pi fun k => {i ∈ s | g i = k}) (k : κ) (hk : k ∈ t) :
      p k hk ∈ s ∧ g (p k hk) = k := mem_filter.1 (mem_pi.1 hp k hk)
  have hmem (p : ∀ k ∈ t, ι) (i : ι) :
      i ∈ t.attach.image (fun k => p k.val k.property) ↔ ∃ k, ∃ hk : k ∈ t, p k hk = i := by
    simp
  refine sum_bij (fun p _ => t.attach.image fun k => p k.val k.property) (fun p hp => ?_)
    (fun p hp q hq h => ?_) (fun u hu => ?_) (fun p hp => ?_)
  · refine mem_filter.2 ⟨mem_powerset.2 fun i hi => ?_, fun i hi => ?_, fun i hi j hj h => ?_,
      fun k hk => ⟨p k hk, mem_coe.2 ((hmem p _).2 ⟨k, hk, rfl⟩), (hg hp k hk).2⟩⟩
    · obtain ⟨k, hk, rfl⟩ := (hmem p i).1 hi
      exact (hg hp k hk).1
    · obtain ⟨k, hk, rfl⟩ := (hmem p i).1 (mem_coe.1 hi)
      rwa [(hg hp k hk).2]
    · obtain ⟨k, hk, rfl⟩ := (hmem p i).1 (mem_coe.1 hi)
      obtain ⟨l, hl, rfl⟩ := (hmem p j).1 (mem_coe.1 hj)
      obtain rfl : k = l := by rwa [(hg hp k hk).2, (hg hp l hl).2] at h
      rfl
  · funext k hk
    obtain ⟨l, hl, hlk⟩ := (hmem q _).1 (h ▸ (hmem p _).2 ⟨k, hk, rfl⟩)
    obtain rfl : l = k := by rw [← (hg hq l hl).2, hlk, (hg hp k hk).2]
    exact hlk.symm
  · obtain ⟨hus, hu⟩ := mem_filter.1 hu
    choose f hfu hf using hu.surjOn
    refine ⟨fun k hk => f (mem_coe.2 hk), mem_pi.2 fun k hk =>
      mem_filter.2 ⟨mem_powerset.1 hus (hfu hk), hf hk⟩, ?_⟩
    ext i
    refine (hmem (fun k hk => f (mem_coe.2 hk)) i).trans
      ⟨fun ⟨k, hk, hi⟩ => hi ▸ hfu hk, fun hi => ⟨g i, hu.mapsTo hi,
      hu.injOn (hfu (hu.mapsTo hi)) hi (hf (hu.mapsTo hi))⟩⟩
  · refine (prod_image fun k _ l _ h => Subtype.ext ?_).symm
    have h' := congrArg g h
    rwa [(hg hp k.val k.property).2, (hg hp l.val l.property).2] at h'

end Finset
