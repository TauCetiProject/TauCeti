/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Card

/-!
# The multiset of values of a finitely supported function on a finite type

On a finite type `σ`, the values of a finitely supported function `d : σ →₀ M` at all points are
its values on the support together with a zero for every other point. So a multiset without zeros
is the multiset of nonzero values of `d` exactly when, padded with zeros, it is the multiset of all
values of `d`. For exponent vectors of monomials this passes between the nonzero exponents and the
exponents at all variables.

## Main results

* `Finsupp.map_univ_val`: the multiset of all values of `d` in terms of its values on the support.
* `Finsupp.map_support_val_eq_iff`: a multiset `m` with `0 ∉ m` is the multiset of values of `d` on
  its support if and only if `m`, padded with zeros, is the multiset of all values of `d`.
-/

public section

open Finset

namespace Finsupp

variable {σ M : Type*} [Fintype σ] [Zero M]

/-- **The values of a finitely supported function on a finite type**, as a multiset: its values on
the support, together with a zero for each point outside the support. -/
theorem map_univ_val (d : σ →₀ M) :
    univ.val.map d =
      d.support.val.map d + Multiset.replicate (Fintype.card σ - #d.support) 0 := by
  classical
  have hval : (univ : Finset σ).val = d.support.val + d.supportᶜ.val := by
    rw [compl_eq_univ_sdiff, sdiff_val, Multiset.add_comm,
      Multiset.add_sub_cancel (val_le_iff.mpr (subset_univ _))]
  have hzero : d.supportᶜ.val.map d = Multiset.replicate (Fintype.card σ - #d.support) 0 := by
    rw [Multiset.map_congr rfl fun x hx => notMem_support_iff.mp (mem_compl.mp hx),
      Multiset.map_const', card_val, card_compl]
  rw [hval, Multiset.map_add, hzero]

/-- A multiset `m` not containing `0` is the multiset of values of `d` on its support if and only
if `m`, with a zero added for each remaining point, is the multiset of values of `d` at all
points. -/
theorem map_support_val_eq_iff {m : Multiset M} (hm : 0 ∉ m) (d : σ →₀ M) :
    d.support.val.map d = m ↔
      univ.val.map d = m + Multiset.replicate (Fintype.card σ - m.card) 0 := by
  classical
  rw [map_univ_val]
  refine ⟨fun hd => by rw [hd, ← hd, Multiset.card_map, card_val], fun hd => ?_⟩
  -- Neither multiset contains `0`, and every other element has the same multiplicity in both.
  ext b
  obtain rfl | hb := eq_or_ne b 0
  · simp [hm]
  · simpa [Multiset.count_replicate, hb.symm] using congrArg (Multiset.count b) hd

end Finsupp
