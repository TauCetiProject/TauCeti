/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Submodule.Pi.Basic
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.GroupTheory.Index.Pi

/-!
# The index of a product of submodules over a product of rings

Let `R i` be a family of rings indexed by an arbitrary type `ι` and `M i` an `R i`-module for each
`i`. If the submodules `p i ≤ M i` are `⊤` outside a finite set `S` of indices, the index
`Submodule.cardQuot` of their product `TauCeti.piRing p ≤ ∀ i, M i` is the product over `S` of
the indices of the `p i`. As `Submodule.cardQuot` is `0` for a submodule of infinite index, both
sides are `0` as soon as one of the `p i`, `i ∈ S`, has infinite index.

## Main results

* `TauCeti.cardQuot_piRing`: the index of a product of submodules that are `⊤` outside a finite
  set `S` is the product over `S` of their indices. It is the analogue over a product ring and an
  arbitrary index type of `Submodule.cardQuot_pi` (one ring of scalars, finite index type). It is
  the formula for additive subgroups, `Finset.addSubgroup_index_pi` together with
  `Set.addSubgroup_pi_univ_eq_pi`, read for the underlying additive subgroups.
-/

public section

open Submodule

namespace TauCeti

variable {ι : Type*} {R : ι → Type*} {M : ι → Type*} [∀ i, Ring (R i)]
  [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)]

/-- If the submodules `p i ≤ M i` are `⊤` outside a finite set `S` of indices, the index of their
product is the product over `S` of their indices (with `Submodule.cardQuot` `0` for an infinite
index, so both sides are `0` when some `p i`, `i ∈ S`, has infinite index). It is the analogue of
`Submodule.cardQuot_pi` (one ring of scalars, finite index type) over a product ring, and follows
from the subgroup formula `Finset.addSubgroup_index_pi`. -/
theorem cardQuot_piRing (p : ∀ i, Submodule (R i) (M i)) {S : Finset ι}
    (hS : ∀ i ∉ S, p i = ⊤) : (piRing p).cardQuot = ∏ i ∈ S, (p i).cardQuot := by
  -- The underlying additive subgroup is `AddSubgroup.pi Set.univ` of the `p i`, which equals the
  -- product constrained on `S` only, as `p i = ⊤` off `S`.
  have h_eq :
      (piRing p).toAddSubgroup = AddSubgroup.pi (S : Set ι) fun i ↦ (p i).toAddSubgroup := by
    rw [← Set.addSubgroup_pi_univ_eq_pi _ _ fun i hi ↦ by rw [hS i hi, top_toAddSubgroup]]
    ext x
    simp only [mem_toAddSubgroup, mem_piRing, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  -- `Submodule.cardQuot` is by definition the index of the underlying additive subgroup. The
  -- lemma stating this, `Submodule.cardQuot_eq_index`, lives in a Tau Ceti module that imports
  -- Dedekind-domain norm theory, so the definitional step is taken here instead.
  change (piRing p).toAddSubgroup.index = ∏ i ∈ S, (p i).toAddSubgroup.index
  rw [h_eq, Finset.addSubgroup_index_pi]

end TauCeti
