/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Wiman.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Wiman's period bound for cyclic groups

The `wiman` theorem bounds the order of a **cyclic** group with a generating vector of hyperbolic
signature: `|G| ≤ 4g + 2`.  This file records the resulting bound on a single branch period
`m_j = σ.m j`:

* `m_le_four_mul_genus_add_two_of_isCyclic`: when `G` is cyclic, every period satisfies
  `m_j ≤ 4g + 2`, where `g = genusOfOrder σ |G|`, because `m_j ∣ |G|`.

The bound is stated over `ℚ` in terms of the rational genus `g = genusOfOrder σ |G|`; when `g` is a
natural number, rewriting and casting gives the integer form `σ.m j ≤ 4g + 2`.

These are the cases of the Wiman period bound in which the cyclic group is the whole group.
When a branch entry generates `G`, that is `σ.m j = |G|`, the bound and the equality
characterization `σ = (0; 2, 2k + 1, 4k + 2)` follow from `wiman` and `wiman_eq_iff` by rewriting
`|G|` to `σ.m j`; they are not packaged as separate theorems here.  The general `m_j ≤ 4g + 2` for
an arbitrary finite `G` needs a cyclic quotient/covering construction that is not part of this file.
-/

public section

open TauCeti

namespace TauCeti.GenVector

/-- **Wiman's period bound for cyclic groups.**  For a cyclic group `G` and a generating vector
`v : GenVector G σ` of a hyperbolic signature, every branch period `m_j` satisfies
`m_j ≤ 4g + 2`, where `g = genusOfOrder σ |G|`.  The bound is stated over `ℚ`; if `g` is a
natural number, rewriting and casting gives `σ.m j ≤ 4g + 2`. -/
public theorem m_le_four_mul_genus_add_two_of_isCyclic {G : Type*} [Group G] [IsCyclic G]
    {σ : Signature} (v : GenVector G σ) (hσ : σ.IsHyperbolic) (j : Fin σ.r) :
    (σ.m j : ℚ) ≤ 4 * σ.genusOfOrder (Nat.card G) + 2 := by
  -- An infinite cyclic group is torsion-free, so it has no branch entry of order `m_j ≥ 2`.
  have hfin : Finite G := by
    cases finite_or_infinite G
    · assumption
    · have hle : orderOf (v.c j) ≤ 1 := IsMulTorsionFree.orderOf_le_one (v.c j)
      have h2 := σ.two_le j
      rw [v.orderOf_c j] at hle
      omega
  have hle : (σ.m j : ℚ) ≤ Nat.card G := by
    exact_mod_cast v.m_le_natCard j
  exact hle.trans (wiman v hσ)

end TauCeti.GenVector
