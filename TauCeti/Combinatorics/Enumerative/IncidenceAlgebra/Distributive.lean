/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finset
import TauCeti.Order.Lattice.Distributive

/-!
# The Möbius function of a distributive lattice

Let `L` be a locally finite distributive lattice and `s ≤ t`. The atoms of the interval `[s, t]`
are the elements `a` with `s ⋖ a ≤ t`. If `t` is the join of these atoms, in the sense that every
`u ∈ [s, t]` lying above all of them is `t`, and there are `k` of them, then `μ(s, t) = (-1) ^ k`;
otherwise `μ(s, t) = 0` (`IncidenceAlgebra.mu_distribLattice`).

The second case is `IncidenceAlgebra.mu_eq_zero_of_forall_covBy_le`. In the first case the
interval `[s, t]` is boolean: `Finset.IccOrderIsoIccOfCovBy` identifies it with the subsets of
the set `A` of atoms of `[s, t]`. The value of `μ` on the subsets of a finite set
(`Finset.mu_eq_neg_one_pow_card_sdiff`) and its invariance under isomorphisms of intervals
(`OrderIso.mu_eq_mu_of_Icc`) then give `(-1) ^ #A`.

## Main results

* `IncidenceAlgebra.mu_distribLattice`: in a locally finite distributive lattice, `μ(s, t)` is
  `(-1) ^ k` if `t` is the join of the `k` atoms of `[s, t]`, and `0` otherwise.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.9.6.
* The library `PaperLib` of `google-deepmind/formal-papers` proves
  `IncidenceAlgebra.mu_distribLattice_apply` (`PaperLib/Order/MobiusInversion/CrapoComplement.lean`)
  with the condition that `[s, t]` is relatively complemented instead; this file does not use it.
-/

public section

open Finset

namespace IncidenceAlgebra

open Classical in
/-- The boolean case: if `t` is the join of the atoms of `[s, t]`, then `[s, t]` is isomorphic to
the subsets of the set `A` of atoms (`Finset.IccOrderIsoIccOfCovBy`), so `μ(s, t) = (-1) ^ #A`. -/
private theorem mu_eq_neg_one_pow_of_forall {L 𝕜 : Type*} [DistribLattice L]
    [LocallyFiniteOrder L] [DecidableEq L] [Ring 𝕜] {s t : L} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, (∀ a, s ⋖ a → a ≤ t → a ≤ u) → u = t) :
    mu 𝕜 s t = (-1) ^ #{a ∈ Icc s t | s ⋖ a} := by
  have hA (a : L) : a ∈ {a ∈ Icc s t | s ⋖ a} ↔ s ⋖ a ∧ a ≤ t := by
    simp only [mem_filter, mem_Icc]
    exact ⟨fun ⟨⟨_, hat⟩, hsa⟩ => ⟨hsa, hat⟩, fun ⟨hsa, hat⟩ => ⟨⟨hsa.le, hat⟩, hsa⟩⟩
  rw [← (IccOrderIsoIccOfCovBy (fun a ha => (hA a).1 ha) hst fun u hu hall =>
      h u (mem_Icc.2 hu) fun a hsa hat => hall a ((hA a).2 ⟨hsa, hat⟩)).mu_eq_mu_of_Icc,
    Finset.mu_eq_neg_one_pow_card_sdiff (empty_subset _), sdiff_empty]

open Classical in
/-- *The Möbius function of a distributive lattice*: for `s ≤ t` in a locally finite
distributive lattice, `μ(s, t) = (-1) ^ k` if `t` is the join of the `k` atoms of `[s, t]` (every
`u ∈ [s, t]` lying above each `a` with `s ⋖ a ≤ t` is `t`), and `μ(s, t) = 0` otherwise. -/
theorem mu_distribLattice {L 𝕜 : Type*} [DistribLattice L] [LocallyFiniteOrder L]
    [DecidableEq L] [Ring 𝕜] {s t : L} (hst : s ≤ t) :
    mu 𝕜 s t = if ∀ u ∈ Icc s t, (∀ a, s ⋖ a → a ≤ t → a ≤ u) → u = t
      then (-1) ^ #{a ∈ Icc s t | s ⋖ a} else 0 := by
  split_ifs with h
  · exact mu_eq_neg_one_pow_of_forall hst h
  · -- Some `u < t` lies above every atom, so `μ(s, t)` vanishes.
    push Not at h
    obtain ⟨u, hu, hall, hne⟩ := h
    rw [mem_Icc] at hu
    exact mu_eq_zero_of_forall_covBy_le hu.1 (lt_of_le_of_ne hu.2 hne) hall

end IncidenceAlgebra
