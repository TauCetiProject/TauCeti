/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The Möbius function of the lattice of finite sets

In the lattice `Finset α` of finite subsets of a type, ordered by inclusion, the Möbius function is
`μ(s, t) = (-1) ^ #(t \ s)` for `s ⊆ t` (`Finset.mu_eq_neg_one_pow_card_sdiff`). The interval
`[s, t]` consists of the sets `s ∪ u` for `u ⊆ t \ s`, and the alternating sum of `(-1) ^ #u` over
the subsets `u` of a nonempty finite set vanishes, so `(s, t) ↦ (-1) ^ #(t \ s)` is a left inverse
of the zeta function.

This is the Möbius function of a boolean algebra; through the invariance of the Möbius function
under isomorphisms of intervals it evaluates `μ` on every interval isomorphic to the lattice of
subsets of a finite set (`OrderIso.mu_eq_neg_one_pow_card`).

## Main results

* `Finset.mu_eq_neg_one_pow_card_sdiff`: `μ(s, t) = (-1) ^ #(t \ s)` for finite sets `s ⊆ t`.
* `OrderIso.mu_eq_neg_one_pow_card`: if `[a, b]` is isomorphic to the lattice of subsets of a set
  with `k` elements, then `μ(a, b) = (-1) ^ k`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.8.3 and (3.18).
* C. Defant, AxiomMath, *EnumerativeCombinatorics*,
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusComputation.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>: `OrderIso.mu_eq_neg_one_pow_card` is
  adapted from its `mu_eq_neg_one_pow_of_orderIso_finset`.
-/

public section

open Finset IncidenceAlgebra

namespace Finset

variable {𝕜 α : Type*} [Ring 𝕜] [DecidableEq α] {s t : Finset α}

/-- The Möbius function of the lattice of finite subsets of `α`: for `s ⊆ t`,
`μ(s, t) = (-1) ^ #(t \ s)`. -/
theorem mu_eq_neg_one_pow_card_sdiff (h : s ⊆ t) : mu 𝕜 s t = (-1) ^ #(t \ s) := by
  -- The function `(s, t) ↦ (-1) ^ #(t \ s)` on `s ⊆ t` is a left inverse of `zeta`, hence `mu`.
  let f : IncidenceAlgebra 𝕜 (Finset α) :=
    ⟨fun s t => if s ⊆ t then (-1) ^ #(t \ s) else 0, fun _ _ h => ite_eq_right h⟩
  have hf_apply : ∀ s t, f s t = if s ⊆ t then (-1) ^ #(t \ s) else 0 := fun _ _ => rfl
  have hf : f * zeta 𝕜 = 1 := by
    ext s t hst
    -- `[s, t]` is the image of the subsets of `t \ s` under `u ↦ s ∪ u`.
    have hsum : ∑ u ∈ Icc s t, f s u * zeta 𝕜 u t = ∑ u ∈ (t \ s).powerset, (-1 : 𝕜) ^ #u := by
      rw [Icc_eq_image_powerset hst, sum_image fun u hu v hv huv => by
        rw [← union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.1 hu)),
          ← union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.1 hv)), huv]]
      refine sum_congr rfl fun u hu => ?_
      have hu := mem_powerset.1 hu
      rw [hf_apply, ite_eq_left subset_union_left, zeta_apply,
        ite_eq_left (union_subset hst (hu.trans sdiff_subset)), mul_one,
        union_sdiff_cancel_left (disjoint_sdiff.mono_right hu)]
    have halt := congrArg (Int.cast : ℤ → 𝕜) (sum_powerset_neg_one_pow_card (x := t \ s))
    push_cast at halt
    rw [IncidenceAlgebra.mul_apply, hsum, halt, IncidenceAlgebra.one_apply]
    exact if_congr (sdiff_eq_empty_iff_subset.trans ⟨hst.antisymm, fun h => h ▸ subset_rfl⟩) rfl rfl
  rw [← left_inv_eq_right_inv hf zeta_mul_mu, hf_apply, ite_eq_left h]

end Finset

/-- *The Möbius function of a boolean interval*: if the interval `[a, b]` is isomorphic to the
lattice of subsets of a type `β` with `k` elements, then `μ(a, b) = (-1) ^ k`. -/
theorem OrderIso.mu_eq_neg_one_pow_card {𝕜 α β : Type*} [Ring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [Fintype β] {a b : α} (e : Set.Icc a b ≃o Finset β) :
    mu 𝕜 a b = (-1) ^ Fintype.card β := by
  classical
  let e' : Finset β ≃o Set.Icc (⊥ : Finset β) ⊤ :=
    OrderIso.Set.univ.symm.trans (Set.orderIsoOfEq _ _ Set.Icc_bot_top.symm)
  rw [(e.trans e').mu_eq_mu_of_Icc, Finset.mu_eq_neg_one_pow_card_sdiff bot_le, bot_eq_empty,
    sdiff_empty, top_eq_univ, card_univ]
