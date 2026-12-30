/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.GroupTheory.Perm.MinSupport.Basic
import TauCeti.GroupTheory.GroupAction.Primitive.Distinguishers
import TauCeti.GroupTheory.Perm.MinSupport.Bochert

/-!
# The minimum support of a primitive group

Let `G` be a primitive group of permutations of `n` points that does not contain the alternating
group. This file proves that every nonidentity element of `G` moves at least `√n / 2` points: if `m`
is the minimum support of `G` (classically, its *minimal degree*), then `n ≤ 4 * m ^ 2`.

If `G` is not doubly transitive, this is Babai's theorem on distinguishers. If `G` is doubly
transitive, Bochert's theorem gives the stronger bound `n ≤ 4 * m` for `n ≥ 38`, and for smaller `n`
the bound follows from `4 ≤ m`, which is Jordan's theorem on primitive groups containing a
transposition or a three-cycle.

The order of magnitude is best possible: the symmetric group on `k ≥ 5` letters acts primitively
and faithfully on the `k * (k - 1) / 2` pairs of letters, and a transposition moves only
`2 * (k - 2)` of them.

## Main results

* `Subgroup.card_le_four_mul_sq_of_isPreprimitive_of_minSupport_eq_some` and
  `Subgroup.sqrt_card_div_two_le_of_isPreprimitive_of_minSupport_eq_some`: the bound `√n / 2 ≤ m`
  for the minimum support `m` of a primitive group not containing the alternating group.
* `Subgroup.alternatingGroup_le_of_isPreprimitive_of_four_mul_sq_card_supportFinset_lt`: a
  primitive group with a nonidentity element moving fewer than `√n / 2` points contains the
  alternating group.

## References

* L. Babai, *On the order of uniprimitive permutation groups*, Ann. of Math. 113 (1981), 553–568.
* L. Bary-Soroker, D. Koukoulopoulos, G. Kozma, *Irreducibility of random polynomials: general
  measures*, Invent. Math. 233 (2023), 1041–1120, Lemma 12.7.
-/

public section

open Equiv Equiv.Perm Finset MulAction

namespace Subgroup

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {m : ℕ}

/-- **The minimum support of a primitive group.** If a primitive permutation group of degree `n`
that does not contain the alternating group has minimum support `m`, then `n ≤ 4 * m ^ 2`. -/
theorem card_le_four_mul_sq_of_isPreprimitive_of_minSupport_eq_some (hG : IsPreprimitive G α)
    (hA : ¬alternatingGroup α ≤ G) (hm : G.minSupport = some m) :
    Fintype.card α ≤ 4 * m ^ 2 := by
  by_cases h2 : IsMultiplyPretransitive G α 2
  · have h4 := four_le_of_isPreprimitive_of_minSupport_eq_some hG hA hm
    obtain hn | hn := le_or_gt 38 (Fintype.card α)
    · have := card_le_four_mul_of_minSupport_eq_some h2 hA hn hm
      nlinarith
    · nlinarith
  · obtain ⟨σ, hσ, h1, rfl⟩ := exists_mem_card_supportFinset_eq_of_minSupport_eq_some hm
    obtain ⟨x, hx⟩ := Perm.ext_iff.not.1 h1 |> not_forall.1
    convert card_le_four_mul_sq_card_filter_smul_ne h2 (g := (⟨σ, hσ⟩ : G)) (x := x) hx using 4
    ext z
    simp [Subgroup.smul_def]

/-- The minimum support of a primitive permutation group of degree `n` that does not contain the
alternating group is at least `√n / 2`. -/
theorem sqrt_card_div_two_le_of_isPreprimitive_of_minSupport_eq_some (hG : IsPreprimitive G α)
    (hA : ¬alternatingGroup α ≤ G) (hm : G.minSupport = some m) :
    √(Fintype.card α) / 2 ≤ m := by
  rw [div_le_iff₀ two_pos]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : (Fintype.card α : ℝ) ≤ 4 * (m : ℝ) ^ 2 :=
    mod_cast card_le_four_mul_sq_of_isPreprimitive_of_minSupport_eq_some hG hA hm
  linarith

/-- A primitive permutation group of degree `n` with a nonidentity element that moves fewer than
`√n / 2` points contains the alternating group. -/
theorem alternatingGroup_le_of_isPreprimitive_of_four_mul_sq_card_supportFinset_lt
    (hG : IsPreprimitive G α) {σ : Perm α} (hσ : σ ∈ G) (h1 : σ ≠ 1)
    (h : 4 * #σ.supportFinset ^ 2 < Fintype.card α) : alternatingGroup α ≤ G := by
  by_contra hA
  obtain ⟨m, hm⟩ := exists_minSupport_eq_some (G := G) fun hbot ↦
    h1 (Subgroup.mem_bot.1 (hbot ▸ hσ))
  have hle := le_card_supportFinset_of_minSupport_eq_some hm hσ h1
  have hn := card_le_four_mul_sq_of_isPreprimitive_of_minSupport_eq_some hG hA hm
  nlinarith

end Subgroup
