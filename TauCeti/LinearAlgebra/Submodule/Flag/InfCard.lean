/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.Submodule.CardFinrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.LinearAlgebra.Submodule.Basic

/-!
# Counting subspaces by their intersections with a flag

Let `K` be a finite division ring with `q` elements, and `F₀ ≥ F₁ ≥ ⋯ ≥ F_N = 0` a decreasing flag
of subspaces of a `K`-vector space, `F₀` finite-dimensional. The number of subspaces `W ≤ F₀` for
which `dim (W ∩ Fⱼ) - dim (W ∩ Fⱼ₊₁) = dⱼ` for all `j < N` is

`∏_{j < N} q ^ ((dim Fⱼ₊₁ - ∑_{j < i < N} dᵢ) dⱼ) · [dim Fⱼ - dim Fⱼ₊₁, dⱼ]_q`,

where `[n, k]_q` is the Gaussian binomial coefficient. This iterates the count of the subspaces with
a given intersection with one subspace, `TauCeti.natCard_submodule_inf_eq_finrank_eq`. The iteration
prescribes the dimensions `rⱼ = dim (W ∩ Fⱼ)` themselves, and needs `r_N = 0` rather than `F_N = 0`.

The count is used for the elementary abelian subgroups of a finite abelian `p`-group with a given
quotient type, where the flag is formed by the elements of the socle divisible by the powers of
`p`.

## Main results

* `TauCeti.card_submodule_finrank_inf_eq_prod`: the subspaces with prescribed dimensions of the
  intersections with the members of a decreasing chain, which need not reach `0`.
* `TauCeti.natCard_submodule_finrank_inf_flag`: the subspaces with given dimensions of the
  intersections with the members of a flag, in terms of the jumps of these dimensions.

## References

* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.4, where the count is
  made for the socle flag of a nilpotent module.
-/

public section

open Finset Module Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

/-- **Subspaces in a prescribed position with respect to a decreasing chain.** Let
`F₀ ≥ F₁ ≥ ⋯` be subspaces over a finite division ring with `q` elements, `F₀` finite-dimensional,
and let `r₀ ≥ r₁ ≥ ⋯` with `r_N = 0`. The subspaces `W` of `F₀` with `dim (W ∩ Fⱼ) = rⱼ` for every
`j` number `∏_{j < N} q ^ ((dim Fⱼ₊₁ - rⱼ₊₁) (rⱼ - rⱼ₊₁)) [dim Fⱼ - dim Fⱼ₊₁, rⱼ - rⱼ₊₁]_q`. The
chain need not reach `0`. When the exponent is truncated, there are no such subspaces and a later
factor is `0`. -/
theorem card_submodule_finrank_inf_eq_prod {F : ℕ → Submodule K V} (hF : Antitone F)
    [FiniteDimensional K (F 0)] {r : ℕ → ℕ} (hr : Antitone r) {N : ℕ} (hN : r N = 0) :
    Nat.card {W : Submodule K V // W ≤ F 0 ∧ ∀ j, finrank K ↥(W ⊓ F j) = r j} =
      ∏ j ∈ range N, Nat.card K ^ ((finrank K (F (j + 1)) - r (j + 1)) * (r j - r (j + 1))) *
        gaussianBinomial (Nat.card K) (finrank K (F j) - finrank K (F (j + 1)))
          (r j - r (j + 1)) := by
  induction N generalizing F r with
  | zero =>
    -- only the zero subspace has all intersections of dimension zero
    have hr0 (j : ℕ) : r j = 0 := Nat.eq_zero_of_le_zero (hN ▸ hr j.zero_le)
    have : Unique {W : Submodule K V // W ≤ F 0 ∧ ∀ j, finrank K ↥(W ⊓ F j) = r j} :=
      { default := ⟨⊥, bot_le, fun j ↦ by simp [hr0]⟩
        uniq W := Subtype.ext <| by
          have := finiteDimensional_of_le W.property.1
          have h := W.property.2 0
          rwa [inf_eq_left.2 W.property.1, hr0, Submodule.finrank_eq_zero] at h }
    rw [Nat.card_unique, prod_range_zero]
  | succ N ih =>
    have h10 : F 1 ≤ F 0 := hF zero_le_one
    have : FiniteDimensional K (F (0 + 1)) := finiteDimensional_of_le h10
    have hr10 : r 1 ≤ r 0 := hr zero_le_one
    -- the possible intersections with `F 1`
    let Inf := {S : Submodule K V // S ≤ F (0 + 1) ∧ ∀ j, finrank K ↥(S ⊓ F (j + 1)) = r (j + 1)}
    have : Finite Inf := finite_subtype_of_le (F 0) fun _ h ↦ h.1.trans h10
    have := Fintype.ofFinite Inf
    have hdim (S : Inf) : finrank K S.val = r 1 := by
      have := S.property.2 0
      rwa [inf_eq_left.2 S.property.1] at this
    have (S : Inf) : Finite {W : Submodule K V //
        W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + (r 0 - r 1)} :=
      finite_subtype_of_le (F 0) fun _ h ↦ h.1
    have hinf (W : Submodule K V) (j : ℕ) : W ⊓ F 1 ⊓ F (j + 1) = W ⊓ F (j + 1) := by
      rw [inf_assoc, inf_eq_right.2 (hF (Nat.le_add_left 1 j))]
    let e : {W : Submodule K V // W ≤ F 0 ∧ ∀ j, finrank K ↥(W ⊓ F j) = r j} ≃
        Σ S : Inf, {W : Submodule K V //
          W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + (r 0 - r 1)} :=
      { toFun W := ⟨⟨W.val ⊓ F 1, inf_le_right, fun j ↦ by
            rw [hinf]
            exact W.property.2 (j + 1)⟩, W.val, W.property.1, rfl, by
              have := W.property.2 0
              rw [inf_eq_left.2 W.property.1] at this
              rw [this, W.property.2 1, Nat.add_sub_cancel' hr10]⟩
        invFun x := ⟨x.2.val, x.2.property.1, fun j ↦ by
          cases j with
          | zero => rw [inf_eq_left.2 x.2.property.1, x.2.property.2.2, hdim,
              Nat.add_sub_cancel' hr10]
          | succ j =>
            have := x.1.property.2 j
            rwa [← x.2.property.2.1, hinf] at this⟩
        left_inv W := rfl
        right_inv x := Sigma.subtype_ext (Subtype.ext x.2.property.2.1) rfl }
    rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun S _ ↦ by
      rw [natCard_submodule_inf_eq_finrank_eq S.property.1 h10, hdim], sum_const, card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul,
      ih (F := fun j ↦ F (j + 1)) (r := fun j ↦ r (j + 1)) (fun _ _ h ↦ hF (by omega))
        (fun _ _ h ↦ hr (by omega)) hN, prod_range_succ']

/-- **Subspaces with given intersections with a flag.** Let `F₀ ≥ F₁ ≥ ⋯ ≥ F_N = 0` be a decreasing
chain of subspaces over a finite division ring with `q` elements, `F₀` finite-dimensional. The
subspaces `W` of `F₀` with `dim (W ∩ Fⱼ) = dim (W ∩ Fⱼ₊₁) + dⱼ` for all `j < N` number
`∏_{j < N} q ^ ((dim Fⱼ₊₁ - ∑_{j < i < N} dᵢ) dⱼ) [dim Fⱼ - dim Fⱼ₊₁, dⱼ]_q`. When the exponent is
truncated, there are no such subspaces and a later factor is `0`. -/
theorem natCard_submodule_finrank_inf_flag {F : ℕ → Submodule K V} (hF : Antitone F)
    [FiniteDimensional K (F 0)] {N : ℕ} (hN : F N = ⊥) (d : ℕ → ℕ) :
    Nat.card {W : Submodule K V // W ≤ F 0 ∧
        ∀ j < N, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j} =
      ∏ j ∈ range N,
        Nat.card K ^ ((finrank K (F (j + 1)) - ∑ i ∈ Ico (j + 1) N, d i) * d j) *
          gaussianBinomial (Nat.card K) (finrank K (F j) - finrank K (F (j + 1))) (d j) := by
  have hsucc (j : ℕ) (hj : j < N) : ∑ i ∈ Ico j N, d i = d j + ∑ i ∈ Ico (j + 1) N, d i :=
    sum_eq_sum_Ico_succ_bot hj d
  -- the jumps of the dimensions along the flag add up to the dimensions
  have hiff (W : Submodule K V) :
      (∀ j < N, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j) ↔
        ∀ j, finrank K ↥(W ⊓ F j) = ∑ i ∈ Ico j N, d i := by
    refine ⟨fun h ↦ sum_Ico_decreasingInduction (P := fun j r ↦ finrank K ↥(W ⊓ F j) = r)
      (fun j hj ↦ ?_) fun j hj r ih ↦ by rw [h j hj, ih, add_comm], fun h j hj ↦ by
        rw [h, h, hsucc j hj, add_comm]⟩
    rw [le_bot_iff.1 ((hF hj).trans hN.le), inf_bot_eq, finrank_bot]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun W ↦ and_congr_right fun _ ↦ hiff W),
    card_submodule_finrank_inf_eq_prod hF (r := fun j ↦ ∑ i ∈ Ico j N, d i) (N := N)
      (fun i j hij ↦ sum_le_sum_of_subset (Ico_subset_Ico_left hij)) (by simp)]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [hsucc j (mem_range.1 hj), Nat.add_sub_cancel]

end TauCeti
