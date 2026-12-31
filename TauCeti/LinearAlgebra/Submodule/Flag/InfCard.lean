/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.Submodule.CardFinrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Submodule.Basic

/-!
# Counting subspaces by their intersections with a flag

Let `K` be a finite division ring with `q` elements, and `F₀ ≥ F₁ ≥ ⋯ ≥ F_N = 0` a decreasing flag
of subspaces of a `K`-vector space, `F₀` finite-dimensional. The number of subspaces `W ≤ F₀` for
which `dim (W ∩ Fⱼ) - dim (W ∩ Fⱼ₊₁) = dⱼ` for all `j < N` is

`∏_{j < N} q ^ ((dim Fⱼ₊₁ - ∑_{j < i < N} dᵢ) dⱼ) · [dim Fⱼ - dim Fⱼ₊₁, dⱼ]_q`,

where `[n, k]_q` is the Gaussian binomial coefficient. This iterates the count of the subspaces with
a given intersection with one subspace, `TauCeti.natCard_submodule_inf_eq_finrank_eq`.

The iteration is carried out for the subspaces `W ≤ F₀` with prescribed dimensions
`dim (W ∩ Fⱼ) = rⱼ` for all `j`, where `r_s = 0`. In that form the chain need not end in `0`: the
condition at `s` only says that `W` meets `F_s` trivially.

The count is used for the elementary abelian subgroups of a finite abelian `p`-group with a given
quotient type, where the flag is formed by the elements of the socle divisible by the powers of
`p`.

## Main results

* `TauCeti.natCard_submodule_finrank_inf_eq_prod`: the subspaces with prescribed dimensions of the
  intersections with the members of a descending chain, which need not end in `0`.
* `TauCeti.natCard_submodule_finrank_inf_flag`: the subspaces with given jumps of the
  dimensions of the intersections with the members of a flag.

## References

* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Example 2.4, where the count is
  made for the socle flag of a nilpotent module.
-/

public section

open Finset Module Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

omit [Finite K] in
/-- The jumps of the dimensions along a flag that ends in `⊥` add up to the dimension. -/
private theorem finrank_inf_eq_sum_Ico {F : ℕ → Submodule K V} {N : ℕ} (hN : F N = ⊥)
    {d : ℕ → ℕ} {W : Submodule K V}
    (hW : ∀ j < N, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j) {j : ℕ} (hj : j ≤ N) :
    finrank K ↥(W ⊓ F j) = ∑ i ∈ Ico j N, d i := by
  induction hj using Nat.decreasingInduction with
  | self => rw [hN, inf_bot_eq, finrank_bot, Ico_self, sum_empty]
  | of_succ j hj ih => rw [hW j hj, ih, sum_eq_sum_Ico_succ_bot hj, add_comm]

/-- **The number of subspaces in a prescribed position with respect to a descending chain.** Let
`F 0 ≥ F 1 ≥ ⋯` be subspaces of a vector space over a finite division ring with `q` elements, `F 0`
finite-dimensional, and let `r 0 ≥ r 1 ≥ ⋯` with `r s = 0`. The subspaces `W ≤ F 0` with
`dim (W ⊓ F i) = r i` for every `i` number
`∏_{i < s} q ^ ((dim F (i+1) - r (i+1)) (r i - r (i+1))) [dim F i - dim F (i+1), r i - r (i+1)]_q`.
-/
theorem natCard_submodule_finrank_inf_eq_prod {F : ℕ → Submodule K V} (hF : Antitone F)
    [FiniteDimensional K (F 0)] {r : ℕ → ℕ} (hr : Antitone r) {s : ℕ} (hs : r s = 0) :
    Nat.card {W : Submodule K V // W ≤ F 0 ∧ ∀ i, finrank K ↥(W ⊓ F i) = r i} =
      ∏ i ∈ range s, Nat.card K ^ ((finrank K (F (i + 1)) - r (i + 1)) * (r i - r (i + 1))) *
        gaussianBinomial (Nat.card K) (finrank K (F i) - finrank K (F (i + 1)))
          (r i - r (i + 1)) := by
  induction s generalizing F r with
  | zero =>
    -- only the zero subspace has all intersection dimensions zero
    have hr0 (i : ℕ) : r i = 0 := Nat.eq_zero_of_le_zero (hs ▸ hr (Nat.zero_le i))
    rw [prod_range_zero, Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊥, bot_le, fun i ↦ by simp [hr0]⟩, fun W ↦ Subtype.ext ?_⟩
    have h := W.property.2 0
    have := finiteDimensional_of_le W.property.1
    rwa [inf_eq_left.2 W.property.1, hr0, Submodule.finrank_eq_zero] at h
  | succ s ih =>
    have h10 : F 1 ≤ F 0 := hF zero_le_one
    have : FiniteDimensional K (F (0 + 1)) := finiteDimensional_of_le h10
    -- the possible intersections with `F 1`
    let Inf := {S : Submodule K V // S ≤ F (0 + 1) ∧
      ∀ i, finrank K ↥(S ⊓ F (i + 1)) = r (i + 1)}
    have : Finite Inf := finite_subtype_of_le (F 0) fun _ h ↦ h.1.trans h10
    have := Fintype.ofFinite Inf
    have (S : Inf) : Finite {W : Submodule K V //
        W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + (r 0 - r 1)} :=
      finite_subtype_of_le (F 0) fun _ h ↦ h.1
    have hinf (W : Submodule K V) (i : ℕ) : W ⊓ F 1 ⊓ F (i + 1) = W ⊓ F (i + 1) := by
      rw [inf_assoc, inf_eq_right.2 (hF (Nat.le_add_left 1 i))]
    have hdim (S : Inf) : finrank K S.val = r 1 := by
      have h := S.property.2 0
      rwa [inf_eq_left.2 S.property.1] at h
    have hr10 : r 1 + (r 0 - r 1) = r 0 := Nat.add_sub_cancel' (hr zero_le_one)
    let e : {W : Submodule K V // W ≤ F 0 ∧ ∀ i, finrank K ↥(W ⊓ F i) = r i} ≃
        Σ S : Inf, {W : Submodule K V //
          W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + (r 0 - r 1)} :=
      { toFun W := ⟨⟨W.val ⊓ F 1, inf_le_right, fun i ↦ by
            rw [hinf]
            exact W.property.2 (i + 1)⟩, W.val, W.property.1, rfl, by
              rw [W.property.2 1, hr10, ← W.property.2 0, inf_eq_left.2 W.property.1]⟩
        invFun x := ⟨x.2.val, x.2.property.1, fun i ↦ by
          cases i with
          | zero => rw [inf_eq_left.2 x.2.property.1, x.2.property.2.2, hdim, hr10]
          | succ i => rw [← hinf, x.2.property.2.1, x.1.property.2 i]⟩
        left_inv W := rfl
        right_inv x := Sigma.subtype_ext (Subtype.ext x.2.property.2.1) rfl }
    rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun S _ ↦ by
      rw [natCard_submodule_inf_eq_finrank_eq S.property.1 h10, hdim], sum_const, card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul,
      ih (F := fun i ↦ F (i + 1)) (fun _ _ h ↦ hF (by omega)) (r := fun i ↦ r (i + 1))
        (fun _ _ h ↦ hr (by omega)) hs, prod_range_succ']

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
  -- the jumps `dⱼ` amount to the dimensions `∑_{j ≤ i < N} dᵢ`
  have hiff (W : Submodule K V) :
      (∀ j < N, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j) ↔
        ∀ j, finrank K ↥(W ⊓ F j) = ∑ i ∈ Ico j N, d i := by
    refine ⟨fun hW j ↦ ?_, fun hW j hj ↦ by
      rw [hW, hW, sum_eq_sum_Ico_succ_bot hj, add_comm]⟩
    rcases le_total j N with hj | hj
    · exact finrank_inf_eq_sum_Ico hN hW hj
    · rw [le_bot_iff.1 ((hF hj).trans hN.le), inf_bot_eq, finrank_bot, Ico_eq_empty_of_le hj,
        sum_empty]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun W ↦ and_congr_right fun _ ↦ hiff W),
    natCard_submodule_finrank_inf_eq_prod hF (r := fun j ↦ ∑ i ∈ Ico j N, d i)
      (fun i j hij ↦ sum_le_sum_of_subset (Ico_subset_Ico_left hij)) (s := N) (by simp)]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [sum_eq_sum_Ico_succ_bot (mem_range.1 hj), Nat.add_sub_cancel]

end TauCeti
