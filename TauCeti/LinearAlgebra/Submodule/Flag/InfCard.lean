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

The count is used for the elementary abelian subgroups of a finite abelian `p`-group with a given
quotient type, where the flag is formed by the elements of the socle divisible by the powers of
`p`.

## Main results

* `TauCeti.natCard_submodule_finrank_inf_flag`: the subspaces with given dimensions of the
  intersections with the members of a flag.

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
  induction N generalizing F d with
  | zero =>
    have : Unique {W : Submodule K V // W ≤ F 0 ∧
        ∀ j < 0, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j} :=
      { default := ⟨⊥, bot_le, by simp⟩
        uniq W := Subtype.ext (le_bot_iff.1 (W.property.1.trans hN.le)) }
    rw [Nat.card_unique, prod_range_zero]
  | succ N ih =>
    have h10 : F 1 ≤ F 0 := hF zero_le_one
    have : FiniteDimensional K (F (0 + 1)) := finiteDimensional_of_le h10
    -- the possible intersections with `F 1`
    let Inf := {S : Submodule K V // S ≤ F (0 + 1) ∧
      ∀ j < N, finrank K ↥(S ⊓ F (j + 1)) = finrank K ↥(S ⊓ F (j + 1 + 1)) + d (j + 1)}
    have : Finite Inf := finite_subtype_of_le (F 0) fun _ h ↦ h.1.trans h10
    have := Fintype.ofFinite Inf
    have (S : Inf) : Finite {W : Submodule K V //
        W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + d 0} :=
      finite_subtype_of_le (F 0) fun _ h ↦ h.1
    have hinf (W : Submodule K V) (j : ℕ) : W ⊓ F 1 ⊓ F (j + 1) = W ⊓ F (j + 1) := by
      rw [inf_assoc, inf_eq_right.2 (hF (Nat.le_add_left 1 j))]
    let e : {W : Submodule K V // W ≤ F 0 ∧
          ∀ j < N + 1, finrank K ↥(W ⊓ F j) = finrank K ↥(W ⊓ F (j + 1)) + d j} ≃
        Σ S : Inf, {W : Submodule K V //
          W ≤ F 0 ∧ W ⊓ F 1 = S.val ∧ finrank K W = finrank K S.val + d 0} :=
      { toFun W := ⟨⟨W.val ⊓ F 1, inf_le_right, fun j hj ↦ by
            rw [hinf, hinf]
            exact W.property.2 (j + 1) (by omega)⟩, W.val, W.property.1, rfl, by
              have := W.property.2 0 N.succ_pos
              rwa [inf_eq_left.2 W.property.1] at this⟩
        invFun x := ⟨x.2.val, x.2.property.1, fun j hj ↦ by
          cases j with
          | zero => rw [inf_eq_left.2 x.2.property.1, x.2.property.2.1, x.2.property.2.2]
          | succ j =>
            have := x.1.property.2 j (by omega)
            rwa [← x.2.property.2.1, hinf, hinf] at this⟩
        left_inv W := rfl
        right_inv x := Sigma.subtype_ext (Subtype.ext x.2.property.2.1) rfl }
    have hdim (S : Inf) : finrank K S.val = ∑ i ∈ Ico (0 + 1) (N + 1), d i := by
      have := finrank_inf_eq_sum_Ico (F := fun j ↦ F (j + 1)) hN S.property.2 N.zero_le
      rw [inf_eq_left.2 S.property.1] at this
      rw [this, sum_Ico_add']
    rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun S _ ↦ by
      rw [natCard_submodule_inf_eq_finrank_eq S.property.1 h10, hdim], sum_const, card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul,
      ih (F := fun j ↦ F (j + 1)) (fun _ _ h ↦ hF (by omega)) hN fun j ↦ d (j + 1),
      prod_range_succ']
    simp only [sum_Ico_add' d]

end TauCeti
