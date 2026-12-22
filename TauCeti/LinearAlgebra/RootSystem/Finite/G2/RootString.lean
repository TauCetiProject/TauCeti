/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import TauCeti.LinearAlgebra.RootSystem.Chain
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain

/-!
# Local root strings of type G₂

Let `α` and `β` be roots of a finite crystallographic root pairing. If the `α`-string through
`β` has ascending length at least three, then `α` and `β` generate a root system of type G₂,
with `α` short and `β` long. This file determines the roots in the integral span of `α` and `β`
and the descending string lengths needed for the Chevalley commutator relations. The ambient
root pairing may be reducible or non-reduced, and its roots need not span.

## Main results

* `RootPairing.smul_add_smul_mem_range_root_iff_of_pairingIn_eq_neg_three`: if `⟨β, α^∨⟩ = -3`,
  an integral combination `aα + bβ` is a root exactly when `(a, b)` occurs in Mathlib's table
  `RootPairing.EmbeddedG2.allCoeffs`.
* `RootPairing.chainBotCoeff_of_three_le_chainTopCoeff`: the descending string lengths of the
  four pairs with a bracket in the short–long configuration.
* `RootPairing.root_add_root_mem_range_root_of_three_le_chainTopCoeff`: in that configuration
  `3α + 2β` is a root.
* `RootPairing.root_add_root_notMem_range_root_and_ne_zero_of_triple_chain`: the seven
  root sums of that configuration which are neither roots nor zero.
* `RootPairing.root_sub_mem_range_root_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap`
  and `RootPairing.chainBotCoeff_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap`: if the
  strings through `α` and `β` in each other's direction both have ascending coefficient at least
  two, then `β - α` is a root, so the pair extends backwards to the short–long configuration; the
  resulting descending string lengths.
* `RootPairing.chainBotCoeff_add_chainTopCoeff_le_two_of_root_add_root_notMem_range_root`: a double
  chain outside these two configurations lies in a string of at most three roots.
* `RootPairing.root_add_root_notMem_range_root_and_ne_zero_of_g2_short_pair`: if `α + β`, `2α + β`
  and `α + 2β` are roots, the seven root sums of that configuration which are neither roots nor
  zero.
* `RootPairing.EmbeddedG2.twoShortAddLongRoot_eq_shortRoot_add` and its two companions: the
  successive root sums among the distinguished roots of an embedded G₂.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plate IX.
* R. W. Carter, *Simple Groups of Lie Type*, §4.1 and §5.2.
* Tau Ceti pull request [#47453](https://github.com/TauCetiProject/TauCeti/pull/47453), from
  which the statements of the membership criterion and of the backward extension of a short pair
  are adapted, here without reducedness or Mathlib's `EmbeddedG2`.
-/

public section

open Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] {α β γ δ ε ζ : ι}

/-- Three successive positive steps in a root string give ascending coefficient at least three. -/
theorem three_le_chainTopCoeff_of_root_eq_add (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root α + P.root δ) :
    3 ≤ P.chainTopCoeff α β :=
  (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff
    (P.linearIndependent_of_root_eq_add_of_root_eq_add hγ hδ)).mp
      ⟨ε, by rw [hε, hδ, hγ]; abel⟩

variable {P}

/-- A root string of ascending coefficient at least three has Cartan integer `-3`. -/
theorem pairingIn_eq_neg_three_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β) :
    P.pairingIn ℤ β α = -3 := by
  have hp := P.chainBotCoeff_sub_chainTopCoeff
    (linearIndependent_of_chainTopCoeff_ne_zero (Nat.ne_zero_of_lt h))
  have hlen := P.chainBotCoeff_add_chainTopCoeff_le_three_of_isCrystallographic α β
  omega

/-- If `⟨β, α^∨⟩ = -3` then `⟨α, β^∨⟩ = -1`. -/
theorem pairingIn_eq_neg_one_of_pairingIn_swap_eq_neg_three (h : P.pairingIn ℤ β α = -3) :
    P.pairingIn ℤ α β = -1 := by
  have := P.pairingIn_pairingIn_mem_set_of_isCrystallographic β α
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at this
  omega

/-- The `α`-string through `β` has at least three ascending steps exactly when
`⟨β, α^∨⟩ = -3`. -/
theorem three_le_chainTopCoeff_iff_pairingIn_eq_neg_three :
    3 ≤ P.chainTopCoeff α β ↔ P.pairingIn ℤ β α = -3 := by
  refine ⟨pairingIn_eq_neg_three_of_three_le_chainTopCoeff, fun h ↦ ?_⟩
  have hswap := pairingIn_eq_neg_one_of_pairingIn_swap_eq_neg_three h
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hli : LinearIndependent R ![P.root α, P.root β] := by
    rw [P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ]
    norm_num [coxeterWeightIn, h, hswap]
  have hp := P.chainBotCoeff_sub_chainTopCoeff hli
  omega

private theorem mem_allCoeffs_of_root_eq (h : P.pairingIn ℤ β α = -3) {a b : ℤ} {k : ι}
    (hk : P.root k = a • P.root α + b • P.root β) : ![a, b] ∈ EmbeddedG2.allCoeffs := by
  have h' := pairingIn_eq_neg_one_of_pairingIn_swap_eq_neg_three h
  have hα := pairingIn_eq_add_of_root_eq_smul_add_smul (S := ℤ) (j := α) hk
  have hβ := pairingIn_eq_add_of_root_eq_smul_add_smul (S := ℤ) (j := β) hk
  have hself := pairingIn_eq_add_of_root_eq_smul_add_smul (S := ℤ) (j := k) hk
  simp only [pairingIn_same, h, h', smul_eq_mul] at hα hβ hself
  -- The squared lengths relate the Cartan integers of `k` with the two given roots.
  have : Fintype ι := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  have hlen := B.pairingIn_mul_eq_pairingIn_mul_swap α β
  have hlenα := B.pairingIn_mul_eq_pairingIn_mul_swap α k
  have hlenβ := B.pairingIn_mul_eq_pairingIn_mul_swap β k
  have hpos := B.rootLength_pos α
  rw [h, h'] at hlen
  have hab : a = 2 * P.pairingIn ℤ k α + 3 * P.pairingIn ℤ k β ∧
      b = P.pairingIn ℤ k α + 2 * P.pairingIn ℤ k β := by omega
  -- Eliminating the two root lengths leaves a relation between Cartan integers only.
  have hcross : P.pairingIn ℤ k α * P.pairingIn ℤ β k =
      3 * (P.pairingIn ℤ k β * P.pairingIn ℤ α k) := by
    refine mul_left_cancel₀ hpos.ne' ?_
    linear_combination P.pairingIn ℤ β k * hlenα - P.pairingIn ℤ α k * hlenβ +
      P.pairingIn ℤ α k * P.pairingIn ℤ k β * hlen
  rw [hab.1, hab.2] at hself ⊢
  -- Check the two remaining relations over the finite table of Cartan integers.
  refine (?_ : ∀ p : ℤ × ℤ, p ∈ _ → ∀ q : ℤ × ℤ, q ∈ _ →
      2 = (2 * p.1 + 3 * q.1) * p.2 + (p.1 + 2 * q.1) * q.2 → p.1 * q.2 = 3 * (q.1 * p.2) →
        ![2 * p.1 + 3 * q.1, p.1 + 2 * q.1] ∈ EmbeddedG2.allCoeffs)
    _ (P.pairingIn_pairingIn_mem_set_of_isCrystallographic k α)
    _ (P.pairingIn_pairingIn_mem_set_of_isCrystallographic k β) hself hcross
  simp only [forall_mem_insert, mem_singleton_iff, forall_eq]
  and_intros <;> decide

/-- If `⟨β, α^∨⟩ = -3`, the roots in the integral span of `α` and `β` are exactly the twelve
combinations in the G₂ table. No irreducibility, reducedness or spanning is needed. -/
theorem smul_add_smul_mem_range_root_iff_of_pairingIn_eq_neg_three
    (h : P.pairingIn ℤ β α = -3) (a b : ℤ) :
    a • P.root α + b • P.root β ∈ range P.root ↔ ![a, b] ∈ EmbeddedG2.allCoeffs := by
  refine ⟨fun ⟨k, hk⟩ ↦ mem_allCoeffs_of_root_eq h hk, fun hab ↦ ?_⟩
  have h' := pairingIn_eq_neg_one_of_pairingIn_swap_eq_neg_three h
  have hneg (x y : ℤ) (hx : x • P.root α + y • P.root β ∈ range P.root) :
      (-x) • P.root α + (-y) • P.root β ∈ range P.root := by
    rw [← P.neg_mem_range_root_iff]
    convert hx using 1
    module
  -- The two reflections act on the coefficients by integral formulas.
  have hα (x y : ℤ) (hx : x • P.root α + y • P.root β ∈ range P.root) :
      (3 * y - x) • P.root α + y • P.root β ∈ range P.root := by
    obtain ⟨k, hk⟩ := hx
    have hp := pairingIn_eq_add_of_root_eq_smul_add_smul (S := ℤ) (j := α) hk
    refine ⟨P.reflectionPerm α k, ?_⟩
    rw [root_reflectionPerm, P.reflection_apply_root' ℤ, hp, h, hk]
    simp only [pairingIn_same, smul_eq_mul]
    module
  have hβ (x y : ℤ) (hx : x • P.root α + y • P.root β ∈ range P.root) :
      x • P.root α + (x - y) • P.root β ∈ range P.root := by
    obtain ⟨k, hk⟩ := hx
    have hp := pairingIn_eq_add_of_root_eq_smul_add_smul (S := ℤ) (j := β) hk
    refine ⟨P.reflectionPerm β k, ?_⟩
    rw [root_reflectionPerm, P.reflection_apply_root' ℤ, hp, h', hk]
    simp only [pairingIn_same, smul_eq_mul]
    module
  have h10 : (1 : ℤ) • P.root α + (0 : ℤ) • P.root β ∈ range P.root := ⟨α, by simp⟩
  have h01 : (0 : ℤ) • P.root α + (1 : ℤ) • P.root β ∈ range P.root := ⟨β, by simp⟩
  have h11 := hβ 1 0 h10
  have h21 := hα 1 1 h11
  have h31 := hα 0 1 h01
  have h32 := hβ 3 1 h31
  have n10 := hneg 1 0 h10
  have n01 := hneg 0 1 h01
  have n11 := hneg 1 1 h11
  have n21 := hneg 2 1 h21
  have n31 := hneg 3 1 h31
  have n32 := hneg 3 2 h32
  -- Each tabulated pair of coefficients is one of the twelve above.
  refine (?_ : ∀ v ∈ EmbeddedG2.allCoeffs, v 0 • P.root α + v 1 • P.root β ∈ range P.root) _ hab
  simp only [EmbeddedG2.allCoeffs, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, Matrix.cons_val_zero, Matrix.cons_val_one]
  and_intros <;> assumption

/-- Descending string lengths for `(α, β)`, `(α, α + β)`, `(α, 2α + β)` and `(2α + β, α + β)`,
when the `α`-string through `β` has ascending coefficient at least three. -/
theorem chainBotCoeff_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ) :
    P.chainBotCoeff α β = 0 ∧ P.chainBotCoeff α γ = 1 ∧ P.chainBotCoeff α δ = 2 ∧
      P.chainBotCoeff δ γ = 2 := by
  have hli := linearIndependent_of_chainTopCoeff_ne_zero (Nat.ne_zero_of_lt h)
  have hlen := P.chainBotCoeff_add_chainTopCoeff_le_three_of_isCrystallographic α β
  have hαγ := P.chainBotCoeff_of_add hli (hγ.trans (add_comm _ _))
  have hliγ : LinearIndependent R ![P.root α, P.root γ] := by
    simpa only [hγ, one_smul, add_comm] using
      (LinearIndependent.pair_add_smul_right_iff (c := (1 : R))).mpr hli
  have hαδ := P.chainBotCoeff_of_add hliγ (hδ.trans (add_comm _ _))
  have hliδ : LinearIndependent R ![P.root δ, P.root γ] := by
    simpa only [hδ, one_smul] using
      (LinearIndependent.pair_add_smul_left_iff (b := (1 : R))).mpr hliγ
  have hiff (n : ℕ) : n ≤ P.chainBotCoeff δ γ ↔
      ![1 - 2 * (n : ℤ), 1 - (n : ℤ)] ∈ EmbeddedG2.allCoeffs := by
    rw [← P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hliδ,
      ← smul_add_smul_mem_range_root_iff_of_pairingIn_eq_neg_three
        (pairingIn_eq_neg_three_of_three_le_chainTopCoeff h)]
    congr! 1
    rw [hδ, hγ]
    module
  have htwo := (hiff 2).mpr (by decide)
  have hthree := (hiff 3).not.mpr (by decide)
  omega

/-- If the `α`-string through `β` has ascending coefficient at least three, then
`3α + 2β = (2α + β) + (α + β)` is a root. -/
theorem root_add_root_mem_range_root_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ) :
    P.root δ + P.root γ ∈ range P.root := by
  convert (smul_add_smul_mem_range_root_iff_of_pairingIn_eq_neg_three
    (pairingIn_eq_neg_three_of_three_le_chainTopCoeff h) 3 2).mpr (by decide) using 1
  rw [hδ, hγ]
  module

/-- The seven sums `4α + β`, `4α + 2β`, `α + 2β`, `5α + 2β`, `4α + 3β`, `5α + 3β` and `6α + 3β` of
two positive roots in the short–long G₂ configuration are neither roots nor zero. -/
theorem root_add_root_notMem_range_root_and_ne_zero_of_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) :
    (P.root α + P.root ε ∉ range P.root ∧ P.root α + P.root ε ≠ 0) ∧
      (P.root α + P.root ζ ∉ range P.root ∧ P.root α + P.root ζ ≠ 0) ∧
      (P.root β + P.root γ ∉ range P.root ∧ P.root β + P.root γ ≠ 0) ∧
      (P.root δ + P.root ε ∉ range P.root ∧ P.root δ + P.root ε ≠ 0) ∧
      (P.root γ + P.root ζ ∉ range P.root ∧ P.root γ + P.root ζ ≠ 0) ∧
      (P.root δ + P.root ζ ∉ range P.root ∧ P.root δ + P.root ζ ≠ 0) ∧
      (P.root ε + P.root ζ ∉ range P.root ∧ P.root ε + P.root ζ ≠ 0) := by
  have h := P.three_le_chainTopCoeff_of_root_eq_add hγ hδ hε
  have hli := (linearIndependent_of_chainTopCoeff_ne_zero
    (Nat.ne_zero_of_lt h)).restrict_scalars' ℤ
  have key (a b : ℤ) (hab : ![a, b] ∉ EmbeddedG2.allCoeffs) (ha : a ≠ 0) :
      a • P.root α + b • P.root β ∉ range P.root ∧ a • P.root α + b • P.root β ≠ 0 := by
    rw [smul_add_smul_mem_range_root_iff_of_pairingIn_eq_neg_three
      (pairingIn_eq_neg_three_of_three_le_chainTopCoeff h)]
    exact ⟨hab, fun h0 ↦ ha (LinearIndependent.pair_iff.mp hli a b h0).1⟩
  have hαε : P.root α + P.root ε = (4 : ℤ) • P.root α + (1 : ℤ) • P.root β := by
    rw [hε, hδ, hγ]; module
  have hαζ : P.root α + P.root ζ = (4 : ℤ) • P.root α + (2 : ℤ) • P.root β := by
    rw [hζ, hδ, hγ]; module
  have hβγ : P.root β + P.root γ = (1 : ℤ) • P.root α + (2 : ℤ) • P.root β := by
    rw [hγ]; module
  have hδε : P.root δ + P.root ε = (5 : ℤ) • P.root α + (2 : ℤ) • P.root β := by
    rw [hε, hδ, hγ]; module
  have hγζ : P.root γ + P.root ζ = (4 : ℤ) • P.root α + (3 : ℤ) • P.root β := by
    rw [hζ, hδ, hγ]; module
  have hδζ : P.root δ + P.root ζ = (5 : ℤ) • P.root α + (3 : ℤ) • P.root β := by
    rw [hζ, hδ, hγ]; module
  have hεζ : P.root ε + P.root ζ = (6 : ℤ) • P.root α + (3 : ℤ) • P.root β := by
    rw [hε, hζ, hδ, hγ]; module
  rw [hαε, hαζ, hβγ, hδε, hγζ, hδζ, hεζ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact key _ _ (by decide) (by decide)

/-- If both strings through `α` and `β` have ascending coefficient at least two, then `β - α`
is a root. In this case `α` and `β` are short roots of a G₂ with short sum. -/
theorem root_sub_mem_range_root_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap
    (h : 2 ≤ P.chainTopCoeff α β) (h' : 2 ≤ P.chainTopCoeff β α) :
    P.root β - P.root α ∈ range P.root := by
  have hli := linearIndependent_of_chainTopCoeff_ne_zero (Nat.ne_zero_of_lt h)
  by_contra hnot
  have hbot : P.chainBotCoeff α β = 0 := P.chainBotCoeff_eq_zero_iff.mpr (.inr hnot)
  have hbot' : P.chainBotCoeff β α = 0 := P.chainBotCoeff_eq_zero_comm.mp hbot
  have hp := P.chainBotCoeff_sub_chainTopCoeff hli
  have hp' := P.chainBotCoeff_sub_chainTopCoeff (LinearIndependent.pair_symm_iff.mp hli)
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hw := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  have hpair := P.pairingIn_pairingIn_mem_set_of_isCrystallographic α β
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hpair
  have hneg : P.pairingIn ℤ α β = -2 ∧ P.pairingIn ℤ β α = -2 := by omega
  exact hw (by rw [coxeterWeightIn, hneg.1, hneg.2]; norm_num)

/-- A double chain `β, α + β, 2α + β` such that neither `3α + β` nor `α + 2β` is a root has
at most three roots in its whole string: its descending and ascending coefficients sum to at most
two. The two exclusions rule out the two positions of the chain in a string of type G₂. -/
theorem chainBotCoeff_add_chainTopCoeff_le_two_of_root_add_root_notMem_range_root
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hαδ : P.root α + P.root δ ∉ range P.root) (hβγ : P.root β + P.root γ ∉ range P.root) :
    P.chainBotCoeff α β + P.chainTopCoeff α β ≤ 2 := by
  have hli := P.linearIndependent_of_root_eq_add_of_root_eq_add hγ hδ
  have htop : ¬ 3 ≤ P.chainTopCoeff α β := by
    rw [← P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli]
    convert hαδ using 2
    rw [hδ, hγ]
    module
  have hbot : P.chainBotCoeff α β = 0 := by
    refine P.chainBotCoeff_eq_zero_iff.mpr (.inr ?_)
    rintro ⟨η, hη⟩
    have hβ : P.root β = P.root α + P.root η := by rw [hη]; abel
    exact hβγ (add_comm (P.root γ) _ ▸ root_add_root_mem_range_root_of_three_le_chainTopCoeff
      (P.three_le_chainTopCoeff_of_root_eq_add hβ hγ hδ) hβ hγ)
  omega

/-- Descending string lengths for `(α, β)`, `(α, α + β)` and `(α + β, β)`, when both strings
through `α` and `β` have ascending coefficient at least two. -/
theorem chainBotCoeff_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap
    (h : 2 ≤ P.chainTopCoeff α β) (h' : 2 ≤ P.chainTopCoeff β α)
    (hγ : P.root γ = P.root α + P.root β) :
    P.chainBotCoeff α β = 1 ∧ P.chainBotCoeff α γ = 2 ∧ P.chainBotCoeff γ β = 2 := by
  have hli := linearIndependent_of_chainTopCoeff_ne_zero (Nat.ne_zero_of_lt h)
  obtain ⟨η, hη⟩ :=
    root_sub_mem_range_root_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap h h'
  have hβ : P.root β = P.root α + P.root η := by rw [hη]; abel
  exact (chainBotCoeff_of_three_le_chainTopCoeff
    (by have := P.chainTopCoeff_of_sub hli hη; omega) hβ hγ).2

/-- If `α + β`, `2α + β` and `α + 2β` are roots, the seven sums of two of `α`, `β` and these
three roots which lie at `3α + β`, `2α + 2β` (twice), `α + 3β`, `3α + 2β`, `2α + 3β` and `3α + 3β`
are neither roots nor zero. -/
theorem root_add_root_notMem_range_root_and_ne_zero_of_g2_short_pair
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) :
    (P.root α + P.root δ ∉ range P.root ∧ P.root α + P.root δ ≠ 0) ∧
      (P.root α + P.root ε ∉ range P.root ∧ P.root α + P.root ε ≠ 0) ∧
      (P.root β + P.root δ ∉ range P.root ∧ P.root β + P.root δ ≠ 0) ∧
      (P.root β + P.root ε ∉ range P.root ∧ P.root β + P.root ε ≠ 0) ∧
      (P.root γ + P.root δ ∉ range P.root ∧ P.root γ + P.root δ ≠ 0) ∧
      (P.root γ + P.root ε ∉ range P.root ∧ P.root γ + P.root ε ≠ 0) ∧
      (P.root δ + P.root ε ∉ range P.root ∧ P.root δ + P.root ε ≠ 0) := by
  -- Extend the short pair backwards to the triple strings starting at `β - α` and at `α - β`.
  have hγ' := hγ.trans (add_comm _ _)
  have hδ' := hδ.trans (add_comm _ _)
  have hε' := hε.trans (add_comm _ _)
  have h := P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add hγ hδ
  have h' := P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add hγ' hε'
  obtain ⟨η, hη⟩ :=
    root_sub_mem_range_root_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap h h'
  obtain ⟨θ, hθ⟩ :=
    root_sub_mem_range_root_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap h' h
  obtain ⟨hαδ, hαε, -, hγδ, hβε, hγε, hδε⟩ :=
    root_add_root_notMem_range_root_and_ne_zero_of_triple_chain
      (by rw [hη]; abel : P.root β = P.root α + P.root η) hγ hδ hε
  obtain ⟨-, hβδ, -⟩ := root_add_root_notMem_range_root_and_ne_zero_of_triple_chain
    (by rw [hθ]; abel : P.root α = P.root β + P.root θ) hγ' hε' hδ'
  exact ⟨hαδ, hαε, hβδ, hβε, hγδ, hγε, hδε⟩

end RootPairing

namespace RootPairing.EmbeddedG2

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.EmbeddedG2]

/-- `2α + β` is the sum of `α` and `α + β`. -/
theorem twoShortAddLongRoot_eq_shortRoot_add :
    twoShortAddLongRoot P = shortRoot P + shortAddLongRoot P := by
  rw [twoShortAddLongRoot_eq, shortAddLongRoot_eq]
  module

/-- `3α + β` is the sum of `α` and `2α + β`. -/
theorem threeShortAddLongRoot_eq_shortRoot_add :
    threeShortAddLongRoot P = shortRoot P + twoShortAddLongRoot P := by
  rw [threeShortAddLongRoot_eq, twoShortAddLongRoot_eq]
  module

/-- `3α + 2β` is the sum of `2α + β` and `α + β`. -/
theorem threeShortAddTwoLongRoot_eq_twoShortAddLongRoot_add :
    threeShortAddTwoLongRoot P = twoShortAddLongRoot P + shortAddLongRoot P := by
  rw [threeShortAddTwoLongRoot_eq, twoShortAddLongRoot_eq, shortAddLongRoot_eq]
  module

end RootPairing.EmbeddedG2
