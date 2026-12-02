/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Chain
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.RootString

/-!
# Root strings of G₂ configurations

In a finite crystallographic root pairing, suppose that the `α`-string through `β` ascends at
least three steps. Then `α` and `β` are a short and a long simple root of a subsystem of type
G₂. This file computes the Cartan integers of such a pair and the descending string lengths at
the pairs `(α, β)`, `(α, α + β)`, `(α, 2α + β)` and `(2α + β, α + β)`, which are `0`, `1`, `2`
and `2`. These lengths determine the absolute values `1`, `2`, `3`, `3` of the Chevalley structure
constants.

A second configuration consists of two roots `α` and `β` whose strings through each other both
ascend at least two steps. Then `β - α` is a root, and the `α`-string through it ascends at
least three steps.

All hypotheses concern the strings of the two given roots. The ambient root pairing may be
reducible or non-reduced, and its roots need not span.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4--6, Chapter VI, §1.3 and Plate IX.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic]

/-- A root string has at most four roots. Unlike
`RootPairing.chainBotCoeff_add_chainTopCoeff_le_three`, this does not assume that the root
pairing is reduced. -/
theorem chainBotCoeff_add_chainTopCoeff_le_three' (α β : ι) :
    P.chainBotCoeff α β + P.chainTopCoeff α β ≤ 3 := by
  by_cases h : LinearIndependent R ![P.root α, P.root β]
  swap; · simp [chainTopCoeff_of_not_linearIndependent, chainBotCoeff_of_not_linearIndependent, h]
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hli : LinearIndependent R ![P.root α, P.root (P.chainTopIdx α β)] := by
    rwa [P.root_chainTopIdx, add_comm (P.root β), ← natCast_zsmul,
      LinearIndependent.pair_add_smul_right_iff]
  have hw := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  have hsum := P.chainBotCoeff_add_chainTopCoeff_eq_pairingIn_chainTopIdx h
  have hp := P.pairingIn_pairingIn_mem_set_of_isCrystallographic α (P.chainTopIdx α β)
  simp only [coxeterWeightIn] at hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨h₁, h₂⟩ := h <;> rw [h₁, h₂] at hw <;> norm_num at hw <;> omega

variable {P} {α β γ δ ε : ι}

/-- Two roots joined by a nontrivial ascending root string are linearly independent. -/
theorem linearIndependent_of_chainTopCoeff_ne_zero (h : P.chainTopCoeff α β ≠ 0) :
    LinearIndependent R ![P.root α, P.root β] :=
  not_imp_comm.mp P.chainTopCoeff_of_not_linearIndependent h

section TripleString

/-- The roots `β, α + β, 2α + β, 3α + β` make the `α`-string through `β` ascend at least
three steps. -/
theorem three_le_chainTopCoeff_of_root_eq_add (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root α + P.root δ) :
    3 ≤ P.chainTopCoeff α β :=
  (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff
    (P.linearIndependent_of_root_eq_add_of_root_eq_add hγ hδ)).mp
    ⟨ε, by rw [hε, hδ, hγ]; module⟩

/-- A string ascending at least three steps from `β` starts at `β`. -/
theorem chainBotCoeff_eq_zero_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β) :
    P.chainBotCoeff α β = 0 := by
  have := P.chainBotCoeff_add_chainTopCoeff_le_three' α β
  omega

/-- A string ascending at least three steps ascends exactly three steps. -/
theorem chainTopCoeff_eq_three_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β) :
    P.chainTopCoeff α β = 3 := by
  have := P.chainBotCoeff_add_chainTopCoeff_le_three' α β
  omega

/-- If the `α`-string through `β` ascends at least three steps, the Cartan integer of the long
root `β` at the short root `α` is `-3`. -/
theorem pairingIn_eq_neg_three_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β) :
    P.pairingIn ℤ β α = -3 := by
  rw [← P.chainBotCoeff_sub_chainTopCoeff (linearIndependent_of_chainTopCoeff_ne_zero (by omega)),
    chainBotCoeff_eq_zero_of_three_le_chainTopCoeff h,
    chainTopCoeff_eq_three_of_three_le_chainTopCoeff h]
  norm_num

/-- If the `α`-string through `β` ascends at least three steps, the Cartan integer of the short
root `α` at the long root `β` is `-1`. -/
theorem pairingIn_eq_neg_one_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β) :
    P.pairingIn ℤ α β = -1 := by
  have hp := P.pairingIn_pairingIn_mem_set_of_isCrystallographic β α
  have := pairingIn_eq_neg_three_of_three_le_chainTopCoeff h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  omega

/-- If the `α`-string through `β` ascends at least three steps, the sum `3α + 2β` of the roots
`δ = 2α + β` and `γ = α + β` is a root. -/
theorem root_add_root_mem_range_root_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ) :
    P.root δ + P.root γ ∈ Set.range P.root := by
  obtain ⟨ε, hε⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff
    (linearIndependent_of_chainTopCoeff_ne_zero (by omega))).mpr h
  have hp : P.pairing α β = -1 := by
    rw [← P.algebraMap_pairingIn ℤ, pairingIn_eq_neg_one_of_three_le_chainTopCoeff h]
    simp
  refine ⟨P.reflectionPerm β ε, ?_⟩
  rw [P.root_reflectionPerm, hε, map_add, map_nsmul, P.reflection_apply_self,
    P.reflection_apply_root, hp, hδ, hγ]
  module

/-- At the sum root `γ = α + β` of a string ascending at least three steps from `β`, the
`α`-string descends one step. -/
theorem chainBotCoeff_eq_one_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) : P.chainBotCoeff α γ = 1 := by
  rw [P.chainBotCoeff_of_add (linearIndependent_of_chainTopCoeff_ne_zero (by omega))
    (hγ.trans (add_comm _ _)), chainBotCoeff_eq_zero_of_three_le_chainTopCoeff h]

/-- At the root `δ = 2α + β` of a string ascending at least three steps from `β`, the
`α`-string descends two steps. -/
theorem chainBotCoeff_eq_two_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ) :
    P.chainBotCoeff α δ = 2 := by
  have hαβ := linearIndependent_of_chainTopCoeff_ne_zero (P := P) (α := α) (β := β) (by omega)
  have hli : LinearIndependent R ![P.root α, P.root γ] := by simpa [hγ] using hαβ
  rw [P.chainBotCoeff_of_add hli (hδ.trans (add_comm _ _)),
    chainBotCoeff_eq_one_of_three_le_chainTopCoeff h hγ]

/-- In a string ascending at least three steps from `β`, the string through `γ = α + β` in the
direction of `δ = 2α + β` descends two steps, to `-(3α + β)`. -/
theorem chainBotCoeff_eq_two_of_three_le_chainTopCoeff' (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ) :
    P.chainBotCoeff δ γ = 2 := by
  have hαβ := linearIndependent_of_chainTopCoeff_ne_zero (P := P) (α := α) (β := β) (by omega)
  have hli : LinearIndependent R ![P.root δ, P.root γ] := by simpa [hδ, hγ] using hαβ
  obtain ⟨ε, hε⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hαβ).mpr h
  have hbot : 2 ≤ P.chainBotCoeff δ γ :=
    (P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli).mp
      ⟨P.reflectionPerm ε ε, by
        rw [P.root_reflectionPerm, P.reflection_apply_self, hε, hδ, hγ]
        module⟩
  have htop : 1 ≤ P.chainTopCoeff δ γ :=
    (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).mp (by
      simpa only [one_smul, add_comm] using
        root_add_root_mem_range_root_of_three_le_chainTopCoeff h hγ hδ)
  have := P.chainBotCoeff_add_chainTopCoeff_le_three' δ γ
  omega

end TripleString

section ShortPair

/-- If the strings of two roots through each other both ascend at least two steps, the
difference of the roots is a root. In type G₂ these are two short roots with a short sum. -/
theorem root_sub_root_mem_range_root_of_two_le_chainTopCoeff (h : 2 ≤ P.chainTopCoeff α β)
    (h' : 2 ≤ P.chainTopCoeff β α) : P.root β - P.root α ∈ Set.range P.root := by
  by_contra hnot
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hli := linearIndependent_of_chainTopCoeff_ne_zero (P := P) (α := α) (β := β) (by omega)
  have hbot : P.chainBotCoeff α β = 0 := P.chainBotCoeff_eq_zero_iff.mpr (.inr hnot)
  have hbot' : P.chainBotCoeff β α = 0 := P.chainBotCoeff_eq_zero_comm.mp hbot
  have hp := P.chainBotCoeff_sub_chainTopCoeff hli
  have hp' := P.chainBotCoeff_sub_chainTopCoeff (LinearIndependent.pair_symm_iff.mp hli)
  have hw := (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  have hset := P.pairingIn_pairingIn_mem_set_of_isCrystallographic α β
  simp only [coxeterWeightIn] at hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hset
  have hne : ¬(P.pairingIn ℤ α β = -2 ∧ P.pairingIn ℤ β α = -2) := by
    rintro ⟨h₁, h₂⟩
    norm_num [h₁, h₂] at hw
  omega

/-- If the `α`-string through `β = α + η` ascends at least two steps, the `α`-string through
`η` ascends at least three steps. -/
theorem three_le_chainTopCoeff_of_two_le_chainTopCoeff {η : ι} (h : 2 ≤ P.chainTopCoeff α β)
    (hβ : P.root β = P.root α + P.root η) : 3 ≤ P.chainTopCoeff α η := by
  have hαβ := linearIndependent_of_chainTopCoeff_ne_zero (P := P) (α := α) (β := β) (by omega)
  have hli : LinearIndependent R ![P.root α, P.root η] := by simpa [hβ] using hαβ
  rw [P.chainTopCoeff_of_add hli (hβ.trans (add_comm _ _))]
  omega

end ShortPair

end RootPairing
