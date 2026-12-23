/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant

/-!
# Structure constants of the pinned Chevalley system in characteristic two

The structure constants `N_{α,β}` of the pinned Chevalley system are `±(r + 1)` when `α + β` is
a root, where `r` is the largest integer with `β - r α` a root
(`TauCeti.DynkinType.structureConstant_eq_natCast_or_eq_neg_natCast`), and `0` otherwise. Their
images in a ring of characteristic two therefore depend only on the parity of `r + 1`, and
the signs disappear. This file records the three values that occur in the Chevalley commutator
formula outside type `G₂`: the one-factor coefficient `N_{α,β}` is `1` when `α + β` is a root and
`r = 0`, it is `0` for two orthogonal roots, and the second coefficient `N_{α,β} N_{α,α+β} / 2` of a
root string `β, α + β, 2α + β` is `1`.

These are the values through which an endomorphism of a Chevalley group in characteristic two,
such as the exceptional isogeny of type `B₂`, is checked against Steinberg's relations.

## Main results

* `TauCeti.DynkinType.intCast_structureConstant_eq_one_of_chainBotCoeff_eq_zero`
* `TauCeti.DynkinType.intCast_structureConstant_eq_zero_of_pairingIn_eq_zero`
* `TauCeti.DynkinType.intCast_structureConstant_mul_structureConstant_div_two_eq_one`

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 1, Theorem 1, and Chapter 3, Lemma 15.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} {ht : t.Valid} {A : Type*} [AddGroupWithOne A] [CharP A 2]
  {α β γ δ : Fin t.numRoots}

/-- In characteristic two, a structure constant `N_{α,β} = ±(r + 1)` with `r = 0` is `1`. -/
theorem intCast_structureConstant_eq_one_of_chainBotCoeff_eq_zero
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∈
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hbot : (t.simplyConnectedRootDatum ht).chainBotCoeff α β = 0) :
    ((t.structureConstant ht α β : ℤ) : A) = 1 := by
  rcases structureConstant_eq_natCast_or_eq_neg_natCast h with h' | h' <;>
    simp [h', hbot, CharTwo.neg_one_eq_one]

/-- In characteristic two, the structure constant of two orthogonal roots vanishes: it is `±2` when
their sum is a root and `0` otherwise. -/
theorem intCast_structureConstant_eq_zero_of_pairingIn_eq_zero
    (horth : (t.simplyConnectedRootDatum ht).pairingIn ℤ β α = 0) :
    ((t.structureConstant ht α β : ℤ) : A) = 0 := by
  by_cases h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∈
      Set.range (t.simplyConnectedRootDatum ht).root
  · rcases structureConstant_eq_two_or_neg_two_of_pairingIn_eq_zero h horth with h' | h' <;>
      simp [h', CharTwo.two_eq_zero]
  · simp [structureConstant_eq_zero h]

/-- In characteristic two, the coefficient `N_{α,β} N_{α,γ} / 2` of the two-factor commutator
formula is `1` when `γ = α + β` and `δ = α + γ` are roots. With `r` the largest integer such that
`β - r α` is a root, the coefficient is `±(r + 1)(r + 2) / 2`, and `r ≤ 1` because a root string
has at most four roots, so it is `±1` or `±3`. -/
theorem intCast_structureConstant_mul_structureConstant_div_two_eq_one
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ) :
    ((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) = 1 := by
  have := t.isReduced_simplyConnectedRootDatum ht
  have hli := (t.simplyConnectedRootDatum ht).linearIndependent_of_add_mem_range_root' ⟨γ, hγ⟩
  have hnext := (t.simplyConnectedRootDatum ht).chainBotCoeff_of_add hli (hγ.trans (add_comm _ _))
  -- `β + 2α` is a root, so the string goes at least two steps up from `β`, and at most one down.
  have htop : 2 ≤ (t.simplyConnectedRootDatum ht).chainTopCoeff α β :=
    (RootPairing.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).1
      ⟨δ, by rw [hδ, hγ, two_smul]; abel⟩
  have hle := (t.simplyConnectedRootDatum ht).chainBotCoeff_add_chainTopCoeff_le_three (i := α)
    (j := β)
  have hr : (t.simplyConnectedRootDatum ht).chainBotCoeff α β = 0 ∨
      (t.simplyConnectedRootDatum ht).chainBotCoeff α β = 1 := by omega
  have h₂ := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨δ, hδ⟩
  rw [hnext] at h₂
  have h₃ : (3 : A) = 1 := by
    rw [show (3 : A) = 1 + 2 by norm_num, CharTwo.two_eq_zero, add_zero]
  rcases structureConstant_eq_natCast_or_eq_neg_natCast ⟨γ, hγ⟩ with h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ <;> rcases hr with hr | hr <;>
    simp [h₁, h₂, hr, CharTwo.neg_one_eq_one, h₃]

end TauCeti.DynkinType
