/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.RootSystem.Height

/-!
# Root strings between roots in one orbit of a based automorphism

Let `b` be a base of a root pairing `P` and let `σ : P.Aut` be an automorphism permuting the simple
roots of `b`. Then `σ` preserves the height relative to `b`, so two roots `α` and `β` on one cycle
of `σ` have the same height. This file draws the consequences for the root string through such a
pair:

* `α - β` is never a root and `α + β` is never zero, because either would have height zero or
  force the common height to vanish;
* consequently the `α`-string through `β` starts at `β`, its length is `-⟨β, α^∨⟩`, and the
  Cartan integers of two distinct roots of one orbit are nonpositive;
* for `α ≠ β` the sum `α + β` is a root exactly when `α` and `β` are not orthogonal.

The last statement is the dichotomy behind the twisted root groups of the graph-twisted groups of
Lie type. When the roots of an orbit are pairwise orthogonal, no sum of two of them is a root, the
corresponding root subgroups commute, and the orbit is one class of the twisted root system. This
is the case for every based automorphism of a simply laced root system whose simple orbits are
pairwise orthogonal (Stembridge's Claim 4, `RootPairing.pairwise_isOrthogonal_orbitIndices`), which
gives `RootPairing.root_add_root_notMem_range_root_of_sameCycle_of_isSimplyLaced`. Otherwise an
orbit `{α, σ α}` with `α + σ α` a root occurs, which happens only for the chain reversal of type
`A₂ₙ` (`RootPairing.simpleOrbit_pairing_eq_zero_or_typeA_even`).

## Main results

* `RootPairing.Base.height_eq_of_sameCycle`: roots on one cycle have the same height.
* `RootPairing.root_sub_root_notMem_range_root_of_sameCycle`,
  `RootPairing.root_add_root_ne_zero_of_sameCycle`: the difference of two roots on one cycle is not
  a root and their sum is not zero.
* `RootPairing.chainBotCoeff_eq_zero_of_sameCycle`,
  `RootPairing.chainTopCoeff_eq_neg_pairingIn_of_sameCycle`: the root string through two roots on
  one cycle.
* `RootPairing.root_add_root_mem_range_root_iff_of_sameCycle`: the sum of two distinct roots on one
  cycle is a root exactly when their pairing is nonzero.
* `RootPairing.root_add_root_notMem_range_root_of_sameCycle_of_isSimplyLaced`: under the
  hypotheses of Stembridge's Claim 4, no sum of two roots on one cycle is a root.
* `RootPairing.neg_one_le_pairingIn_indexEquiv_self`,
  `RootPairing.eq_or_eq_indexEquiv_of_root_add_root_eq`: for two roots `α` and `σ α` exchanged by
  a based automorphism `σ`, `⟨σ α, α^∨⟩ ≥ -1`, and the sum `α + σ α` determines the pair
  `{α, σ α}`.
* `RootPairing.orbitSum_eq_orbitSum_iff_of_indexEquiv_ne`: if `σ` permutes the roots by an
  involution and `σ α ≠ α`, the roots with the same orbit sum as `α` are `α`, `σ α` and the root
  `α + σ α`, if it is one. These fibres of the orbit sum are the classes of roots of the twisted
  root system; `RootPairing.indexEquiv_eq_self_of_root_eq_add` says the root `α + σ α` is fixed.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Chapter 13.
* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, Claim 4.
-/

public section

namespace RootPairing

open Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- **The sum of two roots exchanged by an automorphism is fixed by it.** -/
theorem indexEquiv_eq_self_of_root_eq_add {σ : P.Aut} {i j : ι}
    (hi : σ.indexEquiv (σ.indexEquiv i) = i)
    (h : P.root j = P.root i + P.root (σ.indexEquiv i)) : σ.indexEquiv j = j := by
  apply P.root.injective
  have hσj : P.root (σ.indexEquiv j) =
      P.root (σ.indexEquiv i) + P.root (σ.indexEquiv (σ.indexEquiv i)) := by
    rw [← σ.toHom.root_weightMap_apply P P j, h, map_add, σ.toHom.root_weightMap_apply,
      σ.toHom.root_weightMap_apply]
  rw [hσj, hi, h, add_comm]

section Height

variable [CharZero R] {b : P.Base} {σ : P.Aut} {i j : ι}

variable (b) in
/-- **Roots on one cycle of a based automorphism have the same height.** -/
theorem Base.height_eq_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : b.height i = b.height j :=
  h.apply_eq_of_apply_eq (b.height_indexEquiv hσ)

variable (b) in
/-- Roots on one cycle of a based automorphism are both positive or both negative. -/
theorem Base.isPos_iff_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : b.IsPos i ↔ b.IsPos j := by
  rw [Base.isPos_iff, Base.isPos_iff, b.height_eq_of_sameCycle hσ h]

/-- **The difference of two roots on one cycle of a based automorphism is not a root**: it would
have height zero. -/
theorem root_sub_root_notMem_range_root_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j) :
    P.root i - P.root j ∉ range P.root := by
  rintro ⟨k, hk⟩
  apply b.height_ne_zero k
  rw [b.height_sub hk, b.height_eq_of_sameCycle hσ h, sub_self]

/-- **Two roots on one cycle of a based automorphism are not opposite**: opposite roots have
opposite nonzero heights. -/
theorem root_add_root_ne_zero_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j) :
    P.root i + P.root j ≠ 0 := by
  intro h0
  have hj : P.root j = P.root i + (-2 : ℤ) • P.root i := by
    rw [neg_smul, two_smul, eq_neg_of_add_eq_zero_right h0]
    abel
  have hheight := b.height_add_zsmul hj
  have hne := b.height_ne_zero i
  rw [← b.height_eq_of_sameCycle hσ h, smul_eq_mul] at hheight
  lia

/-- Two distinct roots on one cycle of a based automorphism of a reduced root pairing are linearly
independent, since they are not opposite. -/
theorem linearIndependent_root_of_sameCycle [P.IsReduced]
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) (hij : i ≠ j) :
    LinearIndependent R ![P.root i, P.root j] :=
  IsReduced.linearIndependent P hij fun hneg ↦
    root_add_root_ne_zero_of_sameCycle hσ h (by rw [hneg, neg_add_cancel])

end Height

section Chain

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut}
  {i j : ι}

/-- The root string through two roots on one cycle of a based automorphism starts at the given
root, since their difference is not a root. -/
theorem chainBotCoeff_eq_zero_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : P.chainBotCoeff i j = 0 :=
  chainBotCoeff_eq_zero_iff.mpr <| .inr <|
    root_sub_root_notMem_range_root_of_sameCycle hσ h.symm

/-- The Cartan integer of two distinct roots on one cycle of a based automorphism is nonpositive:
otherwise their difference would be a root. -/
theorem pairingIn_nonpos_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) (hij : i ≠ j) : P.pairingIn ℤ i j ≤ 0 :=
  not_lt.mp fun hpos ↦ root_sub_root_notMem_range_root_of_sameCycle hσ h <|
    P.root_sub_root_mem_of_pairingIn_pos hpos hij

/-- **The Cartan integer of two roots exchanged by a based automorphism is at least `-1`.** If a
based automorphism `σ` of a root pairing has `σ (σ α) = α`, then `⟨σ α, α^∨⟩ ≥ -1`. This allows
`σ α = α`, when the Cartan integer is `2`. -/
theorem neg_one_le_pairingIn_indexEquiv_self (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (hi : σ.indexEquiv (σ.indexEquiv i) = i) : -1 ≤ P.pairingIn ℤ (σ.indexEquiv i) i := by
  -- The Cartan integers `⟨σ α, α^∨⟩` and `⟨α, (σ α)^∨⟩` are equal, and `σ α ≠ -α`.
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have hinv := σ.toHom.pairingIn_indexEquiv ℤ (σ.indexEquiv i) i
  rw [hi] at hinv
  have hneg : ¬(P.pairingIn ℤ (σ.indexEquiv i) i = -2 ∧ P.pairingIn ℤ i (σ.indexEquiv i) = -2) :=
    fun h ↦ root_add_root_ne_zero_of_sameCycle hσ (i := i) (j := σ.indexEquiv i) ⟨1, by simp⟩ <| by
      rw [(P.pairingIn_neg_two_neg_two_iff ℤ (σ.indexEquiv i) i).mp h, add_neg_cancel]
  have hset := P.pairingIn_pairingIn_mem_set_of_isCrystallographic (σ.indexEquiv i) i
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hset
  lia

/-- **Two pairs of roots exchanged by a based automorphism with the same sum coincide.** Let `σ`
be a based automorphism of a root pairing and let `α` be a root with `σ (σ α) = α`. If a root `β`
has `α + σ α = β + σ β`, then `β = α` or `β = σ α`. So a sum `α + σ α` determines the pair
`{α, σ α}`: this is why the class `{α, σ α, α + σ α}` of a twisted root system of type `²A₂ₙ`
contains no further root. -/
theorem eq_or_eq_indexEquiv_of_root_add_root_eq
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (hi : σ.indexEquiv (σ.indexEquiv i) = i)
    (h : P.root i + P.root (σ.indexEquiv i) = P.root j + P.root (σ.indexEquiv j)) :
    j = i ∨ j = σ.indexEquiv i := by
  -- Applying `σ` to the two sums gives `σ (σ j) = j`.
  have hj : σ.indexEquiv (σ.indexEquiv j) = j := by
    have h' := congrArg σ.toHom.weightMap h
    simp only [map_add, Hom.root_weightMap_apply, hi] at h'
    apply P.root.injective
    rw [← add_right_inj (P.root (σ.indexEquiv j)), ← h', add_comm, h, add_comm]
  -- A root `k` with `k + σ k = i + σ i` and `0 < ⟨k, i^∨⟩` is `i`: else `k - i` is a root `l`
  -- with `l + σ l = 0`. Below, `k` is whichever of `j` and `σ j` pairs positively with `i`.
  have key {k : ι} (hk : P.root k + P.root (σ.indexEquiv k) = P.root i + P.root (σ.indexEquiv i))
      (hpos : 0 < P.pairingIn ℤ k i) : k = i := by
    by_contra hki
    obtain ⟨l, hl⟩ := P.root_sub_root_mem_of_pairingIn_pos hpos hki
    refine root_add_root_ne_zero_of_sameCycle hσ (i := l) (j := σ.indexEquiv l) ⟨1, by simp⟩ ?_
    rw [← σ.toHom.root_weightMap_apply P P l, hl, map_sub, σ.toHom.root_weightMap_apply,
      σ.toHom.root_weightMap_apply, sub_add_sub_comm]
    exact sub_eq_zero.mpr hk
  -- Pair the two sums with the coroot of `i`.
  have hsum : P.pairingIn ℤ j i + P.pairingIn ℤ (σ.indexEquiv j) i =
      P.pairingIn ℤ i i + P.pairingIn ℤ (σ.indexEquiv i) i := by
    have h' := congrArg (P.coroot' i) h
    simp only [map_add, root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ] at h'
    exact (FaithfulSMul.algebraMap_injective ℤ R) (by simpa only [map_add] using h'.symm)
  have hself : P.pairingIn ℤ i i = 2 := P.pairingIn_same ℤ i
  have hbound := neg_one_le_pairingIn_indexEquiv_self hσ hi
  rcases lt_or_ge 0 (P.pairingIn ℤ j i) with hpos | hnonpos
  · exact .inl (key h.symm hpos)
  · have hk := key (k := σ.indexEquiv j) (by rw [hj, add_comm, ← h]) (by lia)
    exact .inr (by rw [← hk, hj])

/-- **The roots with the orbit sum of a root exchanged with another root.** Let `σ` be a based
automorphism of a root pairing that permutes the roots by an involution, and let `α` be a root
with `σ α ≠ α`. A root has the same orbit sum `α + σ α` as `α` exactly when it is `α`, `σ α`, or
the root `α + σ α`. So the fibres of the orbit sum are the orbits, except that an orbit
`{α, σ α}` with `α + σ α` a root lies in one fibre with that root: these fibres are the classes
of roots of the twisted root system of `σ`. -/
theorem orbitSum_eq_orbitSum_iff_of_indexEquiv_ne
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (hinv : Function.Involutive σ.indexEquiv)
    (hi : σ.indexEquiv i ≠ i) :
    P.orbitSum σ i = P.orbitSum σ j ↔
      j = i ∨ j = σ.indexEquiv i ∨ P.root j = P.root i + P.root (σ.indexEquiv i) := by
  rw [orbitSum_eq_add (hinv i) hi]
  by_cases hj : σ.indexEquiv j = j
  · rw [orbitSum_eq_root_of_indexEquiv_eq hj, eq_comm]
    refine ⟨fun h ↦ .inr (.inr h), ?_⟩
    rintro (rfl | rfl | h)
    · exact absurd hj hi
    · exact absurd ((hinv i).symm.trans hj) (Ne.symm hi)
    · exact h
  · rw [orbitSum_eq_add (hinv j) hj]
    refine ⟨fun h ↦ ?_, ?_⟩
    · exact (eq_or_eq_indexEquiv_of_root_add_root_eq hσ (hinv i) h).imp_right .inl
    · rintro (rfl | rfl | h)
      · rfl
      · rw [hinv i, add_comm]
      · exact absurd (indexEquiv_eq_self_of_root_eq_add (hinv i) h) hj

variable [P.IsReduced]

/-- **The root string through two distinct roots on one cycle of a based automorphism.** The
`α`-string through `β` starts at `β`, so its length is the negative of the Cartan integer
`⟨β, α^∨⟩`. -/
theorem chainTopCoeff_eq_neg_pairingIn_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j)
    (hij : i ≠ j) : (P.chainTopCoeff i j : ℤ) = -P.pairingIn ℤ j i := by
  have hsub := chainBotCoeff_sub_chainTopCoeff (linearIndependent_root_of_sameCycle hσ h hij)
  rw [chainBotCoeff_eq_zero_of_sameCycle hσ h] at hsub
  lia

/-- **The sum of two distinct roots on one cycle of a based automorphism is a root exactly when
the two roots are not orthogonal.** This separates the orbits whose root subgroups commute from
the orbits `{α, σ α}` with `α + σ α` a root, which occur for the chain reversal of type `A₂ₙ`. -/
theorem root_add_root_mem_range_root_iff_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j)
    (hij : i ≠ j) : P.root i + P.root j ∈ range P.root ↔ P.pairing i j ≠ 0 := by
  have hli := linearIndependent_root_of_sameCycle hσ h.symm hij.symm
  have htop := chainTopCoeff_eq_neg_pairingIn_of_sameCycle hσ h.symm hij.symm
  have hzero : P.chainTopCoeff j i = 0 ↔ P.root i + P.root j ∉ range P.root := by
    rw [chainTopCoeff_eq_zero_iff]
    tauto
  rw [← P.algebraMap_pairingIn ℤ, Ne, FaithfulSMul.algebraMap_eq_zero_iff, ← not_iff_not, not_not,
    ← hzero]
  lia

/-- No sum of two roots on one cycle of a based automorphism of a reduced root pairing is a root,
provided the two roots are orthogonal when they are distinct. -/
theorem root_add_root_notMem_range_root_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j)
    (hpair : i ≠ j → P.pairing i j = 0) : P.root i + P.root j ∉ range P.root := by
  intro hmem
  have hij : i ≠ j :=
    ((IsReduced.linearIndependent_iff P).mp (P.linearIndependent_of_add_mem_range_root' hmem)).1
  exact (root_add_root_mem_range_root_iff_of_sameCycle hσ h hij).mp hmem (hpair hij)

end Chain

section Ordered

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
  {b : P.Base} {σ : P.Aut}

/-- **No sum of two roots in one orbit of a folding automorphism is a root.** Let `σ` be a based
automorphism of a simply laced root system whose simple orbits are pairwise orthogonal. By
Stembridge's Claim 4 every `σ`-orbit of roots is pairwise orthogonal, so the sum of two roots of
one orbit is not a root. -/
theorem root_add_root_notMem_range_root_of_sameCycle_of_isSimplyLaced
    (hsl : b.cartanMatrix.IsSimplyLaced) (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0) {i j : ι}
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : P.root i + P.root j ∉ range P.root :=
  root_add_root_notMem_range_root_of_sameCycle hσ h fun hij ↦
    P.pairing_eq_zero_of_mem_orbitIndices b σ hsl hσ horth (P.self_mem_orbitIndices σ i)
      (mem_orbitIndices.mpr h) hij

end Ordered

end RootPairing
